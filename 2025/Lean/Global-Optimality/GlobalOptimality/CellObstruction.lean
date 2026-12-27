import GlobalOptimality.CellPairs

/-! # Integer evaluation of the two-site obstruction -/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 1000000

structure Gauge (m L R : ℕ) (r : ℝ) : Prop where
  pos : 0 < m
  even : m%2 = 0
  radius : R ≤ 10000*r
  square : L ≤ 4096*(m:ℝ)^2*r^2

def Window.magnitude (w : Window) : ℤ := max (-w.l) w.u
def Window.side (w : Window) (n : Bool) : ℤ := if n then w.u else -w.l

def Window.quad (u v : Window) (n : Bool) (m L R : ℕ) : Quad :=
  let X := u.magnitude
  let Y := v.magnitude
  let V := v.side n
  let D := max 0 (20000*X-(10000+2*(R:ℤ))*m)
  ⟨4096*m*(14*R*m+10*D),4096000000000*m*V,
   100000000*(40960*m*m*R+100000*L+102400000*m*m-409600000*(X*X+Y*Y)-10240*m*D)⟩

variable {m L R : ℕ} {r s : ℝ} {U A : Pt} {w v : Window} {n : Bool}

theorem Window.Has.magnitude (h : w.Has (m*r)) (hm : (0:ℝ) < m) :
    |r| ≤ (w.magnitude:ℝ)/m := by
  rw [le_div_iff₀ hm,mul_comm,← abs_of_nonneg hm.le,← abs_mul]
  simp only [Window.magnitude,Int.cast_max,Int.cast_neg,abs_le]
  constructor
  · have := le_max_left (-(w.l:ℝ)) (w.u:ℝ)
    linarith [h.1]
  exact h.2.trans (le_max_right _ _)

def OnSide (n : Bool) (x : ℝ) : Prop := if n then x ≤ 0 else 0 ≤ x

theorem Window.Has.side {x : ℝ} (h : w.Has (m*r)) (hm : (0:ℝ) < m)
    (hn : OnSide n x) : -(r*x) ≤ (w.side n:ℝ)/m*|x| := by
  cases n
  · simp [OnSide] at hn
    simp only [Window.side,Bool.false_eq_true,ite_false,Int.cast_neg,abs_of_nonneg hn]
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ hn
    rw [le_div_iff₀ hm]
    linarith only [h.1]
  simp [OnSide] at hn
  simp only [Window.side,ite_true,abs_of_nonpos hn]
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_right _ (neg_nonneg.mpr hn)
  rw [le_div_iff₀ hm]
  linarith only [h.2]

private theorem rescale {m X Y V r R d L : ℝ} (hm : 0 < m) (hL : L ≤ 4096*m^2*r^2)
    (h : let D := max 0 (2*(X/m)-1-2*(R/10000))
         (14/10*(R/10000)+D)*d^2-2*(V/m)*d + (R/10000+r^2+1/4-(X/m)^2-(Y/m)^2-D/4) ≤ 0) :
    let E := max 0 (20000*X-(10000+2*R)*m)
    4096*m*(14*R*m+10*E)*(10000*d)^2-2*(4096000000000*m*V)*(10000*d)+
      100000000*(40960*m*m*R+100000*L+102400000*m*m-409600000*(X*X+Y*Y)-10240*m*E) ≤ 0 := by
  let E := max 0 (20000*X-(10000+2*R)*m)
  have he : max 0 (2*(X/m)-1-2*(R/10000)) = E/(10000*m) := by
    rw [eq_div_iff (by positivity : 10000*m ≠ 0),max_mul_of_nonneg _ _ (by positivity),zero_mul]
    unfold E
    congr 1
    field_simp
    ring
  dsimp only at h ⊢
  rw [he] at h
  field_simp at h
  unfold E at h
  linarith only [h,hL]

theorem Window.quad_necessary (g : Gauge m L R r)
    (hx : w.Has (m*A.1)) (hy : v.Has (m*A.2))
    (hp : Pair s U) (hn : OnSide n U.2) (hd : (r+s)^2 ≤ sqdist A U) :
    (w.quad v n m L R).value (10000*|U.2|) ≤ 0 := by
  have hm : (0:ℝ) < m := by exact_mod_cast g.pos
  have h := hp.necessary (show 0 ≤ (R:ℝ)/10000 by positivity)
    (show (R:ℝ)/10000 ≤ r by linarith only [g.radius])
    (hx.magnitude hm) (hy.magnitude hm) (hy.side hm hn) hd
  simp only [Quad.value,Window.quad]
  push_cast
  exact rescale hm g.square h

def midIndex (m : ℕ) (z : ℤ) (h : Bool) : ℤ :=
  m*z+(if h then ((m/2:ℕ):ℤ) else -((m/2:ℕ):ℤ))

def Box.windows (a : Box) (m : ℕ) (z : Lattice) (v h : Bool) : Window × Window :=
  if v then (a.y.atSite (midIndex m z.2 h),a.x.atSite (m*z.1))
  else (a.x.atSite (midIndex m z.1 h),a.y.atSite (m*z.2))

theorem Box.Covers.windows {a : Box} (ha : a.Covers m A) (hm : m%2 = 0)
    (z : Lattice) (v h : Bool) :
    let D := relative z v h A
    let t := a.windows m z v h
    t.1.Has (m*D.1) ∧ t.2.Has (m*D.2) := by
  have hp : (↑(m/2:ℕ):ℝ)*2 = m := by exact_mod_cast (show m/2*2=m by omega)
  have eq (x : ℤ) : (midIndex m x h:ℝ) = (m:ℝ)*x + m*(sign h/2) := by
    cases h <;> simp only [midIndex,sign,Bool.false_eq_true,ite_false,ite_true,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast] <;> linarith only [hp]
  have eq₁ (x : ℝ) (y : ℤ) : (m:ℝ)*(x-y-sign h/2) = m*x-midIndex m y h := by
    rw [eq];ring
  have eq₂ (x : ℝ) (y : ℤ) : (m:ℝ)*(x-y) = m*x-((m:ℤ)*y:ℤ) := by push_cast;ring
  cases v <;> simp only [Box.windows,relative,point,directed,Bool.false_eq_true,ite_false,
    ite_true,Prod.fst_swap,Prod.snd_swap,eq₁,eq₂]
  · exact ⟨ha.1.has _,ha.2.has _⟩
  exact ⟨ha.2.has _,ha.1.has _⟩

def Box.blocks (a : Box) (m L R : ℕ) (z : Lattice) (v h n : Bool) (l u : ℕ) :=
  let w := a.windows m z v h
  (w.1.quad w.2 n m L R).test l u

theorem Box.Covers.blocks {a : Box} {z : Lattice} {v h : Bool} {l u : ℕ}
    (ha : a.Covers m A) (g : Gauge m L R r) (hp : Pair s (relative z v h U))
    (hn : OnSide n (relative z v h U).2) (hd : (r+s)^2 ≤ sqdist A U)
    (ht : a.blocks m L R z v h n l u = true)
    (hl : l ≤ 10000*|(relative z v h U).2|) (hu : 10000*|(relative z v h U).2| ≤ u) :
    False := by
  have hv := ha.windows g.even z v h
  rw [← relative.dist z v h A U] at hd
  exact (Quad.test_sound ht hl hu).not_ge (Window.quad_necessary g hv.1 hv.2 hp hn hd)

end
end GlobalOptimality.Cells
