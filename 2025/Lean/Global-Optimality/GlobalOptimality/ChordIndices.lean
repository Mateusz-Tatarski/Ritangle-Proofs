import GlobalOptimality.ChordFrame

/-! # Exhausting the half-integral indices

Write N = 2n and use the doubled last coordinates. First discard
indices using the lens bound at s = 0.91, then compare the two sums
of squares of opposite indices. This first pass is integer arithmetic.
-/

namespace GlobalOptimality.FourIndices.Arc
open Real
noncomputable section

structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def indexTest (N j : ℕ) : Bool :=
  decide (j % 2 = N % 2 ∧ 1000*j^2 ≤ 3424*N ∧ 14967*N ≤ 250000*j+550000)

def indices (N : ℕ) : List ℕ :=
  (List.range' 34 32).filter (indexTest N)

def pairTest (N a d b c : ℕ) : Bool := decide (
    100000*(a^2+d^2)+119736*N ≤ 100000*(b^2+c^2)+1000000*(b+c)+4400000)

def candidates (N : ℕ) : List Quad :=
  let js := indices N
  js.flatMap fun a => js.flatMap fun b =>
    if a ≤ b then js.flatMap fun c =>
      if b ≤ c then (js.filter (fun d => decide (c ≤ d) &&
        pairTest N a d b c && pairTest N b c a d)).map fun d => ⟨a,b,c,d⟩
      else []
    else []

structure HasIndices {R s : ℝ} (I : Indices R s) (N : ℕ) (k : Quad) : Prop where
  centre : 2*I.n = N
  bottom : 2*I.bottom.k = k.a
  left : 2*I.left.k = k.b
  right : 2*I.right.k = k.c
  top : 2*I.top.k = k.d

private structure Coarse (n z h k : ℝ) : Prop where
  left : k^2 ≤ 2*n*(z+h)
  right : 2*n*(z+h) ≤ k^2+5*k+5.5-0.14967*(2*n)
  cap : k^2 ≤ 0.856*(2*n)

variable {R s : ℝ} {I : Indices R s} {N : ℕ} {k : Quad}

private theorem coarse {h a j : ℝ} (B : Bounds R s I.n I.z h a j)
    (hs : 0.78 ≤ s) (hs' : s ≤ 0.91)
    (ha : 0 ≤ a) (hh : -0.177 ≤ h) (hh' : h ≤ I.y) :
    Coarse I.n I.z h j := by
  have hn : 0 < I.n := by linarith [I.n_lo]
  have hR : I.n+0.5 ≤ R := by linarith [I.bottom.thick,I.top.thick]
  have hv : 0 ≤ s^2-1/4 := by nlinarith
  have hy : √(s^2-1/4) ≤ s-0.14967 := by
    rw [sqrt_le_iff]; constructor <;> linarith
  have h₀ : j^2 ≤ 2*I.n*(I.z+h) := by
    nlinarith only [B.lo,mul_nonneg (by linarith [B.min] : 0 ≤ j) ha]
  refine ⟨h₀,?_,h₀.trans ?_⟩
  · have ht : √(s^2-1/4)*(-h) ≤ 0.761*0.177 :=
      (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
    linarith only [B.lens,ht,mul_le_mul_of_nonneg_right hy hn.le,
      mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ s),hs,
      mul_nonneg (by linarith [B.min] : 0 ≤ j+2.5) ha]
  have h₁ : I.z+h ≤ 0.856 := by linarith [I.z_bounds.2,I.top.thin]
  linarith only [mul_le_mul_of_nonneg_left h₁ hn.le]

private theorem index_of {h a : ℝ} (e : Side R s I.n h a)
    (B : Bounds R s I.n I.z h a e.k) (hc : Coarse I.n I.z h e.k)
    (hN : 2*I.n = N) :
    ∃ j ∈ indices N, 2*e.k = (j:ℝ) := by
  obtain ⟨i,hi⟩ := e.grid
  have he : 2*e.k = ((N:ℤ)+2*i:ℤ) := by push_cast; linarith
  have h₀ : 34 ≤ (N:ℤ)+2*i := by
    exact_mod_cast (show (34:ℝ) ≤ ((N:ℤ)+2*i:ℤ) by linarith [B.min])
  have h₁ : (N:ℤ)+2*i < 66 := by
    exact_mod_cast (show (((N:ℤ)+2*i:ℤ):ℝ) < 66 by linarith [B.max])
  let j := ((N:ℤ)+2*i).toNat
  have hj : 2*e.k = (j:ℝ) := by
    rw [he,← Int.cast_natCast (R:=ℝ) j,show (j:ℤ) = (N:ℤ)+2*i by unfold j; omega]
  refine ⟨j,?_,hj⟩
  rw [indices,List.mem_filter,List.mem_range'_1,indexTest,decide_eq_true_eq]
  refine ⟨by unfold j; omega,by unfold j; omega,?_,?_⟩
  · exact_mod_cast (show 1000*(j:ℝ)^2 ≤ 3424*N by rw [← hj]; linarith only [hc.cap,hN])
  exact_mod_cast (show 14967*(N:ℝ) ≤ 250000*j+550000 by
    linarith only [hc.left,hc.right,hj,hN])

private theorem pairs {h g a d b c : ℝ} {i j u v : ℕ}
    (A : Coarse I.n I.z (-h) a) (D : Coarse I.n I.z h d)
    (B : Coarse I.n I.z (-g) b) (C : Coarse I.n I.z g c)
    (hN : 2*I.n = N)
    (ha : 2*a = i) (hd : 2*d = j) (hb : 2*b = u) (hc : 2*c = v) :
    pairTest N i j u v = true := by
  rw [pairTest,decide_eq_true_eq]
  exact_mod_cast (show 100000*((i:ℝ)^2+j^2)+119736*N ≤
      100000*((u:ℝ)^2+v^2)+1000000*(u+v)+4400000 by
    rw [← ha,← hd,← hb,← hc,← hN]
    linarith only [A.left,D.left,B.right,C.right])

theorem enumerate (I : Indices R s) (hr : 345 ≤ R) (hu : R ≤ 460)
    (hs : 0.78 ≤ s) (hs' : s ≤ 0.91) :
    ∃ N : ℕ, 689 ≤ N ∧ N ≤ 919 ∧ ∃ k ∈ candidates N, HasIndices I N k := by
  obtain ⟨m,hm⟩ := I.n_grid
  have h₀ : 689 ≤ m := by exact_mod_cast (show (689:ℝ) ≤ m by linarith [I.n_lo])
  have h₁ : m ≤ 919 := by exact_mod_cast (show (m:ℝ) ≤ 919 by linarith [I.n_hi])
  let N := m.toNat
  have hN : 2*I.n = N := by
    rw [hm,← Int.cast_natCast (R:=ℝ) N,show (N:ℤ) = m by unfold N; omega]
  obtain ⟨D,C,B,A⟩ := I.constraints hr hu
  have hx := I.x_pos
  have hy := hx.trans I.xy
  have hA := coarse A hs hs' hx (by linarith [I.y_bound]) (by linarith)
  have hB := coarse B hs hs' hy (by linarith [I.xy,I.y_bound]) (by linarith)
  have hC := coarse C hs hs' hy (by linarith) I.xy
  have hD := coarse D hs hs' hx (by linarith) le_rfl
  obtain ⟨a,ha,ha'⟩ := index_of I.bottom A hA hN
  obtain ⟨b,hb,hb'⟩ := index_of I.left B hB hN
  obtain ⟨c,hc,hc'⟩ := index_of I.right C hC hN
  obtain ⟨d,hd,hd'⟩ := index_of I.top D hD hN
  refine ⟨N,by unfold N; omega,by unfold N; omega,⟨a,b,c,d⟩,?_,⟨hN,ha',hb',hc',hd'⟩⟩
  obtain ⟨h₁,h₂,h₃⟩ := I.ordered
  have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ b by linarith)
  have hbc : b ≤ c := by exact_mod_cast (show (b:ℝ) ≤ c by linarith)
  have hcd : c ≤ d := by exact_mod_cast (show (c:ℝ) ≤ d by linarith)
  simp only [candidates,List.mem_flatMap]
  refine ⟨a,ha,b,hb,?_⟩
  rw [ite_eq_left hab,List.mem_flatMap]
  refine ⟨c,hc,?_⟩
  rw [ite_eq_left hbc,List.mem_map]
  refine ⟨d,?_,rfl⟩
  simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hd,⟨hcd,pairs hA hD hB hC hN ha' hd' hb' hc'⟩,pairs hB hC hA hD hN hb' hc' ha' hd'⟩

end
end GlobalOptimality.FourIndices.Arc
