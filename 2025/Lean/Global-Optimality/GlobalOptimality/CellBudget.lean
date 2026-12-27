import GlobalOptimality.CellFrame
import GlobalOptimality.TransferPrice
import GlobalOptimality.ExcessBudget

/-! # The integer budget used by the triangle checker -/
namespace GlobalOptimality.Cells
open Interior MeshWords
noncomputable section
set_option maxHeartbeats 900000

/-- All charges are in units of 1/3000000 of a site. -/
structure Job where
  mesh : Raster
  L : ℕ
  p : ℕ
  g : ℕ
  k : ℕ
  N : ℕ
  T : Tariff

def Job.factor (j : Job) := 1024*j.mesh.m*j.mesh.m
def Job.toll (j : Job) := 3*j.g/20

structure Bounds where
  x : Span
  y : Span
  z : Span

structure Counts where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : b ≤ a
  bc : c ≤ b

structure Bounds.Has (s : Bounds) (n : Counts) : Prop where
  a : s.x.lo ≤ n.a
  a' : n.a ≤ s.x.hi
  b : s.y.lo ≤ n.b
  b' : n.b ≤ s.y.hi
  c : s.z.lo ≤ n.c
  c' : n.c ≤ s.z.hi

def Bounds.valid (s : Bounds) : Bool :=
  s.x.check && s.y.check && s.z.check &&
    decide (s.y.lo ≤ s.x.hi ∧ s.z.lo ≤ s.x.hi ∧ s.z.lo ≤ s.y.hi)

theorem Bounds.Has.valid {s : Bounds} {n : Counts} (h : s.Has n) :
    s.valid = true := by
  simp only [Bounds.valid,Span.check,Bool.and_eq_true,decide_eq_true_eq]
  have := n.ab
  have := n.bc
  rcases h with ⟨_,_,_,_,_,_⟩
  omega

def Bounds.close (s : Bounds) : Bounds :=
  ⟨⟨max s.x.lo (max s.y.lo s.z.lo),s.x.hi⟩,
   ⟨max s.y.lo s.z.lo,min s.x.hi s.y.hi⟩,
   ⟨s.z.lo,min (min s.x.hi s.y.hi) s.z.hi⟩⟩

theorem Bounds.Has.close {s : Bounds} {n : Counts} (h : s.Has n) :
    s.close.Has n := by
  rcases h with ⟨_,_,_,_,_,_⟩
  have := n.ab
  have := n.bc
  constructor <;> dsimp only [Bounds.close] <;> omega

def charge (j : Job) {p : Bool} (F : Triangle p j.L) (n : Counts) : ℝ :=
  j.g * (n.a * F.α + n.b * F.β + n.c * F.γ) - j.k +
    sign p * j.T.edge (F.b-F.a) n.a n.b +
    sign p * j.T.edge (F.c-F.b) n.b n.c +
    sign (!p) * j.T.edge (F.c-F.a) n.a n.c

def Job.drift (j : Job) (p : Bool) (s : Frame) (v : Bounds) : ℕ :=
  if j.T.bins == 0 then 6000000 else
  j.T.bound p s.u j.toll v.x.lo v.x.hi v.y.lo v.y.hi +
  j.T.bound p s.w j.toll v.y.lo v.y.hi v.z.lo v.z.hi +
  j.T.bound (!p) s.v j.toll v.x.lo v.x.hi v.z.lo v.z.hi

def Job.trial (j : Job) (p : Bool) (s : Frame) (v : Bounds) (credit m : ℕ) : Bool :=
  let b := v.close
  let W := j.factor*(j.g*b.x.hi+j.drift p s b-(j.k+6000000+credit))
  let d := j.factor*j.g*(b.x.hi-b.y.hi)
  let e := j.factor*j.g*(b.x.hi-b.z.hi)
  Trial.check j.L j.p W d e (s.w.surplus j.L) (s.v.surplus j.L) (s.u.surplus j.L) m

variable {p : Bool} {j : Job} {F : Triangle p j.L} {n : Counts} {s : Frame}
    {v : Bounds} {credit m : ℕ} {C : ℝ}

theorem Job.drift_eq (j : Job) (p : Bool) (s : Frame) (v : Bounds) :
    j.drift p s v =
      j.T.bound p s.u j.toll v.x.lo v.x.hi v.y.lo v.y.hi +
      j.T.bound p s.w j.toll v.y.lo v.y.hi v.z.lo v.z.hi +
      j.T.bound (!p) s.v j.toll v.x.lo v.x.hi v.z.lo v.z.hi := by
  unfold drift
  split
  · next h => simp [Tariff.bound,h]
  rfl

theorem Job.toll_bound (j : Job) {θ : ℝ} (hθ : 0.30 ≤ θ) :
    2*(j.toll:ℝ) ≤ j.g*θ := by
  have hh : (j.toll:ℝ)*20 ≤ 3*j.g := by exact_mod_cast Nat.div_mul_le_self (3*j.g) 20
  linarith only [hh,mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg j.g)]

theorem upper_charge (hs : s.Contains F) (hv : v.Has n) :
    charge j F n ≤
      j.g*(v.x.hi*F.α+v.y.hi*F.β+v.z.hi*F.γ)-j.k + (j.drift p s v:ℝ)-6000000 := by
  have h₁ := j.T.estimate p j.toll hs.u n.ab hv.a hv.a' hv.b hv.b'
  have h₂ := j.T.estimate p j.toll hs.w n.bc hv.b hv.b' hv.c hv.c'
  have h₃ := j.T.estimate (!p) j.toll hs.v (n.bc.trans n.ab) hv.a hv.a' hv.c hv.c'
  obtain ⟨ha,hb,hc⟩ := F.face.minimum
  have hm := mul_le_mul_of_nonneg_right (j.toll_bound ha)
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hv.a'))
  have hn := mul_le_mul_of_nonneg_right (j.toll_bound hb)
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hv.b'))
  have ho := mul_le_mul_of_nonneg_right (j.toll_bound hc)
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hv.c'))
  rw [Job.drift_eq,charge]
  push_cast
  linarith only [h₁,h₂,h₃,hm,hn,ho]

def Fails (j : Job) {p : Bool} (F : Triangle p j.L) (n : Counts) (C : ℝ) : Prop :=
  (j.p:ℝ)*F.D < j.factor*(charge j F n - C)

theorem cast_trunc (x y : ℕ) : (x:ℝ)-y ≤ ↑(x-y) := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  exact sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)

theorem trial_sound (hp : 0 < j.p) (hs : s.Contains F) (hv : v.Has n) (hc : credit ≤ C)
    (h : Fails j F n C) (ht : j.trial p s v credit m = true) :
    F.x+F.y+F.z < m := by
  let b := v.close
  have hxy : b.y.hi ≤ b.x.hi := min_le_left _ _
  have hxz : b.z.hi ≤ b.x.hi := le_trans (min_le_left _ _) hxy
  apply Trial.sound F.face hp hs.bounds.1 hs.bounds.2.1 hs.bounds.2.2 _ ht
  apply h.trans_le
  have hu := upper_charge hs hv.close
  have hc' := cast_trunc (j.g*b.x.hi+j.drift p s b) (j.k+6000000+credit)
  have hs' : F.α + F.β + F.γ = 1 := F.face.sum
  change (j.factor:ℝ)*(charge j F n-C) ≤
    ↑(j.factor*(j.g*b.x.hi+j.drift p s b-(j.k+6000000+credit))) -
    ↑(j.factor*j.g*(b.x.hi-b.y.hi))*F.β-↑(j.factor*j.g*(b.x.hi-b.z.hi))*F.γ
  push_cast [Nat.cast_sub hxy,Nat.cast_sub hxz] at hc' ⊢
  have hl : charge j F n-C ≤ ↑(j.g*b.x.hi+j.drift p s b-(j.k+6000000+credit)) -
      j.g*((b.x.hi:ℝ)-b.y.hi)*F.β-j.g*((b.x.hi:ℝ)-b.z.hi)*F.γ := by
    change charge j F n ≤ j.g*(b.x.hi*F.α+b.y.hi*F.β+b.z.hi*F.γ)-j.k+
      (j.drift p s b:ℝ)-6000000 at hu
    linarith only [hu,hc',hc,congrArg (fun t => (j.g:ℝ)*b.x.hi*t) hs']
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j.factor)]

def Job.impossible (j : Job) (p : Bool) (s : Frame) (v : Bounds) (credit : ℕ) : Bool :=
  !v.valid || j.trial p s v credit
    (s.w.surplus j.L + s.v.surplus j.L + s.u.surplus j.L)

theorem impossible_sound (hp : 0 < j.p) (hs : s.Contains F) (hv : v.Has n) (hc : credit ≤ C)
    (h : Fails j F n C) (ht : j.impossible p s v credit = true) : False := by
  simp only [Job.impossible,hv.valid,Bool.not_true,Bool.false_or] at ht
  have he := trial_sound hp hs hv hc h ht
  push_cast at he
  linarith only [he,hs.bounds.1,hs.bounds.2.1,hs.bounds.2.2]

end
end GlobalOptimality.Cells
