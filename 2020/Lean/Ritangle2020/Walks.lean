module

public import Ritangle2020.Phase

@[expose] public section

/-! Timed unit-speed walks. The parametrisation is extended constantly
on both sides of the travel interval so that paths can be concatenated. -/
namespace Ritangle2020
open Set Metric
noncomputable section

structure Walk (U : Set Plane) (x y : Plane) (L : ℝ) where
  f : ℝ → Plane
  lip : LipschitzWith 1 f
  mem : ∀ t, f t ∈ U
  start : ∀ t ≤ 0, f t = x
  finish : ∀ t ≥ L, f t = y
  nonneg : 0 ≤ L

namespace Walk
variable {U : Set Plane} {x y z : Plane} {L M : ℝ}

def stationary (hx : x ∈ U) : Walk U x x 0 where
  f := fun _ => x
  lip := (LipschitzWith.const x).weaken zero_le_one
  mem := fun _ => hx
  start := fun _ _ => rfl
  finish := fun _ _ => rfl
  nonneg := le_rfl

def extend (a : Walk U x y L) (h : L ≤ M) : Walk U x y M where
  f := a.f
  lip := a.lip
  mem := a.mem
  start := a.start
  finish := fun t ht => a.finish t (h.trans ht)
  nonneg := a.nonneg.trans h

def reverse (a : Walk U x y L) : Walk U y x L where
  f := fun t => a.f (L-t)
  lip := LipschitzWith.mk_one (fun s t => by
    refine (a.lip.dist_le_mul (L-s) (L-t)).trans ?_
    rw [Real.dist_eq, show L-s-(L-t) = t-s by ring,abs_sub_comm t s, ← Real.dist_eq]
    simp)
  mem := fun _ => a.mem _
  start := fun t ht => a.finish _ (by linarith)
  finish := fun t ht => a.start _ (by linarith)
  nonneg := a.nonneg

def append (a : Walk U x y L) (b : Walk U y z M) : Walk U x z (L+M) where
  f := fun t => if t ≤ L then a.f t else b.f (t-L)
  lip := by
    apply LipschitzWith.mk_one
    intro s t
    wlog h : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s t]; exact this t s (le_of_not_ge h)
    split_ifs with hs ht ht
    · simpa using a.lip.dist_le_mul s t
    · have h₁ := a.lip.dist_le_mul s L
      have h₂ := b.lip.dist_le_mul 0 (t-L)
      rw [a.finish L le_rfl] at h₁
      rw [b.start 0 le_rfl] at h₂
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h₁ h₂
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      rw [abs_of_nonpos (by linarith)] at h₁ h₂
      linarith [dist_triangle (a.f s) y (b.f (t-L))]
    · exact False.elim (hs (h.trans ht))
    · simpa [Real.dist_eq, show s-L-(t-L) = s-t by ring] using b.lip.dist_le_mul (s-L) (t-L)
  mem := by intro t; split; exact a.mem _; exact b.mem _
  start := fun t ht => by rw [ite_eq_left (ht.trans a.nonneg),a.start _ ht]
  finish := by
    intro t ht
    split
    · next h =>
      have h' : t = L := by linarith [b.nonneg]
      have h'' : M = 0 := by linarith [b.nonneg]
      rw [a.finish _ h'.ge, ← b.start 0 le_rfl, b.finish 0 h''.le]
    · exact b.finish _ (by linarith)
  nonneg := add_nonneg a.nonneg b.nonneg

def segmentWalk (h : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U) : Walk U x y (dist y x) := by
  by_cases he : y = x
  · subst y; rw [dist_self]; exact stationary hx
  let d := dist y x
  have hd : 0 < d := dist_pos.mpr he
  let s := fun t : ℝ => max 0 (min t d)
  have hs : LipschitzWith 1 s := (LipschitzWith.id.min_const d).const_max 0
  refine ⟨fun t => x + (s t/d) • (y-x), LipschitzWith.mk_one ?_, ?_, ?_, ?_, hd.le⟩
  · intro t u
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      ← dist_eq_norm,← sub_div, abs_div,abs_of_pos hd]
    change |s t - s u| / d * d ≤ _
    rw [div_mul_cancel₀ _ hd.ne', ← Real.dist_eq]
    simpa using hs.dist_le_mul t u
  · intro t
    have hi : 0 ≤ s t / d := div_nonneg (le_max_left _ _) hd.le
    have hj : s t / d ≤ 1 := (div_le_one hd).mpr (max_le hd.le (min_le_right _ _))
    convert h hx hy (show 0 ≤ 1 - s t/d by linarith) hi (sub_add_cancel 1 _) using 1
    module
  · intro t ht
    simp [s, max_eq_left ((min_le_left t d).trans ht)]
  · intro t ht
    have ht' : d ≤ t := ht
    simp [s,min_eq_right ht',max_eq_right hd.le,hd.ne']

def reparam (a : Walk U x y L) : unitInterval → Plane := fun t => a.f (L*t)

theorem reparam_lip (a : Walk U x y L) : LipschitzWith ⟨L,a.nonneg⟩ a.reparam := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (a.lip.dist_le_mul (L*x) (L*y)).trans ?_
  change _ ≤ L * dist (x : ℝ) (y : ℝ)
  simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg a.nonneg]

end Walk
end
end Ritangle2020
