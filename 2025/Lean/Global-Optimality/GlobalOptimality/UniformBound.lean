import GlobalOptimality.EqualPacking
import GlobalOptimality.LowerBound
import GlobalOptimality.SixSites
import GlobalOptimality.SmallDiscs
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Boundedness and the lower bound on the supremum

First use the unit-tile estimate to bound scores with bounded radii.
For a large maximum radius, at most one other radius can exceed 30.
The two-radius power-cell estimate gives a uniform area saving for this
class. This suffices to establish boundedness of the score set.
-/

namespace GlobalOptimality
open Finset

theorem bound_gt : 322.23 < bound := by
  have h : 0 < 2 * Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hlo : 1.7320508 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hhi : Real.sqrt 3 < 1.7320509 := by nlinarith
  have hp : 0 < 1 - Real.pi / (2 * Real.sqrt 3) :=
    sub_pos.mpr ((div_lt_iff₀ h).mpr (by linarith [Real.pi_lt_d6]))
  unfold bound
  apply (lt_div_iff₀ hp).mpr
  have hδ : 0.906899 < Real.pi / (2 * Real.sqrt 3) :=
    (lt_div_iff₀ h).mpr (by linarith [Real.pi_gt_d6])
  linarith

theorem Arrangement.score_le_of_cap (A : Arrangement) (n : ℕ)
    (h : ∀ i c, (discSiteFinset c (A.radius i)).card ≤ n) : A.score ≤ n := by
  have hc := A.cellArea_le_capacity_sum (fun _ => n) (fun i g => h i _)
  unfold Arrangement.score
  apply (div_le_iff₀ (by exact_mod_cast A.orbitCount_pos : (0:ℝ) < A.orbitCount)).mpr
  simpa [mul_comm] using hc

theorem Arrangement.score_le_of_radius_le_ten (A : Arrangement) (h : ∀ i, A.radius i ≤ 10) :
    A.score ≤ 321 := by
  exact_mod_cast A.score_le_of_cap 321 (fun i _ => card_le_321 (h i))

theorem Arrangement.exists_radius_gt_ten (A : Arrangement) (h : 322 ≤ A.score) :
    ∃ i, 10 < A.radius i := by
  by_contra! hn
  linarith [A.score_le_of_radius_le_ten hn]

/-- The enlarged-disc triple test at radius ten forces a smaller size. -/
theorem Arrangement.exists_radius_lt_38 (A : Arrangement) (h : 322 ≤ A.score) :
    ∃ i, A.radius i < 3.8 := by
  obtain ⟨i, hi⟩ := A.exists_radius_gt_ten h
  by_contra! hmin
  have ht : forbiddenTriple (707107/1000000) 10 (38/10) (38/10) = true := by
    decide +kernel
  have hr := A.radius_lt_of_forbidden_pair ⟨i,0,0⟩ ht
    (fun d => by norm_num; change _ ≤ A.radius d.index; linarith [hmin d.index])
  change A.radius i < _ at hr
  norm_num at hr
  exact hi.not_gt hr

private theorem tile_cost {r : ℝ} (hr : 0 < r) :
    Real.pi * (r + Real.sqrt (1/2)) ^ 2 ≤
      Real.pi * (r + 0.708)^2 := by
  have hh : Real.sqrt (1/2) < 0.708 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    Real.pi_pos.le

private theorem tile_cost_large {r : ℝ} (hr : 0 < r) {a b : ℝ} (ha : 0 < a)
    (h : a ≤ r) (hb : (1 + 0.708/a)^2 ≤ b) :
    Real.pi * (r + Real.sqrt (1/2)) ^ 2 ≤ b * (Real.pi * r^2) := by
  have hu : 1 + 0.708/r ≤ 1 + 0.708/a :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num) ha h) _
  calc
    _ ≤ Real.pi * (r + 0.708)^2 := tile_cost hr
    _ = (1 + 0.708/r)^2 * (Real.pi * r^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) hu 2).trans hb) (by positivity)

private theorem two_group_cost (A : Arrangement) (I J : Finset (Fin A.orbitCount))
    (hd : Disjoint I J) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hi : ∀ i ∈ I, A.radius i = r) (hj : ∀ j ∈ J, A.radius j = R) :
    1.102 * A.areaFraction I + A.areaFraction J ≤ 1 ∧ A.areaFraction J ≤ 0.907 := by
  have hp : 0 < R := hr.trans_le hR
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hlo : 1.73205 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have δ : Real.pi / (2*Real.sqrt 3) ≤ 0.907 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Real.pi_lt_d6]
  have hα : 1.102 ≤ 2*Real.sqrt 3 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_d6]
  let x := Real.sqrt (R*r^2/(R+2*r))/R
  have hx : 0 < x := by dsimp [x]; positivity
  have hβ : 1 ≤ sectorRatio x := by
    apply (le_div_iff₀ (Real.arctan_pos.mpr hx)).mpr
    rw [one_mul]
    exact Real.arctan_le_self hx.le
  have h := A.two_radius_areaFraction I J hd hr hR hi hj
  exact ⟨(add_le_add (mul_le_mul_of_nonneg_right hα (A.areaFraction_bounds I).1)
    (by simpa using mul_le_mul_of_nonneg_right hβ (A.areaFraction_bounds J).1)).trans h,
    (A.equal_radius_areaFraction J hp hj).trans δ⟩

private theorem Arrangement.large_score_bound (A : Arrangement)
    (i : Fin A.orbitCount) (hmax : ∀ j, A.radius j ≤ A.radius i)
    (hR : 500 ≤ A.radius i) : A.score ≤ 2000000 := by
  classical
  let R := A.radius i
  let I := univ.filter fun j => 30 ≤ A.radius j ∧ A.radius j < R
  let J := univ.filter fun j => A.radius j = R
  have hd : Disjoint I J := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_filter.mp hj).2.2.ne (mem_filter.mp hj').2
  have hj (j : Fin A.orbitCount) (h : j ∈ J) : A.radius j = R := (mem_filter.mp h).2
  have hmid : ∃ r : ℝ, 30 ≤ r ∧ r ≤ R ∧ ∀ j ∈ I, A.radius j = r := by
    by_cases hI : I.Nonempty
    · obtain ⟨m, hm⟩ := hI
      obtain ⟨l, hl⟩ := A.small_radius ⟨i,0,0⟩ (by change 75 ≤ A.radius i; linarith)
      obtain ⟨hm₁,hm₂⟩ := (mem_filter.mp hm).2
      refine ⟨A.radius m, hm₁, hm₂.le, fun j h => ?_⟩
      obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp h).2
      by_contra hne
      have hs : ({A.radius l, A.radius m, A.radius j, R} : Finset ℝ) ⊆ A.sizes := by
        simp [insert_subset_iff, A.radius_mem, R]
      have hn := card_le_card hs
      have h₁ : A.radius l ≠ A.radius m := by linarith
      have h₂ : A.radius l ≠ A.radius j := by linarith
      have h₃ : A.radius l ≠ R := by linarith
      simp [h₁,h₂,h₃,Ne.symm hne,hm₂.ne,hj₂.ne] at hn
      have := A.sizes_card
      exact (by omega : False)
    · exact ⟨30, le_rfl, by linarith, fun j hj' => (hI ⟨j,hj'⟩).elim⟩
  obtain ⟨r, hr, hrR, hi⟩ := hmid
  have ha := two_group_cost A I J hd (by linarith) hrR hi hj
  let capacity := fun j => ⌊Real.pi * (A.radius j + Real.sqrt (1/2))^2⌋₊
  have hcap (j : Fin A.orbitCount) (g : ℤ × ℤ) :
      (discSiteFinset (A.orbitPosition j g) (A.radius j)).card ≤ capacity j :=
    Nat.le_floor (discSiteFinset_card_le_tile_area _ (A.radius_pos j).le)
  have hb (j : Fin A.orbitCount) : (capacity j:ℝ) ≤
      Real.pi * (A.radius j + Real.sqrt (1/2))^2 :=
    Nat.floor_le (by have := A.radius_pos j; positivity)
  have cover := A.coverage_three_classes I J hd capacity 3000 1.051 1.003 hcap
    (fun j h => (hb j).trans ((tile_cost_large (A.radius_pos j) (a := 30) (by norm_num)
      (hi j h ▸ hr) (by norm_num)).trans (le_add_of_nonneg_left (by norm_num))))
    (fun j h => (hb j).trans ((tile_cost_large (A.radius_pos j) (a := 500) (by norm_num)
      (hj j h ▸ hR) (by norm_num)).trans (le_add_of_nonneg_left (by norm_num))))
    (by
      intro j hI hJ
      have hn : A.radius j < 30 := by
        by_contra! ht
        have hlt : A.radius j < R := lt_of_le_of_ne (hmax j)
          (fun he => hJ (mem_filter.mpr ⟨mem_univ _, he⟩))
        exact hI (mem_filter.mpr ⟨mem_univ _, ht, hlt⟩)
      apply (hb j).trans
      apply (tile_cost (A.radius_pos j)).trans
      calc
        _ ≤ 3.141593 * (30 + 0.708)^2 :=
          mul_le_mul Real.pi_lt_d6.le
            (pow_le_pow_left₀ (by have := A.radius_pos j; positivity) (by linarith) 2)
            (sq_nonneg _) (by norm_num)
        _ ≤ 3000 := by norm_num)
  by_contra! hbad
  have hD : A.discDensity ≤ 1/2000000 := by
    rw [A.discDensity_eq, one_div]
    exact inv_anti₀ (by norm_num) hbad.le
  linarith [ha.1, ha.2, (A.areaFraction_bounds I).1]

/-- A coarse, unconditional upper bound on all scores. -/
theorem Arrangement.score_le_uniform (A : Arrangement) : A.score ≤ 2000000 := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ A.radius
    ⟨⟨0, A.orbitCount_pos⟩, mem_univ _⟩
  have hmax := fun j => hi j (mem_univ _)
  by_cases hR : 500 ≤ A.radius i
  · exact A.large_score_bound i hmax hR
  apply (A.score_le_of_cap 2000000 ?_).trans (by norm_num)
  intro j c
  have hj := A.radius_pos j
  have hr : A.radius j ≤ 500 := (hmax j).trans (le_of_not_ge hR)
  have hc := (discSiteFinset_card_le_tile_area c hj.le).trans (tile_cost hj)
  have h' : ((discSiteFinset c (A.radius j)).card : ℝ) ≤ 2000000 :=
    hc.trans ((mul_le_mul Real.pi_lt_d6.le
      (pow_le_pow_left₀ (by positivity) (show A.radius j + 0.708 ≤ 500 + 0.708 by linarith) 2)
      (sq_nonneg _) (by norm_num)).trans (by norm_num))
  exact_mod_cast h'

theorem scores_bddAbove : BddAbove allScores :=
  ⟨2000000, by rintro _ ⟨A, rfl⟩; exact A.score_le_uniform⟩

theorem lower_bound : bound ≤ Pstar := bound_le_Pstar scores_bddAbove

end GlobalOptimality
