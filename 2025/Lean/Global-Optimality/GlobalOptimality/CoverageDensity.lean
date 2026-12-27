module

public import GlobalOptimality.CapacityGeometry
public import Achievability.Asymptotics

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

open Achievability

namespace GlobalOptimality

noncomputable section

/-- All translations meeting a square of side n in period coordinates
lie in a square of side n + 2B + 1 in the integer period lattice, for
a fixed B depending on the arrangement. The aggregate bound may depend
on the positions of individual translates relative to the grid. -/
theorem Arrangement.cellArea_le_window_average (A : Arrangement)
    (sites : Fin A.orbitCount → (ℤ × ℤ) → Finset (ℤ × ℤ)) (total : ℝ)
    (hcovering : ∀ z : ℤ × ℤ, ∃ i g, z ∈ sites i g ∧
      dist (grid z.1 z.2) (A.orbitPosition i g) ≤ A.radius i)
    (hcap : ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
      let J := Finset.Icc (-(B:ℤ)) ((n:ℤ)+B)
      (∑ i, ∑ g ∈ J ×ˢ J, ((sites i g).card : ℝ)) ≤ total * ((n:ℝ)+2*B+1)^2) :
    A.cellArea ≤ total := by
  classical
  obtain ⟨lo,R,hlo,hR⟩ := A.exists_size_bounds
  let f := fun z : ℂ => |A.firstCoord z|+|A.secondCoord z|
  have hf : Continuous f := by unfold f Arrangement.firstCoord Arrangement.secondCoord; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (R+1)).bddAbove_image hf.continuousOn
  have Hc (z : ℂ) (hz : ‖z‖ ≤ R+1) : f z ≤ C := by
    apply hC
    exact ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right] using hz,rfl⟩
  have hne : (Finset.univ : Finset (Fin A.orbitCount)).Nonempty :=
    ⟨⟨0,A.orbitCount_pos⟩,Finset.mem_univ _⟩
  obtain ⟨i₀,_,hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => f (A.centre i)) hne
  let M := f (A.centre i₀)
  have Hm (i : Fin A.orbitCount) : f (A.centre i) ≤ M := hi₀ i (Finset.mem_univ _)
  obtain ⟨B,hB⟩ := exists_nat_gt (C+M)
  have finite_bound (n : ℕ) (hc :
      let J := Finset.Icc (-(B:ℤ)) ((n:ℤ)+B)
      (∑ i, ∑ g ∈ J ×ˢ J, ((sites i g).card : ℝ)) ≤ total * ((n:ℝ)+2*B+1)^2) :
      A.cellArea*(n:ℝ)^2 ≤ total*((n:ℝ)+2*(B:ℝ)+1)^2 := by
    let J := Finset.Icc (-(B:ℤ)) ((n:ℤ)+B)
    let G := J ×ˢ J
    let D := fun (i : Fin A.orbitCount) (g : ℤ × ℤ) =>
      ⋃ z ∈ sites i g, rectangle 1 1 (grid z.1 z.2)
    have hsubset : A.periodSquare n ⊆ ⋃ i, ⋃ g ∈ G, D i g := by
      intro p hp
      obtain ⟨⟨x,y⟩,hxy⟩ := unit_tile_covers p
      obtain ⟨i,⟨a,b⟩,hmember,hd⟩ := hcovering (x,y)
      let g := (a,b)
      let z := A.orbitPosition i g
      have hpos : ‖z-p‖ ≤ R+1 := by
        rw [← dist_eq_norm]
        have hh := unit_tile_dist_le_one hxy
        have hr := (hR (DiscAddress.mk i a b)).2
        change A.radius i ≤ R at hr
        linarith [dist_triangle z (grid x y) p,dist_comm z (grid x y),dist_comm (grid x y) p]
      have hcoord₁ : A.firstCoord z = (a:ℝ)+A.firstCoord (A.centre i) := by
        change A.firstCoord (A.periodPoint a b+A.centre i) = _
        rw [A.firstCoord_add,A.firstCoord_periodPoint]
      have hcoord₂ : A.secondCoord z = (b:ℝ)+A.secondCoord (A.centre i) := by
        change A.secondCoord (A.periodPoint a b+A.centre i) = _
        rw [A.secondCoord_add,A.secondCoord_periodPoint]
      have hz' : z-p+p=z := sub_add_cancel z p
      have hp₁ := A.firstCoord_add (z-p) p
      have hp₂ := A.secondCoord_add (z-p) p
      rw [hz',hcoord₁] at hp₁
      rw [hz',hcoord₂] at hp₂
      obtain ⟨⟨hp₁l,hp₁u⟩,⟨hp₂l,hp₂u⟩⟩ := hp
      have H₁ := Hc (z-p) hpos
      have H₂ := Hm i
      dsimp [f] at H₁ H₂
      have ha : -(B:ℝ) ≤ (a:ℝ) ∧ (a:ℝ) ≤ (n:ℝ)+B := by
        constructor <;> linarith [le_abs_self (A.firstCoord (z-p)),neg_le_abs (A.firstCoord (z-p)),
          le_abs_self (A.firstCoord (A.centre i)),neg_le_abs (A.firstCoord (A.centre i)),
          abs_nonneg (A.secondCoord (z-p)),abs_nonneg (A.secondCoord (A.centre i))]
      have hb : -(B:ℝ) ≤ (b:ℝ) ∧ (b:ℝ) ≤ (n:ℝ)+B := by
        constructor <;> linarith [le_abs_self (A.secondCoord (z-p)),neg_le_abs (A.secondCoord (z-p)),
          le_abs_self (A.secondCoord (A.centre i)),neg_le_abs (A.secondCoord (A.centre i)),
          abs_nonneg (A.firstCoord (z-p)),abs_nonneg (A.firstCoord (A.centre i))]
      have hg : g ∈ G := by
        simp only [G,J,Finset.mem_product,Finset.mem_Icc]
        exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
      simp only [mem_iUnion]
      refine ⟨i,g,hg,?_⟩
      change p ∈ ⋃ q ∈ sites i g, rectangle 1 1 (grid q.1 q.2)
      simp only [mem_iUnion]
      exact ⟨(x,y),hmember,hxy⟩
    have hm : volume (A.periodSquare n) ≤ ∑ i : Fin A.orbitCount, ∑ g ∈ G, ((sites i g).card : ℝ≥0∞) :=
      calc
        _ ≤ volume (⋃ i, ⋃ g ∈ G, D i g) := measure_mono hsubset
        _ ≤ ∑' i, volume (⋃ g ∈ G, D i g) := measure_iUnion_le _
        _ = ∑ i : Fin A.orbitCount, volume (⋃ g ∈ G, D i g) := tsum_fintype _
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          (measure_biUnion_finset_le G _).trans (Finset.sum_le_sum fun g _ =>
            calc
              _ ≤ ∑ q ∈ sites i g, volume (rectangle 1 1 (grid q.1 q.2)) :=
                measure_biUnion_finset_le _ _
              _ = ((sites i g).card : ℝ≥0∞) := by simp [rectangle_volume zero_le_one zero_le_one]
              )
    rw [A.periodSquare_volume (by positivity)] at hm
    have hreal : A.cellArea*(n:ℝ)^2 ≤ ∑ i, ∑ g ∈ G, ((sites i g).card : ℝ) := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply hm.trans_eq
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp
    exact hreal.trans hc
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv := hnat.inv_tendsto_atTop
  have hlim : Tendsto (fun n : ℕ => total*(1+(2*(B:ℝ)+1)*(n:ℝ)⁻¹)^2)
      atTop (𝓝 total) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (hinv.const_mul (2*(B:ℝ)+1))).pow 2 |>.const_mul total
  change A.cellArea ≤ total
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1:ℕ), hcap B] with n hn hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := (le_div_iff₀ (sq_pos_of_pos hn')).2 (finite_bound n hc)
  convert hh using 1
  field_simp [hn'.ne']
  ring

/-- An orbit-wise upper bound for the integer sites in every translated
disc bounds the cell area by the sum of the orbit capacities. The proof
uses unit tiles and expanded boxes in period coordinates, so the periods
need not preserve the grid. -/
theorem Arrangement.cellArea_le_assigned_capacity_sum (A : Arrangement)
    (sites : Fin A.orbitCount → (ℤ × ℤ) → Finset (ℤ × ℤ))
    (K : Fin A.orbitCount → ℕ)
    (hcovering : ∀ z : ℤ × ℤ, ∃ i g, z ∈ sites i g ∧
      dist (grid z.1 z.2) (A.orbitPosition i g) ≤ A.radius i)
    (hcap : ∀ i g, (sites i g).card ≤ K i) :
    A.cellArea ≤ ∑ i, (K i : ℝ) := by
  apply A.cellArea_le_window_average sites _ hcovering
  intro B
  filter_upwards with n
  let J := Finset.Icc (-(B:ℤ)) ((n:ℤ)+B)
  have hcard : (J ×ˢ J).card = (n+2*B+1)^2 := by
    rw [Finset.card_product, pow_two]
    have hj : J.card = n+2*B+1 := by rw [Int.card_Icc]; omega
    rw [hj]
  calc
    _ ≤ ∑ i, ∑ _g ∈ J ×ˢ J, (K i : ℝ) := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun g _ => by exact_mod_cast hcap i g
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard]
      push_cast
      ring

/-- The incidence-capacity version uses all the integer sites in each
closed disc. The assigned version can instead use a single owner per site. -/
theorem Arrangement.cellArea_le_capacity_sum (A : Arrangement) (K : Fin A.orbitCount → ℕ)
    (hcap : ∀ i g, (discSiteFinset (A.orbitPosition i g) (A.radius i)).card ≤ K i) :
    A.cellArea ≤ ∑ i, (K i : ℝ) := by
  apply A.cellArea_le_assigned_capacity_sum
    (fun i g => discSiteFinset (A.orbitPosition i g) (A.radius i)) K _ hcap
  intro z
  obtain ⟨i,a,b,h⟩ := A.cover z.1 z.2
  have hd : dist (grid z.1 z.2) (A.orbitPosition i (a,b)) ≤ A.radius i := by
    simpa only [A.orbitPosition_eq] using h
  exact ⟨i,(a,b),mem_discSiteFinset.mpr hd,hd⟩

/-- Select one covering address for each integer grid site. -/
def Arrangement.siteOwner (A : Arrangement) (z : ℤ × ℤ) : DiscAddress A :=
  (A.covered_by_address z.1 z.2).choose

theorem Arrangement.siteOwner_covers (A : Arrangement) (z : ℤ × ℤ) :
    dist (grid z.1 z.2) (A.siteOwner z).position ≤ (A.siteOwner z).size :=
  (A.covered_by_address z.1 z.2).choose_spec

def Arrangement.assignedSites (A : Arrangement) (i : Fin A.orbitCount) (g : ℤ × ℤ) :
    Finset (ℤ × ℤ) := by
  classical
  exact (discSiteFinset (A.orbitPosition i g) (A.radius i)).filter
    (fun z => A.siteOwner z = DiscAddress.mk i g.1 g.2)

theorem Arrangement.assigned_cover (A : Arrangement) (z : ℤ × ℤ) :
    ∃ i g, z ∈ A.assignedSites i g ∧
      dist (grid z.1 z.2) (A.orbitPosition i g) ≤ A.radius i := by
  classical
  let d := A.siteOwner z
  let g := (d.i,d.j)
  have hd : dist (grid z.1 z.2) (A.orbitPosition d.index g) ≤ A.radius d.index := by
    rw [A.orbitPosition_address]
    exact A.siteOwner_covers z
  refine ⟨d.index,g,?_,hd⟩
  exact Finset.mem_filter.mpr ⟨mem_discSiteFinset.mpr hd,rfl⟩

theorem Arrangement.cellArea_le_owner_capacity_sum (A : Arrangement) (K : Fin A.orbitCount → ℕ)
    (hcap : ∀ i g, (A.assignedSites i g).card ≤ K i) :
    A.cellArea ≤ ∑ i, (K i : ℝ) :=
  A.cellArea_le_assigned_capacity_sum A.assignedSites K A.assigned_cover hcap

end

end GlobalOptimality

end
