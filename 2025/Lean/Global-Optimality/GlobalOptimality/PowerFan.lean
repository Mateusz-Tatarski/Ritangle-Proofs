module

public import GlobalOptimality.FanDisjoint

@[expose] public section

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace GlobalOptimality

/-- All competitors touching a fixed power cell form a finite set. -/
theorem Arrangement.power_face_addresses_finite (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {d : DiscAddress A} (hd : d.index ∈ I) :
    {e : DiscAddress A | e.index ∈ I ∧ d ≠ e ∧
      ∃ x ∈ A.powerCell I ρ d, discPower d.position (ρ d.index) x =
        discPower e.position (ρ e.index) x}.Finite := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image I (fun i => (ρ i)^2) ⟨d.index,hd⟩
  let D := ‖A.u‖+‖A.v‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine (A.finite_positions_in_closedBall d.position (2*D+|ρ j|)).subset ?_
  rintro e ⟨he,_,x,hx,htie⟩
  have hxd : dist x d.position ≤ D := A.powerCell_subset_ball I ρ d hd hx
  have hxd₂ := pow_le_pow_left₀ dist_nonneg hxd 2
  have hmax := hj e.index he
  have hxe : dist x e.position ≤ D+|ρ j| := by
    by_contra! hn
    have hsq := pow_lt_pow_left₀ hn (add_nonneg hD (abs_nonneg _)) (by decide : 2 ≠ 0)
    unfold discPower at htie
    nlinarith only [hsq,hxd₂,hmax,htie,sq_nonneg (ρ d.index),sq_abs (ρ j),
      mul_nonneg hD (abs_nonneg (ρ j))]
  change dist e.position d.position ≤ 2*D+|ρ j|
  linarith only [hxd,hxe,dist_triangle e.position x d.position,dist_comm e.position x]

/-- A sufficient assembly criterion for the local packing cost. The open
faces must have no ties with another distinct competitor. -/
theorem Arrangement.powerCell_sector_cost (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {s : ℝ} (hs : 0 < s) (hr : ∀ i ∈ I, s ≤ ρ i)
    (hsep : ∀ d e : DiscAddress A, d.index ∈ I → e.index ∈ I → d ≠ e →
      ρ d.index+ρ e.index ≤ dist d.position e.position)
    {d : DiscAddress A} (hd : d.index ∈ I) :
    let r := ρ d.index
    ENNReal.ofReal (Real.pi*r^2*sectorRatio (Real.sqrt (r*s^2/(r+2*s))/r)) ≤
      volume (A.powerCell I ρ d) := by
  classical
  let C := A.powerCell I ρ d
  let r := ρ d.index
  let a := Real.sqrt (r*s^2/(r+2*s))/r
  have hr₀ : 0 < r := hs.trans_le (hr _ hd)
  have ha : 0 < a := by dsimp [a]; positivity
  let J := (A.power_face_addresses_finite I ρ hd).toFinset
  have hJ (e : DiscAddress A) : e ∈ J ↔ e.index ∈ I ∧ d ≠ e ∧
      ∃ x ∈ C, discPower d.position r x = discPower e.position (ρ e.index) x :=
    Set.Finite.mem_toFinset _
  let F := fun e : DiscAddress A => normalFrame d.position e.position
  let D := fun e : DiscAddress A => powerSideDistance d.position e.position r (ρ e.index)
  let N := fun e : DiscAddress A => e.position
  have hex (e : DiscAddress A) (he : e ∈ J) :=
    A.power_face_sector I ρ hs hr hsep hd ((hJ e).1 he).1 ((hJ e).1 he).2.1 ((hJ e).1 he).2.2
  let side (e : DiscAddress A) : SectorSide :=
    if he : e ∈ J then (hex e he).choose else ⟨0,0,0⟩
  have hside (e : DiscAddress A) (he : e ∈ J) :
      r ≤ (side e).normal ∧ (side e).left ≤ (side e).right ∧
      r^2*(1+a^2) ≤ (side e).normal^2*(1+(side e).left^2) ∧
      r^2*(1+a^2) ≤ (side e).normal^2*(1+(side e).right^2) ∧
      physicalSideTriangle d.position (N e) (side e).normal (side e).left (side e).right ⊆ C ∧
      (side e).normal = D e ∧
      (∃ p q : ℂ, p ∈ C ∧ q ∈ C ∧
        F e p = point (side e).normal ((side e).normal*(side e).left) ∧
        F e q = point (side e).normal ((side e).normal*(side e).right)) ∧
      ∀ x ∈ C, discPower d.position r x = discPower e.position (ρ e.index) x →
        (side e).left ≤ (F e x).im/(side e).normal ∧
        (F e x).im/(side e).normal ≤ (side e).right := by
    simpa only [side,dif_pos he] using (hex e he).choose_spec
  have hend (e : DiscAddress A) (he : e ∈ J) := (hside e he).2.2.2.2.2.2.1
  let p (e : DiscAddress A) := if he : e ∈ J then (hend e he).choose else 0
  let q (e : DiscAddress A) := if he : e ∈ J then (hend e he).choose_spec.choose else 0
  have hpq (e : DiscAddress A) (he : e ∈ J) :
      p e ∈ C ∧ q e ∈ C ∧ F e (p e) = point (side e).normal ((side e).normal*(side e).left) ∧
        F e (q e) = point (side e).normal ((side e).normal*(side e).right) := by
    simpa only [p,q,dif_pos he] using (hend e he).choose_spec.choose_spec
  have hne (e : DiscAddress A) (he : e ∈ J) : d.position ≠ N e :=
    DiscAddress.position_ne ((hJ e).1 he).2.1
  have hpos (e : DiscAddress A) (he : e ∈ J) : 0 < (side e).normal :=
    hr₀.trans_le (hside e he).1
  have hball : Metric.closedBall d.position r ⊆ C :=
    A.ball_subset_powerCell I ρ d (fun i hi => hs.le.trans (hr i hi))
      (fun e he hde => hsep d e hd he hde)
  have hcover := A.power_fan_covers_ae I ρ hd hr₀ hball J N p q side hne hpos
    (fun e he => (hpq e he).2.2) (by
      intro x hx hxi
      obtain ⟨e,he,hde,htie⟩ := A.power_boundary_has_face I ρ hd hx hxi
      have hj := (hJ e).2 ⟨he,hde,x,hx,htie⟩
      refine ⟨e,hj,?_,(hside e hj).2.2.2.2.2.2.2 x hx htie⟩
      rw [(hside e hj).2.2.2.2.2.1]
      exact (power_eq_iff_normal (hne e hj) _ _ _).1 htie)
  apply cell_area_of_sector_partition J C d.position N side hr₀ ha
    (fun e he => ⟨hne e he,(hside e he).1,(hside e he).2.1,
      (hside e he).2.2.1,(hside e he).2.2.2.1⟩)
    (fun e he => (hside e he).2.2.2.2.1) _ hcover
  intro e he f hf hef
  have hb (j : DiscAddress A) (hj : j ∈ J) (x : ℂ) (hx : x ∈ C) :
      (F j x).re ≤ (side j).normal := by
    rw [(hside j hj).2.2.2.2.2.1]
    exact (power_le_iff_normal (hne j hj) _ _ _).1 (hx j ((hJ j).1 hj).1)
  have hbase (j : DiscAddress A) (hj : j ∈ J) (x : ℂ) (hx : (F j x).re=(side j).normal)
      (hl : (side j).normal*(side j).left < (F j x).im)
      (hu : (F j x).im < (side j).normal*(side j).right) : x ∈ C := by
    apply (hside j hj).2.2.2.2.1
    change ((F j x).re ∈ Ioc 0 (side j).normal) ∧
      (F j x).re*(side j).left < (F j x).im ∧ (F j x).im < (F j x).re*(side j).right
    rw [hx]
    exact ⟨⟨hpos j hj,le_rfl⟩,hl,hu⟩
  apply Disjoint.aedisjoint
  apply sideTriangles_disjoint_of_open_bases (hpos e he) (hpos f hf) (hb e he) (hb f hf)
    (hbase e he) (hbase f hf)
  intro x _ hre hl hu hrf
  have heD := (hside e he).2.2.2.2.2.1
  have hfD := (hside f hf).2.2.2.2.2.1
  obtain ⟨hp,hq,hpl,hqu⟩ := hpq e he
  have hei := ((hJ e).1 he).1
  have hfi := ((hJ f).1 hf).1
  have hde := ((hJ e).1 he).2.1
  have hdf := ((hJ f).1 hf).2.1
  have hpl' : (F e (p e)).im = (side e).normal*(side e).left := congrArg Complex.im hpl
  have hqu' : (F e (q e)).im = (side e).normal*(side e).right := congrArg Complex.im hqu
  exact open_power_face_unique hr₀ (hs.trans_le (hr _ hei)) (hs.trans_le (hr _ hfi))
    (hsep d e hd hei hde) (hsep d f hd hfi hdf) (hsep e f hei hfi hef)
    (hp f hfi) (hq f hfi)
    ((congrArg Complex.re hpl).trans heD) ((congrArg Complex.re hqu).trans heD)
    (hre.trans heD) (hpl'.trans_lt hl) (hu.trans_eq hqu'.symm)
    ((power_eq_iff_normal (hne f hf) _ _ _).2 (hrf.trans hfD))

/-- Radius-ratio packing inequality for a periodic subpacking with any
positive replacement radii bounded below by s. -/
theorem Arrangement.radius_ratio_packing (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {s : ℝ} (hs : 0 < s) (hr : ∀ i ∈ I, s ≤ ρ i)
    (hsep : ∀ d e : DiscAddress A, d.index ∈ I → e.index ∈ I → d ≠ e →
      ρ d.index+ρ e.index ≤ dist d.position e.position) :
    ∑ i ∈ I, Real.pi*(ρ i)^2*sectorRatio (Real.sqrt (ρ i*s^2/(ρ i+2*s))/ρ i)
      ≤ A.cellArea := by
  classical
  by_cases hn : I.Nonempty
  · apply A.powerCell_lower_bounds_sum I hn ρ
    · intro i hi
      have hi' := hs.trans_le (hr i hi)
      have ha : 0 < Real.sqrt (ρ i*s^2/(ρ i+2*s))/ρ i := by positivity
      have hb := Real.arctan_pos.mpr ha
      unfold sectorRatio
      positivity
    · intro i hi
      exact A.powerCell_sector_cost I ρ hs hr hsep (d := ⟨i,0,0⟩) hi
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
    exact abs_nonneg _

end GlobalOptimality

end
