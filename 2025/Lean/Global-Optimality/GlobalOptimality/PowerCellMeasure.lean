module

public import GlobalOptimality.PowerCells

@[expose] public section

open Set MeasureTheory

namespace GlobalOptimality

noncomputable section

def powerLinear (c d : ℂ) : ℂ →ₗ[ℝ] ℝ :=
  (d.re-c.re) • Complex.reCLM.toLinearMap + (d.im-c.im) • Complex.imCLM.toLinearMap

theorem powerLinear_apply (c d x : ℂ) :
    powerLinear c d x = (d.re-c.re)*x.re+(d.im-c.im)*x.im := by
  rfl

def powerConstant (c d : ℂ) (r s : ℝ) :=
  c.re^2+c.im^2-d.re^2-d.im^2-r^2+s^2

theorem discPower_sub (c d x : ℂ) (r s : ℝ) :
    discPower c r x-discPower d s x = 2*powerLinear c d x+powerConstant c d r s := by
  unfold discPower powerConstant
  rw [dist_sq_coordinates,dist_sq_coordinates,powerLinear_apply]
  ring

/-- A tie between two different centres lies in a proper affine subspace
and hence has Lebesgue measure zero. -/
theorem discPower_tie_null {c d : ℂ} (hne : c ≠ d) (r s : ℝ) :
    volume {x | discPower c r x = discPower d s x} = 0 := by
  let L := powerLinear c d
  let k := -powerConstant c d r s/2
  let E : AffineSubspace ℝ ℂ := (affineSpan ℝ ({k} : Set ℝ)).comap L.toAffineMap
  have hE (x : ℂ) : x ∈ E ↔ L x=k := by
    change x ∈ (↑E : Set ℂ) ↔ _
    simp [E,AffineSubspace.coe_comap]
  have hn : E ≠ ⊤ := by
    intro htop
    have hz : L 0 = k := (hE 0).mp (by simp [htop])
    have hd : L (d-c) = k := (hE _).mp (by simp [htop])
    rw [map_zero] at hz
    have hval : L (d-c) = dist d c ^ 2 := by
      rw [dist_sq_coordinates]
      simp only [L,powerLinear_apply,Complex.sub_re,Complex.sub_im]
      ring
    have hpos : 0 < dist d c := dist_pos.mpr (Ne.symm hne)
    nlinarith only [hd,hz,hval,sq_pos_of_pos hpos]
  have hsub : {x | discPower c r x = discPower d s x} ⊆ (E : Set ℂ) := by
    intro x hx
    apply (hE x).mpr
    have h := discPower_sub c d x r s
    change discPower c r x = discPower d s x at hx
    dsimp [L,k]
    linarith
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume E hn)

theorem DiscAddress.position_ne {A : Arrangement} {d e : DiscAddress A} (hne : d ≠ e) :
    d.position ≠ e.position := by
  intro h
  have hs := DiscAddress.separation hne
  rw [h,dist_self] at hs
  have h₁ : 0 < d.size := A.radius_pos d.index
  have h₂ : 0 < e.size := A.radius_pos e.index
  linarith

/-- Distinct selected addresses have cells with null intersection. -/
theorem Arrangement.powerCell_aedisjoint (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) {d e : DiscAddress A} (hd : d.index ∈ I) (he : e.index ∈ I)
    (hne : d ≠ e) : AEDisjoint volume (A.powerCell I ρ d) (A.powerCell I ρ e) := by
  change volume (A.powerCell I ρ d ∩ A.powerCell I ρ e) = 0
  apply measure_mono_null _ (discPower_tie_null (DiscAddress.position_ne hne) (ρ d.index) (ρ e.index))
  intro x hx
  exact le_antisymm (hx.1 e he) (hx.2 d hd)

/-- A cell stays in a bounded ball around its own centre because at each
point another translate of that same orbit is uniformly close. -/
theorem Arrangement.powerCell_subset_ball (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (d : DiscAddress A) (hd : d.index ∈ I) :
    A.powerCell I ρ d ⊆ Metric.closedBall d.position (‖A.u‖+‖A.v‖) := by
  intro x hx
  obtain ⟨e,he,hnear⟩ := A.orbit_relatively_dense d.index x
  have h := hx e (he.symm ▸ hd)
  unfold discPower at h
  rw [he] at h
  have hsq := pow_le_pow_left₀ dist_nonneg hnear 2
  change dist x d.position ≤ ‖A.u‖+‖A.v‖
  by_contra! hn
  have hp := pow_lt_pow_left₀ hn (by positivity : 0 ≤ ‖A.u‖+‖A.v‖) (by decide : 2 ≠ 0)
  linarith

theorem Arrangement.powerCell_compact (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (d : DiscAddress A) (hd : d.index ∈ I) :
    IsCompact (A.powerCell I ρ d) :=
  (isCompact_closedBall _ _).of_isClosed_subset (A.powerCell_closed I ρ d)
    (A.powerCell_subset_ball I ρ d hd)

theorem power_comparison_convex (c d : ℂ) (r s : ℝ) {x y : ℂ} {a b : ℝ}
    (hx : discPower c r x ≤ discPower d s x) (hy : discPower c r y ≤ discPower d s y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    discPower c r (a • x+b • y) ≤ discPower d s (a • x+b • y) := by
  have hx' := sub_nonpos.mpr hx
  have hy' := sub_nonpos.mpr hy
  rw [discPower_sub] at hx' hy'
  apply sub_nonpos.mp
  rw [discPower_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hx'' := mul_nonpos_of_nonneg_of_nonpos ha hx'
  have hy'' := mul_nonpos_of_nonneg_of_nonpos hb hy'
  have heq : (a+b)*powerConstant c d r s = powerConstant c d r s := by rw [hab,one_mul]
  nlinarith only [hx'',hy'',heq]

/-- Each pairwise comparison defining a power cell is an affine
half-plane, so the full cell is convex. -/
theorem Arrangement.powerCell_convex (A : Arrangement) (I : Finset (Fin A.orbitCount))
    (ρ : Fin A.orbitCount → ℝ) (d : DiscAddress A) : Convex ℝ (A.powerCell I ρ d) := by
  intro x hx y hy a b ha hb hab e he
  exact power_comparison_convex _ _ _ _ (hx e he) (hy e he) ha hb hab

/-- Clearance at an active triple of the power diagram, stated for any
replacement radii whose translates satisfy the packing separation. -/
theorem power_active_triple_clearance {A : Arrangement} (ρ : Fin A.orbitCount → ℝ)
    {d e f : DiscAddress A} {x : ℂ}
    (hd : 0 < ρ d.index) (he : 0 < ρ e.index) (hf : 0 < ρ f.index)
    (hde : ρ d.index+ρ e.index ≤ dist d.position e.position)
    (hef : ρ e.index+ρ f.index ≤ dist e.position f.position)
    (hfd : ρ f.index+ρ d.index ≤ dist f.position d.position)
    (ht₁ : discPower d.position (ρ d.index) x = discPower e.position (ρ e.index) x)
    (ht₂ : discPower d.position (ρ d.index) x = discPower f.position (ρ f.index) x) :
    (ρ d.index)*(ρ e.index)*(ρ f.index)/((ρ d.index)+(ρ e.index)+(ρ f.index)) ≤
      discPower d.position (ρ d.index) x := by
  apply triple_power_lower (x := d.position-x) (y := e.position-x) (z := f.position-x)
    hd he hf
    (by rwa [dist_sub_right]) (by rwa [dist_sub_right]) (by rwa [dist_sub_right])
  · rw [← dist_eq_norm,dist_comm d.position x]
    unfold discPower
    ring
  · rw [← dist_eq_norm,dist_comm e.position x,ht₁]
    unfold discPower
    ring
  · rw [← dist_eq_norm,dist_comm f.position x,ht₂]
    unfold discPower
    ring

end

end GlobalOptimality

end
