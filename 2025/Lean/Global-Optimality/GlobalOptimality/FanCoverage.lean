module

public import GlobalOptimality.FanRays

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace GlobalOptimality

/-- If selected sides meet every boundary point, their open unit sectors
cover the unit ball almost everywhere. The only missed directions go
through a side endpoint. -/
theorem Arrangement.power_fan_covers_ae (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {d : DiscAddress A} (hd : d.index ∈ I)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall d.position r ⊆ A.powerCell I ρ d)
    {ι : Type*} (J : Finset ι) (normal leftEnd rightEnd : ι → ℂ) (side : ι → SectorSide)
    (hne : ∀ i ∈ J, d.position ≠ normal i)
    (hpos : ∀ i ∈ J, 0 < (side i).normal)
    (hends : ∀ i ∈ J,
      normalFrame d.position (normal i) (leftEnd i) =
        point (side i).normal ((side i).normal*(side i).left) ∧
      normalFrame d.position (normal i) (rightEnd i) =
        point (side i).normal ((side i).normal*(side i).right))
    (hfaces : ∀ x ∈ A.powerCell I ρ d, x ∉ interior (A.powerCell I ρ d) →
      ∃ i ∈ J, let w := normalFrame d.position (normal i) x
      w.re = (side i).normal ∧
      (side i).left ≤ w.im/(side i).normal ∧ w.im/(side i).normal ≤ (side i).right) :
    Metric.ball d.position 1 ≤ᵐ[volume]
      ⋃ i ∈ J, physicalUnitSector d.position (normal i) (side i).left (side i).right := by
  classical
  let c := d.position
  let Ends := insert c ((J.image leftEnd) ∪ (J.image rightEnd))
  let line := fun p : ℂ => {z : ℂ | ∃ t : ℝ, z=c+(t:ℂ)*(p-c)}
  let bad := ⋃ p ∈ Ends, line p
  have hbad : volume bad=0 := by
    have h := measure_biUnion_finset_le (μ := volume) Ends line
    simp only [line,through_line_null,Finset.sum_const_zero] at h
    exact le_antisymm h bot_le
  have hgood : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ bad := by
    rw [ae_iff]
    simpa using hbad
  filter_upwards [hgood] with x hx hxball
  have hxne : x ≠ c := by
    intro he
    apply hx
    simp only [bad,mem_iUnion]
    exact ⟨c,Finset.mem_insert_self _ _,0,by simp [he]⟩
  have hxd : 0 < dist x c := dist_pos.mpr hxne
  have hxd' : dist x c < 1 := Metric.mem_ball.mp hxball
  let sample := c+(r:ℂ)*(x-c)
  have hsample : dist sample c = r*dist x c := by
    rw [dist_eq_norm,show sample-c=(r:ℂ)*(x-c) by dsimp [sample]; abel,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm]
  have hin : sample ∈ A.powerCell I ρ d := by
    apply hball
    have hmul : r*dist x c ≤ r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hxd'.le hr.le
    exact Metric.mem_closedBall.mpr (hsample.trans_le hmul)
  have hsampleNe : sample ≠ c := by
    intro h
    rw [h,dist_self] at hsample
    exact (mul_pos hr hxd).ne' hsample.symm
  obtain ⟨t,ht,htin,htout⟩ := A.power_ray_boundary I ρ hd hin hsampleNe
  let k := t*r
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le ht) hr
  let y := c+(k:ℂ)*(x-c)
  have hy : y=c+(t:ℂ)*(sample-c) := by dsimp [y,k,sample]; push_cast; ring
  have hyin : y ∈ A.powerCell I ρ d := hy ▸ htin
  have hyout : y ∉ interior (A.powerCell I ρ d) := hy ▸ htout
  obtain ⟨i,hi,hyre,hyl,hyu⟩ := hfaces y hyin hyout
  let F := normalFrame c (normal i)
  let D := (side i).normal
  have hD : 0 < D := hpos i hi
  change (F y).re=D at hyre
  have hscale : F y=(k:ℂ)*F x := normalFrame_radial c (normal i) x k
  have hrscale : (F y).re=k*(F x).re := by rw [hscale]; simp [Complex.mul_re]
  have hiscale : (F y).im=k*(F x).im := by rw [hscale]; simp [Complex.mul_im]
  have hxr : 0 < (F x).re := by
    by_contra! hno
    linarith only [hyre,hrscale,hD,mul_nonpos_of_nonneg_of_nonpos hk.le hno]
  have hrat : (F y).im/D=(F x).im/(F x).re := by
    rw [← hyre,hrscale,hiscale]
    field_simp [hk.ne',hxr.ne']
  change (side i).left ≤ (F y).im/D at hyl
  change (F y).im/D ≤ (side i).right at hyu
  have hcoeff (q : ℂ) (h : y=q) : x=c+((k⁻¹:ℝ):ℂ)*(q-c) := by
    rw [← h]
    have he : y-c=(k:ℂ)*(x-c) := by dsimp [y]; abel
    rw [he,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hk.ne',Complex.ofReal_one,one_mul]
    abel
  have hleft : (side i).left < (F y).im/D := by
    by_contra! hn
    have he : (F y).im=D*(side i).left := by
      have hh := (div_eq_iff hD.ne').1 (le_antisymm hn hyl)
      linarith only [hh,mul_comm D (side i).left]
    have hF : F y=F (leftEnd i) := by
      rw [show F (leftEnd i)=point D (D*(side i).left) from (hends i hi).1]
      exact Complex.ext hyre he
    have hh := normalFrame_injective (hne i hi) hF
    apply hx
    simp only [bad,mem_iUnion]
    exact ⟨leftEnd i,Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hi)),k⁻¹,hcoeff _ hh⟩
  have hright : (F y).im/D < (side i).right := by
    by_contra! hn
    have he : (F y).im=D*(side i).right := by
      have hh := (div_eq_iff hD.ne').1 (le_antisymm hyu hn)
      linarith only [hh,mul_comm D (side i).right]
    have hF : F y=F (rightEnd i) := by
      rw [show F (rightEnd i)=point D (D*(side i).right) from (hends i hi).2]
      exact Complex.ext hyre he
    have hh := normalFrame_injective (hne i hi) hF
    apply hx
    simp only [bad,mem_iUnion]
    exact ⟨rightEnd i,Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hi)),k⁻¹,hcoeff _ hh⟩
  change x ∈ ⋃ j ∈ J, physicalUnitSector d.position (normal j) (side j).left (side j).right
  simp only [mem_iUnion]
  refine ⟨i,hi,?_⟩
  change (‖F x‖ ∈ Ioc 0 1) ∧ Complex.arg (F x) ∈
    Ioo (Real.arctan (side i).left) (Real.arctan (side i).right)
  have hnorm : ‖F x‖=dist x c := by
    rw [← dist_zero_right]
    exact (congrArg (dist (F x)) (normalFrame_center c (normal i))).symm.trans
      (normalFrame_dist (hne i hi) x c)
  rw [hnorm,arg_eq_arctan_slope hxr,← hrat]
  exact ⟨⟨hxd,hxd'.le⟩,Real.arctan_strictMono hleft,Real.arctan_strictMono hright⟩

end GlobalOptimality

end
