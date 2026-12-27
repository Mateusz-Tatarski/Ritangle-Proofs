module

public import GlobalOptimality.SectorPartition

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace GlobalOptimality

theorem normalFrame_injective {c e : ℂ} (hne : c ≠ e) :
    Function.Injective (normalFrame c e) := by
  intro x y h
  have he := normalFrame_dist hne x y
  rw [h,dist_self] at he
  exact dist_eq_zero.mp he.symm

theorem normalFrame_convexCombo (c e x y : ℂ) (a b : ℝ) (hab : a+b=1) :
    normalFrame c e (a • x+b • y)=a • normalFrame c e x+b • normalFrame c e y := by
  have hh : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  change normalRotation c e*((a:ℂ)*x+(b:ℂ)*y-c)=
    (a:ℂ)*(normalRotation c e*(x-c))+(b:ℂ)*(normalRotation c e*(y-c))
  linear_combination (normalRotation c e*c)*hh

/-- A triangle in the frame, with base endpoints p and q, lies in every
convex set containing those points and the apex c. -/
theorem sideTriangle_subset_convex {C : Set ℂ} {c e p q : ℂ} {d a b : ℝ}
    (hC : Convex ℝ C) (hc : c ∈ C) (hp : p ∈ C) (hq : q ∈ C)
    (hne : c ≠ e) (hd : 0 < d)
    (hp' : normalFrame c e p = point d (d*a))
    (hq' : normalFrame c e q = point d (d*b)) :
    physicalSideTriangle c e d a b ⊆ C := by
  intro z hz
  let w := normalFrame c e z
  change (w.re ∈ Ioc 0 d) ∧ w.re*a < w.im ∧ w.im < w.re*b at hz
  obtain ⟨⟨hpos,hmax⟩,hlo,hhi⟩ := hz
  have hab : a < b := (mul_lt_mul_iff_right₀ hpos).1 (hlo.trans hhi)
  let t := w.re/d
  let u := (w.im/w.re-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg hpos.le hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).2 hmax
  have hlo' := (lt_div_iff₀ hpos).2 (by simpa [mul_comm] using hlo)
  have hhi' := (div_lt_iff₀ hpos).2 (by simpa [mul_comm] using hhi)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlo'.le) (sub_pos.mpr hab).le
  have hu₁ : u ≤ 1 := (div_le_one (sub_pos.mpr hab)).2 (by linarith)
  let Y := (1-u) • p+u • q
  have hY : Y ∈ C := hC hp hq (sub_nonneg.mpr hu₁) hu (by ring)
  have hY' : normalFrame c e Y=(1-u) • point d (d*a)+u • point d (d*b) := by
    unfold Y
    rw [normalFrame_convexCombo c e p q (1-u) u (by ring),hp',hq']
  let Z := (1-t) • c+t • Y
  have hZ : Z ∈ C := hC hc hY (sub_nonneg.mpr ht₁) ht (by ring)
  suffices Z=z by rwa [← this]
  apply normalFrame_injective hne
  change normalFrame c e ((1-t) • c+t • Y) = w
  have hz0 : (1-t) • (0:ℂ)=0 := by change ((1-t:ℝ):ℂ)*0=0; simp
  rw [normalFrame_convexCombo c e c Y (1-t) t (by ring),normalFrame_center,hz0,zero_add,hY']
  apply Complex.ext
  · simp only [Complex.smul_re,Complex.add_re,smul_eq_mul,point]
    change t*((1-u)*d+u*d)=w.re
    dsimp [t]
    field_simp
    ring
  · simp only [Complex.smul_im,Complex.add_im,smul_eq_mul,point]
    change t*((1-u)*(d*a)+u*(d*b))=w.im
    dsimp [t,u]
    field_simp [sub_pos.mpr hab |>.ne',hpos.ne',hd.ne']
    ring

/-- Endpoints of a power face give a checked physical triangle in the
cell, together with both vertex-distance bounds for the sector estimate. -/
theorem Arrangement.power_face_sector (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ) {s : ℝ} (hs : 0 < s)
    (hr : ∀ i ∈ I, s ≤ ρ i)
    (hsep : ∀ d e : DiscAddress A, d.index ∈ I → e.index ∈ I → d ≠ e →
      ρ d.index+ρ e.index ≤ dist d.position e.position)
    {d e : DiscAddress A} (hd : d.index ∈ I) (he : e.index ∈ I) (hne : d ≠ e)
    (hface : {x ∈ A.powerCell I ρ d | discPower d.position (ρ d.index) x =
      discPower e.position (ρ e.index) x}.Nonempty) :
    ∃ z : SectorSide,
      let r := ρ d.index
      let a := Real.sqrt (r*s^2/(r+2*s))/r
      r ≤ z.normal ∧ z.left ≤ z.right ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.left^2) ∧
      r^2*(1+a^2) ≤ z.normal^2*(1+z.right^2) ∧
      physicalSideTriangle d.position e.position z.normal z.left z.right ⊆ A.powerCell I ρ d ∧
      z.normal = powerSideDistance d.position e.position r (ρ e.index) ∧
      (∃ p q : ℂ, p ∈ A.powerCell I ρ d ∧ q ∈ A.powerCell I ρ d ∧
        normalFrame d.position e.position p = point z.normal (z.normal*z.left) ∧
        normalFrame d.position e.position q = point z.normal (z.normal*z.right)) ∧
      ∀ x ∈ A.powerCell I ρ d,
        discPower d.position r x = discPower e.position (ρ e.index) x →
        z.left ≤ (normalFrame d.position e.position x).im/z.normal ∧
          (normalFrame d.position e.position x).im/z.normal ≤ z.right := by
  let C := A.powerCell I ρ d
  let F := normalFrame d.position e.position
  let r := ρ d.index
  let D := powerSideDistance d.position e.position r (ρ e.index)
  let a := Real.sqrt (r*s^2/(r+2*s))/r
  have hr₀ : 0 < r := hs.trans_le (hr _ hd)
  have hD := powerSideDistance_ge_radius hr₀ (hs.le.trans (hr _ he)) (hsep d e hd he hne)
  have hD₀ : 0 < D := hr₀.trans_le hD
  obtain ⟨p,q,hp,hq,hpD,hqD,hbounds,hvertices⟩ := A.power_face_endpoints I ρ hd he hne hface
  have hn := DiscAddress.position_ne hne
  let l := (F p).im/D
  let u := (F q).im/D
  have hlu : l ≤ u := div_le_div_of_nonneg_right (hbounds q hq hqD).1 hD₀.le
  have hpt : F p=point D (D*l) := by
    apply Complex.ext
    · exact hpD
    · change (F p).im=D*((F p).im/D)
      field_simp [hD₀.ne']
  have hqt : F q=point D (D*u) := by
    apply Complex.ext
    · exact hqD
    · change (F q).im=D*((F q).im/D)
      field_simp [hD₀.ne']
  have hcl (x : ℂ) (hx : x ∈ C) (hpq : x=p ∨ x=q) :
      r^2+r*s^2/(r+2*s) ≤ dist x d.position ^ 2 := by
    have hv := A.powerCell_vertex_clearance I ρ hs hr hsep hd hx (hvertices x hpq)
    unfold discPower at hv
    linarith only [hv]
  have he' : r^2*(1+a^2)=r^2+r*s^2/(r+2*s) := by
    unfold a
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have hh (x : ℂ) (v : ℝ) (h : F x=point D (D*v)) :
      dist x d.position ^ 2=D^2*(1+v^2) := by
    rw [← normalFrame_dist hn,normalFrame_center]
    change dist (F x) 0 ^ 2 = _
    rw [h]
    have he := dist_sq_coordinates (point D (D*v)) 0
    change dist (point D (D*v)) 0 ^ 2 = (D-0)^2+(D*v-0)^2 at he
    rw [he]
    ring
  have hc : d.position ∈ C := A.ball_subset_powerCell I ρ d
    (fun i hi => hs.le.trans (hr i hi)) (fun f hf hne => hsep d f hd hf hne)
    (Metric.mem_closedBall.mpr (by simpa using hr₀.le))
  refine ⟨⟨D,l,u⟩,hD,hlu,?_,?_,?_,rfl,⟨p,q,hp,hq,hpt,hqt⟩,?_⟩
  · change r^2*(1+a^2) ≤ _
    rw [he',← hh p l hpt]
    exact hcl p hp (Or.inl rfl)
  · change r^2*(1+a^2) ≤ _
    rw [he',← hh q u hqt]
    exact hcl q hq (Or.inr rfl)
  · exact sideTriangle_subset_convex (A.powerCell_convex I ρ d) hc hp hq hn hD₀ hpt hqt
  · intro x hx hxT
    have hf := (power_eq_iff_normal hn r (ρ e.index) x).mp hxT
    have h := hbounds x hx hf
    exact ⟨div_le_div_of_nonneg_right h.1 hD₀.le,div_le_div_of_nonneg_right h.2 hD₀.le⟩

end GlobalOptimality

end
