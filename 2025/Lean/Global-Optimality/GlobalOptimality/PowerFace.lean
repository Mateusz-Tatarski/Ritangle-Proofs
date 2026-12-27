module

public import GlobalOptimality.PowerCellVertices
public import GlobalOptimality.SectorFan

@[expose] public section

open Set

namespace GlobalOptimality

noncomputable section

/-- The normal frame of the bisector of two different centres. -/
def normalRotation (c e : ℂ) : ℂ :=
  point ((e.re-c.re)/dist c e) (-(e.im-c.im)/dist c e)

def normalFrame (c e x : ℂ) : ℂ := normalRotation c e * (x-c)

theorem normalRotation_norm {c e : ℂ} (hne : c ≠ e) :
    ‖normalRotation c e‖ = 1 := by
  have hD := dist_pos.mpr hne
  have hsq := dist_sq_coordinates e c
  rw [dist_comm e c] at hsq
  have h := planeDot_norm_sq (normalRotation c e)
  change ((e.re-c.re)/dist c e)*((e.re-c.re)/dist c e)+
    (-(e.im-c.im)/dist c e)*(-(e.im-c.im)/dist c e)=
    ‖normalRotation c e‖^2 at h
  have hs : ‖normalRotation c e‖^2 = 1 := by
    rw [← h]
    field_simp [hD.ne']
    linarith only [hsq]
  nlinarith [norm_nonneg (normalRotation c e)]

theorem normalFrame_dist {c e : ℂ} (hne : c ≠ e) (x y : ℂ) :
    dist (normalFrame c e x) (normalFrame c e y) = dist x y := by
  unfold normalFrame
  rw [dist_eq_norm,← mul_sub,show x-c-(y-c)=x-y by abel,norm_mul,
    normalRotation_norm hne,one_mul,← dist_eq_norm]

theorem normalFrame_center (c e : ℂ) : normalFrame c e c = 0 := by
  simp [normalFrame]

theorem normalFrame_other {c e : ℂ} (hne : c ≠ e) :
    normalFrame c e e = point (dist c e) 0 := by
  have hD := dist_pos.mpr hne
  have hsq := dist_sq_coordinates e c
  rw [dist_comm e c] at hsq
  apply Complex.ext
  · simp only [normalFrame, normalRotation, point, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    field_simp [hD.ne']
    linarith only [hsq]
  · simp only [normalFrame, normalRotation, point, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring

def powerSideDistance (c e : ℂ) (r s : ℝ) :=
  (dist c e ^ 2+r^2-s^2)/(2*dist c e)

/-- In its normal frame the comparison is a single coordinate bound. -/
theorem power_le_iff_normal {c e : ℂ} (hne : c ≠ e) (r s : ℝ) (x : ℂ) :
    discPower c r x ≤ discPower e s x ↔
      (normalFrame c e x).re ≤ powerSideDistance c e r s := by
  have h₁ := dist_sq_coordinates (normalFrame c e x) (normalFrame c e c)
  have h₂ := dist_sq_coordinates (normalFrame c e x) (normalFrame c e e)
  rw [normalFrame_dist hne,normalFrame_center] at h₁
  rw [normalFrame_dist hne,normalFrame_other hne] at h₂
  have hD := dist_pos.mpr hne
  unfold discPower powerSideDistance
  rw [le_div_iff₀ (by positivity : 0 < 2*dist c e)]
  change dist x c ^ 2 = ((normalFrame c e x).re-0)^2+((normalFrame c e x).im-0)^2 at h₁
  change dist x e ^ 2 =
    ((normalFrame c e x).re-dist c e)^2+((normalFrame c e x).im-0)^2 at h₂
  constructor <;> intro h <;> nlinarith only [h₁,h₂,h]

theorem power_eq_iff_normal {c e : ℂ} (hne : c ≠ e) (r s : ℝ) (x : ℂ) :
    discPower c r x = discPower e s x ↔
      (normalFrame c e x).re = powerSideDistance c e r s := by
  have h₁ := dist_sq_coordinates (normalFrame c e x) (normalFrame c e c)
  have h₂ := dist_sq_coordinates (normalFrame c e x) (normalFrame c e e)
  rw [normalFrame_dist hne,normalFrame_center] at h₁
  rw [normalFrame_dist hne,normalFrame_other hne] at h₂
  have hD := dist_pos.mpr hne
  unfold discPower powerSideDistance
  rw [eq_div_iff (by positivity : (2*dist c e) ≠ 0)]
  change dist x c ^ 2 = ((normalFrame c e x).re-0)^2+((normalFrame c e x).im-0)^2 at h₁
  change dist x e ^ 2 =
    ((normalFrame c e x).re-dist c e)^2+((normalFrame c e x).im-0)^2 at h₂
  constructor <;> intro h <;> nlinarith only [h₁,h₂,h]

theorem powerSideDistance_ge_radius {c e : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hd : r+s ≤ dist c e) :
    r ≤ powerSideDistance c e r s := by
  have hD : 0 < dist c e := by linarith
  unfold powerSideDistance
  apply (le_div_iff₀ (by positivity)).2
  have hp := pow_le_pow_left₀ hs (show s ≤ dist c e-r by linarith) 2
  nlinarith only [hp]

theorem normalFrame_midpoint {c e x y z : ℂ} (h : y+z=x+x) :
    normalFrame c e y+normalFrame c e z=normalFrame c e x+normalFrame c e x := by
  unfold normalFrame
  rw [← mul_add,← mul_add]
  congr 1
  linear_combination h

/-- The endpoints of a nonempty supporting face are vertices. A singleton
face is allowed, with the same vertex at both ends. -/
theorem Arrangement.power_face_endpoints (A : Arrangement)
    (I : Finset (Fin A.orbitCount)) (ρ : Fin A.orbitCount → ℝ)
    {d e : DiscAddress A} (hd : d.index ∈ I) (he : e.index ∈ I) (hne : d ≠ e)
    (hneF : {x ∈ A.powerCell I ρ d | discPower d.position (ρ d.index) x =
      discPower e.position (ρ e.index) x}.Nonempty) :
    ∃ p q : ℂ, p ∈ A.powerCell I ρ d ∧ q ∈ A.powerCell I ρ d ∧
      let F := normalFrame d.position e.position
      let D := powerSideDistance d.position e.position (ρ d.index) (ρ e.index)
      (F p).re = D ∧ (F q).re = D ∧
      (∀ x ∈ A.powerCell I ρ d, (F x).re = D → (F p).im ≤ (F x).im ∧ (F x).im ≤ (F q).im) ∧
      (∀ x : ℂ, x = p ∨ x = q → ∀ y z : ℂ,
        y ∈ A.powerCell I ρ d → z ∈ A.powerCell I ρ d → y+z=x+x → y=z) := by
  let C := A.powerCell I ρ d
  let F := normalFrame d.position e.position
  let D := powerSideDistance d.position e.position (ρ d.index) (ρ e.index)
  let S := {x ∈ C | discPower d.position (ρ d.index) x = discPower e.position (ρ e.index) x}
  have hs : IsCompact S := (A.powerCell_compact I ρ d hd).inter_right
    (isClosed_eq (discPower_continuous _ _) (discPower_continuous _ _))
  have hcon : Continuous (fun x => (F x).im) := by
    dsimp [F,normalFrame]
    fun_prop
  obtain ⟨p,hp,hpl⟩ := hs.exists_isMinOn hneF hcon.continuousOn
  obtain ⟨q,hq,hqu⟩ := hs.exists_isMaxOn hneF hcon.continuousOn
  have hn := DiscAddress.position_ne hne
  have hpD : (F p).re = D := (power_eq_iff_normal hn _ _ _).mp hp.2
  have hqD : (F q).re = D := (power_eq_iff_normal hn _ _ _).mp hq.2
  have hb (x : ℂ) (hx : x ∈ C) : (F x).re ≤ D :=
    (power_le_iff_normal hn _ _ _).mp (hx e he)
  have hget (x : ℂ) (hx : x ∈ C) (heq : (F x).re = D) : x ∈ S :=
    ⟨hx,(power_eq_iff_normal hn _ _ _).mpr heq⟩
  refine ⟨p,q,hp.1,hq.1,hpD,hqD,fun x hx hD => ⟨hpl (hget x hx hD),hqu (hget x hx hD)⟩,?_⟩
  intro x hxp y z hy hz hmid
  have hh := normalFrame_midpoint (c := d.position) (e := e.position) hmid
  change F y+F z=F x+F x at hh
  have hre := congrArg Complex.re hh
  have him := congrArg Complex.im hh
  simp only [Complex.add_re] at hre
  simp only [Complex.add_im] at him
  have hxD : (F x).re=D := hxp.elim (fun h => h.symm ▸ hpD) (fun h => h.symm ▸ hqD)
  have hyD : (F y).re=D := by linarith only [hre,hxD,hb y hy,hb z hz]
  have hzD : (F z).re=D := by linarith only [hre,hxD,hb y hy,hb z hz]
  have him' : (F y).im=(F z).im := by
    rcases hxp with rfl | rfl
    · have hyi : (F x).im ≤ (F y).im := hpl (hget y hy hyD)
      have hzi : (F x).im ≤ (F z).im := hpl (hget z hz hzD)
      linarith only [him,hyi,hzi]
    · have hyi : (F y).im ≤ (F x).im := hqu (hget y hy hyD)
      have hzi : (F z).im ≤ (F x).im := hqu (hget z hz hzD)
      linarith only [him,hyi,hzi]
  have hF : F y=F z := Complex.ext (hyD.trans hzD.symm) him'
  have hdist := normalFrame_dist hn y z
  change dist (F y) (F z)=dist y z at hdist
  rw [hF,dist_self] at hdist
  exact dist_eq_zero.mp hdist.symm

end

end GlobalOptimality

end
