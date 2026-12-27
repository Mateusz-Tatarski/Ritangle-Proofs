module

public import GlobalOptimality.FanCoverage

@[expose] public section

namespace GlobalOptimality

/-- Two separated competitors on the same normal ray cannot define the
same supporting line of a positive-radius disc. -/
theorem distinct_bisector_on_ray {r s t D E H : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hD : r+s ≤ D) (hE : r+t ≤ E) (hgap : s+t ≤ |D-E|)
    (h₁ : 2*D*H = D^2+r^2-s^2) (h₂ : 2*E*H = E^2+r^2-t^2) :
    False := by
  wlog h : D ≤ E generalizing s t D E
  · exact this ht hs hE hD (by simpa only [add_comm t s,abs_sub_comm E D] using hgap) h₂ h₁ (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
  have hd : 0 < D := by linarith
  have hineq : 0 ≤ D-H-s := by
    have hh := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ D-s+r by linarith)
    by_contra! hn
    have hh' := mul_neg_of_pos_of_neg hd hn
    nlinarith only [hh,hh',h₁]
  have hg : 0 < E-D := by linarith
  have hp := mul_nonneg hg.le hineq
  have htlarge : (s+(E-D))^2 ≤ t^2 := by
    have hid : t^2-(s+(E-D))^2=2*(E-D)*(D-H-s) := by
      linear_combination h₂-h₁
    linarith only [hid,hp]
  have htlt : t < s+(E-D) := by linarith
  have hh := pow_lt_pow_left₀ htlt ht.le (by decide : 2 ≠ 0)
  linarith

/-- A point of a side triangle maps along its ray to the open base. -/
theorem sideTriangle_ray_to_base {c e z : ℂ} {d a b : ℝ}
    (hz : z ∈ physicalSideTriangle c e d a b) :
    ∃ k : ℝ, 1 ≤ k ∧
      let q := c+(k:ℂ)*(z-c)
      let F := normalFrame c e
      (F q).re = d ∧ d*a < (F q).im ∧ (F q).im < d*b := by
  let w := normalFrame c e z
  change (w.re ∈ Set.Ioc 0 d) ∧ w.re*a < w.im ∧ w.im < w.re*b at hz
  obtain ⟨⟨hpos,hmax⟩,ha,hb⟩ := hz
  let k := d/w.re
  have hk : 1 ≤ k := (le_div_iff₀ hpos).2 (by simpa using hmax)
  have hkp : 0 < k := zero_lt_one.trans_le hk
  have he : k*w.re=d := div_mul_cancel₀ _ hpos.ne'
  refine ⟨k,hk,?_⟩
  dsimp only
  rw [normalFrame_radial]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_zero]
  change k*w.re=d ∧ d*a < k*w.im ∧ k*w.im < d*b
  refine ⟨he,?_,?_⟩
  · calc
      d*a = k*(w.re*a) := by rw [← he]; ring
      _ < _ := mul_lt_mul_of_pos_left ha hkp
  · calc
      k*w.im < k*(w.re*b) := mul_lt_mul_of_pos_left hb hkp
      _ = d*b := by rw [← he]; ring

/-- If the open bases of two supporting triangles share no point,
their interiors along the rays are disjoint. -/
theorem sideTriangles_disjoint_of_open_bases {C : Set ℂ} {c e f : ℂ}
    {d a b D A B : ℝ}
    (hd : 0 < d) (hD : 0 < D)
    (hbound₁ : ∀ p ∈ C, (normalFrame c e p).re ≤ d)
    (hbound₂ : ∀ p ∈ C, (normalFrame c f p).re ≤ D)
    (hbase₁ : ∀ p : ℂ, (normalFrame c e p).re=d →
      d*a < (normalFrame c e p).im → (normalFrame c e p).im < d*b → p ∈ C)
    (hbase₂ : ∀ p : ℂ, (normalFrame c f p).re=D →
      D*A < (normalFrame c f p).im → (normalFrame c f p).im < D*B → p ∈ C)
    (hne : ∀ p ∈ C, (normalFrame c e p).re=d → d*a < (normalFrame c e p).im →
      (normalFrame c e p).im < d*b → (normalFrame c f p).re=D → False) :
    Disjoint (physicalSideTriangle c e d a b) (physicalSideTriangle c f D A B) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨k,hk,hk₁,hk₂,hk₃⟩ := sideTriangle_ray_to_base hz
  obtain ⟨l,hl,hl₁,hl₂,hl₃⟩ := sideTriangle_ray_to_base hz'
  let p := c+(k:ℂ)*(z-c)
  let q := c+(l:ℂ)*(z-c)
  have hp := hbase₁ p hk₁ hk₂ hk₃
  have hq := hbase₂ q hl₁ hl₂ hl₃
  have radialRe (e : ℂ) (t : ℝ) :
      (normalFrame c e (c+(t:ℂ)*(z-c))).re = t*(normalFrame c e z).re := by
    rw [normalFrame_radial]
    simp [Complex.mul_re]
  rw [radialRe] at hk₁ hl₁
  have he : 0 < (normalFrame c e z).re := by
    by_contra! h
    linarith only [hk₁,hd,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hk) h]
  have hf : 0 < (normalFrame c f z).re := by
    by_contra! h
    linarith only [hl₁,hD,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hl) h]
  have hqe := hbound₁ q hq
  have hpf := hbound₂ p hp
  dsimp [p,q] at hqe hpf
  rw [radialRe,← hk₁] at hqe
  rw [radialRe,← hl₁] at hpf
  have heq := le_antisymm ((mul_le_mul_iff_left₀ hf).1 hpf) ((mul_le_mul_iff_left₀ he).1 hqe)
  exact hne p hp (by simpa only [p,radialRe] using hk₁) hk₂ hk₃ (by simpa [p,heq,radialRe] using hl₁)

/-- An open power face cannot also be active for a third disc of a
separated packing. In the normal frame, such a tie would force the
two competitor centres onto the same positive normal ray. -/
theorem open_power_face_unique {c e f p q x : ℂ} {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hce : r+s ≤ dist c e) (hcf : r+t ≤ dist c f) (hef : s+t ≤ dist e f)
    (hp : discPower c r p ≤ discPower f t p) (hq : discPower c r q ≤ discPower f t q)
    (hpr : (normalFrame c e p).re = powerSideDistance c e r s)
    (hqr : (normalFrame c e q).re = powerSideDistance c e r s)
    (hxr : (normalFrame c e x).re = powerSideDistance c e r s)
    (hlo : (normalFrame c e p).im < (normalFrame c e x).im)
    (hhi : (normalFrame c e x).im < (normalFrame c e q).im) :
    discPower c r x ≠ discPower f t x := by
  intro htie
  have hD : 0 < dist c e := by linarith
  have hn : c ≠ e := dist_pos.mp hD
  let F := normalFrame c e
  let H := powerSideDistance c e r s
  let D := dist c e
  let E := (F f).re
  let V := (F f).im
  have hcalc (z : ℂ) (hz : (F z).re=H) :
      discPower c r z-discPower f t z =
        2*H*E+2*(F z).im*V-(E^2+V^2+r^2-t^2) := by
    have hc := dist_sq_coordinates (F z) (F c)
    have hf := dist_sq_coordinates (F z) (F f)
    change dist (normalFrame c e z) (normalFrame c e c)^2 = _ at hc
    change dist (normalFrame c e z) (normalFrame c e f)^2 = _ at hf
    rw [normalFrame_dist hn] at hc hf
    have hc0 : F c=0 := normalFrame_center c e
    change dist z c ^2 = ((F z).re-(F c).re)^2+((F z).im-(F c).im)^2 at hc
    rw [hz,hc0] at hc
    change dist z f ^2 = ((F z).re-E)^2+((F z).im-V)^2 at hf
    rw [hz] at hf
    unfold discPower
    rw [hc,hf]
    simp only [Complex.zero_re,Complex.zero_im,sub_zero]
    ring
  have hp' := hcalc p hpr
  have hq' := hcalc q hqr
  have hx' := hcalc x hxr
  have hV : V=0 := by
    rcases lt_trichotomy V 0 with h | h | h
    · have hh := mul_pos (sub_pos.mpr hlo) (neg_pos.mpr h)
      nlinarith only [hp,hp',hx',htie,hh]
    · exact h
    · have hh := mul_pos (sub_pos.mpr hhi) h
      nlinarith only [hq,hq',hx',htie,hh]
  have h₂ : 2*E*H=E^2+r^2-t^2 := by rw [hV] at hx'; nlinarith only [hx',htie]
  have hsquare (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
    simpa [planeDot,pow_two] using (planeDot_norm_sq z).symm
  have hnorm : dist c f = |E| := by
    have hh := normalFrame_dist hn c f
    change dist (F c) (F f)=dist c f at hh
    rw [show F c=0 from normalFrame_center c e,dist_zero_left] at hh
    have hx := hsquare (F f)
    change ‖F f‖^2=E^2+V^2 at hx
    rw [hV,zero_pow (by decide : 2 ≠ 0),add_zero] at hx
    have hab := sq_abs E
    nlinarith only [hh,hx,hab,norm_nonneg (F f),abs_nonneg E]
  have hH : 0 < H := hr.trans_le (powerSideDistance_ge_radius hr hs.le hce)
  have hE : 0 < E := by
    by_contra! h
    have habs : r+t ≤ -E := by rwa [hnorm,abs_of_nonpos h] at hcf
    nlinarith only [h₂,mul_nonpos_of_nonneg_of_nonpos hH.le h,
      pow_le_pow_left₀ (show 0 ≤ r+t by positivity) habs 2,mul_pos hr ht,sq_pos_of_pos hr]
  have hgap : dist e f = |D-E| := by
    have hh := normalFrame_dist hn e f
    change dist (F e) (F f)=dist e f at hh
    rw [show F e=point D 0 from normalFrame_other hn] at hh
    have hsq := dist_sq_coordinates (point D 0) (F f)
    change dist (point D 0) (F f)^2 = (D-E)^2+(0-V)^2 at hsq
    rw [hV] at hsq
    rw [← hh]
    nlinarith only [hsq,dist_nonneg (x := point D 0) (y := F f),abs_nonneg (D-E),sq_abs (D-E)]
  have h₁ : 2*D*H=D^2+r^2-s^2 := by
    unfold H powerSideDistance D
    field_simp
  exact distinct_bisector_on_ray hr hs ht hce
    (by simpa [hnorm,abs_of_pos hE] using hcf) (by simpa [hgap] using hef) h₁ h₂

end GlobalOptimality

end
