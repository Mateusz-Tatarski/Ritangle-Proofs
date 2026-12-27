module

public import GlobalOptimality.TripleExclusion
public import GlobalOptimality.ArrangementRows

@[expose] public section

namespace GlobalOptimality

noncomputable def curvatureSum (a b c : ℝ) : ℝ :=
  a⁻¹+b⁻¹+c⁻¹+2*Real.sqrt (a⁻¹*b⁻¹+b⁻¹*c⁻¹+c⁻¹*a⁻¹)

theorem curvatureSum_antitone {a b c A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) :
    curvatureSum A B C ≤ curvatureSum a b c := by
  have h₁ := inv_anti₀ ha hA
  have h₂ := inv_anti₀ hb hB
  have h₃ := inv_anti₀ hc hC
  have hA' := inv_nonneg.mpr (ha.le.trans hA)
  have hB' := inv_nonneg.mpr (hb.le.trans hB)
  have hC' := inv_nonneg.mpr (hc.le.trans hC)
  have hAB := mul_le_mul h₁ h₂ hB' (inv_nonneg.mpr ha.le)
  have hBC := mul_le_mul h₂ h₃ hC' (inv_nonneg.mpr hb.le)
  have hCA := mul_le_mul h₃ h₁ hA' (inv_nonneg.mpr hc.le)
  have hs := Real.sqrt_le_sqrt (add_le_add (add_le_add hAB hBC) hCA)
  unfold curvatureSum
  linarith

/-- Exact rational test used to forbid a common point of three enlarged
discs. The positive slack is checked before squaring. -/
def forbiddenTriple (h a b c : ℚ) : Bool :=
  let u := a⁻¹
  let v := b⁻¹
  let w := c⁻¹
  let gap := h⁻¹-u-v-w
  decide (0 < h ∧ h < a ∧ h < b ∧ h < c ∧ 0 < gap ∧ 4*(u*v+v*w+w*u) < gap^2)

theorem forbiddenTriple_sound {h a b c : ℚ} (hcheck : forbiddenTriple h a b c = true) :
    (0:ℝ) < h ∧ (h:ℝ) < a ∧ (h:ℝ) < b ∧ (h:ℝ) < c ∧
      curvatureSum a b c < (h:ℝ)⁻¹ := by
  unfold forbiddenTriple at hcheck
  obtain ⟨hh,ha,hb,hc,hgap,hsq⟩ := of_decide_eq_true hcheck
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have ha' : (h:ℝ) < a := by exact_mod_cast ha
  have hb' : (h:ℝ) < b := by exact_mod_cast hb
  have hc' : (h:ℝ) < c := by exact_mod_cast hc
  refine ⟨hh',ha',hb',hc',?_⟩
  let u := (a:ℝ)⁻¹
  let v := (b:ℝ)⁻¹
  let w := (c:ℝ)⁻¹
  have hu : 0 ≤ u := inv_nonneg.mpr (hh'.le.trans ha'.le)
  have hv : 0 ≤ v := inv_nonneg.mpr (hh'.le.trans hb'.le)
  have hw : 0 ≤ w := inv_nonneg.mpr (hh'.le.trans hc'.le)
  have hg : 0 < (h:ℝ)⁻¹-u-v-w := by dsimp [u,v,w]; exact_mod_cast hgap
  have hs : 4*(u*v+v*w+w*u) < ((h:ℝ)⁻¹-u-v-w)^2 := by
    dsimp [u,v,w]
    exact_mod_cast hsq
  have hsq' := Real.sq_sqrt (show 0 ≤ u*v+v*w+w*u by positivity)
  have hroot : 2*Real.sqrt (u*v+v*w+w*u) < (h:ℝ)⁻¹-u-v-w := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hg.le hn 2
    nlinarith
  change u+v+w+2*Real.sqrt (u*v+v*w+w*u) < _
  linarith

theorem Arrangement.no_triple_of_forbidden (A : Arrangement) {d e f : DiscAddress A}
    (hde : d ≠ e) (hef : e ≠ f) (hfd : f ≠ d)
    {a b c h : ℚ} (htest : forbiddenTriple h a b c = true)
    (ha : (a:ℝ) ≤ d.size) (hb : (b:ℝ) ≤ e.size) (hc : (c:ℝ) ≤ f.size) :
    ¬ ∃ z : ℂ, dist d.position z ≤ d.size+(h:ℝ) ∧
      dist e.position z ≤ e.size+(h:ℝ) ∧ dist f.position z ≤ f.size+(h:ℝ) := by
  obtain ⟨hh,ha',hb',hc',hforbidden⟩ := forbiddenTriple_sound htest
  rintro ⟨z,hd,he,hf⟩
  have hnecessary := triple_clearance_necessary hh (ha'.trans_le ha)
    (hb'.trans_le hb) (hc'.trans_le hc)
    (x := d.position-z) (y := e.position-z) (z := f.position-z)
    (by simpa only [← dist_eq_norm] using hd)
    (by simpa only [← dist_eq_norm] using he)
    (by simpa only [← dist_eq_norm] using hf)
    (by simpa only [dist_sub_right] using DiscAddress.separation hde)
    (by simpa only [dist_sub_right] using DiscAddress.separation hef)
    (by simpa only [dist_sub_right] using DiscAddress.separation hfd)
  change (h:ℝ)⁻¹ ≤ curvatureSum d.size e.size f.size at hnecessary
  have hmono := curvatureSum_antitone (hh.trans ha') (hh.trans hb') (hh.trans hc') ha hb hc
  exact (not_lt_of_ge (hnecessary.trans hmono)) hforbidden

end GlobalOptimality

end
