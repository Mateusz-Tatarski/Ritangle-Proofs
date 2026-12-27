module

public import Ritangle2020.Index

@[expose] public section

/-! A single transverse intersection with the segment between two marks
forces a nonzero difference of winding numbers. -/
namespace Ritangle2020.Winding
open unitInterval Set Filter
open scoped Topology
noncomputable section

private theorem phase_coordinates {p q x : Plane} (hp : x ≠ p) (hq : x ≠ q)
    (i j : Fin 2) (hij : i ≠ j) (hy : p j = q j) :
    ∃ d : ℝ, 0 < d ∧
      (phase p q x : ℂ).re = ((x i - p i) * (x i - q i) + (x j - p j)^2) / d ∧
      (phase p q x : ℂ).im = (x j - p j) * (if i = 0 then p i - q i else q i - p i) / d := by
  let r := ‖asComplex x - asComplex p‖
  let s := ‖asComplex x - asComplex q‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (asComplex_injective.ne hp))
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr (asComplex_injective.ne hq))
  let u := (direction p x : ℂ)
  let v := (direction q x : ℂ)
  have hu : u = (asComplex x - asComplex p) / (r : ℂ) := by simp [u,direction,hp,r]
  have hv : v = (asComplex x - asComplex q) / (s : ℂ) := by simp [v,direction,hq,s]
  have hn : 0 < Complex.normSq v := Complex.normSq_pos.mpr (direction q x).coe_ne_zero
  refine ⟨r*s*Complex.normSq v, mul_pos (mul_pos hr hs) hn, ?_⟩
  rw [phase, Circle.coe_div, Complex.div_re, Complex.div_im]
  change u.re * v.re / Complex.normSq v + u.im * v.im / Complex.normSq v = _ ∧
    u.im * v.re / Complex.normSq v - u.re * v.im / Complex.normSq v = _
  rw [congrArg Complex.re hu, congrArg Complex.re hv, congrArg Complex.im hu, congrArg Complex.im hv]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
    asComplex]
  all_goals norm_num at hy ⊢
  all_goals first | rw [← show p 1 = q 1 from hy] | rw [← show p 0 = q 0 from hy]
  all_goals constructor <;> field_simp <;> ring

/-- A continuous angle and the principal argument can differ only by a
constant multiple of a complete turn on a connected part of the slit plane. -/
private theorem const_difference {f : I → Circle} {g : I → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hexp : ∀ t, Circle.exp (g t) = f t)
    {S : Set I} (hs : IsPreconnected S) (hslit : ∀ t ∈ S, (f t : ℂ) ∈ Complex.slitPlane)
    {a b : I} (ha : a ∈ S) (hb : b ∈ S) :
    g a - (f a : ℂ).arg = g b - (f b : ℂ).arg := by
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs
  let d := fun t : S => g t - (f t : ℂ).arg
  have hd : Continuous d := by
    refine (hg.comp continuous_subtypeVal).sub (continuous_iff_continuousAt.mpr fun t => ?_)
    exact (Complex.continuousAt_arg (hslit t t.property)).comp (f := fun x : S => (f x : ℂ))
      ((continuous_subtypeVal.comp hf).comp continuous_subtypeVal).continuousAt
  have hzero : ∀ t : S, Circle.exp (d t) = 1 := by
    intro t
    simp [d, Circle.exp_sub, hexp]
  exact Circle.isCoveringMap_exp.const_of_comp hd
    (fun s t => (hzero s).trans (hzero t).symm) ⟨a,ha⟩ ⟨b,hb⟩


private theorem avoids_of_crossing {p q : Plane} {γ : I → Plane} (i j : Fin 2)
    (hpq : p i < q i) (hy : p j = q j) {c : I}
    (hcross : p i < γ c i ∧ γ c i < q i ∧ γ c j = p j)
    (hunique : ∀ t, γ t j = p j → p i ≤ γ t i → γ t i ≤ q i → t = c) :
    (∀ t, γ t ≠ p) ∧ (∀ t, γ t ≠ q) := by
  have hp : ∀ t, γ t ≠ p := by
    intro t ht
    have h := hunique t (by rw [ht]) (by rw [ht]) (by rw [ht]; exact hpq.le)
    rw [h] at ht
    exact hcross.1.ne (congrArg (fun x => x i) ht.symm)
  have hq : ∀ t, γ t ≠ q := by
    intro t ht
    have h := hunique t (by rw [ht,hy]) (by rw [ht]; exact hpq.le) (by rw [ht])
    rw [h] at ht
    exact hcross.2.1.ne (congrArg (fun x => x i) ht)
  exact ⟨hp,hq⟩

/-- A single crossing of an axis-parallel segment gives a nonzero index,
independently of the orientation of the segment or the crossing. -/
theorem index_ne_zero_of_crossing_any {p q : Plane} {γ : I → Plane}
    (hγ : Continuous γ) (he : γ 0 = γ 1) (i j : Fin 2) (hij : i ≠ j)
    (hpq : p i < q i) (hy : p j = q j)
    {c : I} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcross : p i < γ c i ∧ γ c i < q i ∧ γ c j = p j)
    (hunique : ∀ t, γ t j = p j → p i ≤ γ t i → γ t i ≤ q i → t = c)
    (hside : ((∀ᶠ t in 𝓝[<] c, γ t j < p j) ∧ (∀ᶠ t in 𝓝[>] c, p j < γ t j)) ∨
      ((∀ᶠ t in 𝓝[<] c, p j < γ t j) ∧ (∀ᶠ t in 𝓝[>] c, γ t j < p j))) : index p q γ ≠ 0 := by
  obtain ⟨hp,hq⟩ := avoids_of_crossing i j hpq hy hcross hunique
  have hp' : p ∉ range γ := by rintro ⟨t,ht⟩; exact hp t ht
  have hq' : q ∉ range γ := by rintro ⟨t,ht⟩; exact hq t ht
  rw [index_ne_zero_iff hγ he hp' hq']
  rintro ⟨g,hg,hge,hexp⟩
  let f := fun t => phase p q (γ t)
  have hf : Continuous f := phase_along hγ hp' hq'
  have him (t : I) : ∃ d : ℝ, 0 < d ∧
      (f t : ℂ).im = (γ t j - p j) * (if i = 0 then p i - q i else q i - p i) / d := by
    obtain ⟨d,hd,_,hi⟩ := phase_coordinates (hp t) (hq t) i j hij hy
    exact ⟨d,hd,hi⟩
  have hslit (t : I) (ht : t ≠ c) : (f t : ℂ) ∈ Complex.slitPlane := by
    obtain ⟨d,hd,hr,hi⟩ := phase_coordinates (hp t) (hq t) i j hij hy
    apply Complex.mem_slitPlane_iff.mpr
    change 0 < (phase p q (γ t) : ℂ).re ∨ (phase p q (γ t) : ℂ).im ≠ 0
    rw [hr,hi]
    by_cases h : γ t j = p j
    · left
      rw [h, sub_self, zero_pow (by norm_num), add_zero]
      apply div_pos _ hd
      rcases lt_or_ge (γ t i) (p i) with hl|hl
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (hl.trans hpq))
      · have hr' : q i < γ t i := lt_of_not_ge (fun h' => ht (hunique t h hl h'))
        exact mul_pos (sub_pos.mpr (hpq.trans hr')) (sub_pos.mpr hr')
    · right
      apply div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) _) hd.ne'
      split
      · exact sub_ne_zero.mpr hpq.ne
      · exact sub_ne_zero.mpr hpq.ne'
  let b := g 0 - (f 0 : ℂ).arg
  have ha (t : I) (ht : t ≠ c) : g t - (f t : ℂ).arg = b := by
    rcases lt_or_gt_of_ne ht with hl|hr
    · exact const_difference hf hg hexp isPreconnected_Iio
        (fun s hs => hslit s (ne_of_lt hs)) hl hc₀
    · have h := const_difference hf hg hexp isPreconnected_Ioi
        (fun s hs => hslit s (ne_of_gt hs)) hr hc₁
      rw [h,← hge,show f 1 = f 0 from congrArg (phase p q) he.symm]
  have hlim : Tendsto (fun t => g t - b) (𝓝 c) (𝓝 (g c - b)) :=
    (hg.sub continuous_const).tendsto c
  have hsign (t : I) : (0 < (f t : ℂ).im ↔
      (i = 0 ∧ γ t j < p j) ∨ (i ≠ 0 ∧ p j < γ t j)) ∧
      ((f t : ℂ).im < 0 ↔ (i = 0 ∧ p j < γ t j) ∨ (i ≠ 0 ∧ γ t j < p j)) := by
    obtain ⟨d,hd,hi⟩ := him t
    rw [hi, lt_div_iff₀ hd, div_lt_iff₀ hd, zero_mul]
    by_cases h : i = 0
    · rw [h] at hpq
      simp only [h, ite_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor <;> constructor <;> intro ht <;> nlinarith
    · simp only [h, ite_false, false_and, ne_eq, not_false_eq_true, true_and, false_or]
      constructor <;> constructor <;> intro ht <;> nlinarith
  have hzero : g c - b = 0 := by
    have hbound (F : Filter I) [F.NeBot] (hF : F ≤ 𝓝 c) (hneq : ∀ᶠ t in F, t ≠ c) :
        ((∀ᶠ t in F, 0 < (f t : ℂ).im) → 0 ≤ g c - b) ∧
        ((∀ᶠ t in F, (f t : ℂ).im < 0) → g c - b ≤ 0) := by
      constructor
      · intro h
        apply ge_of_tendsto (hlim.mono_left hF)
        filter_upwards [h, hneq] with t ht htc
        rw [← ha t htc, sub_sub_cancel]
        exact Complex.arg_nonneg_iff.mpr ht.le
      · intro h
        apply le_of_tendsto (hlim.mono_left hF)
        filter_upwards [h, hneq] with t ht htc
        rw [← ha t htc, sub_sub_cancel]
        exact (Complex.arg_neg_iff.mpr ht).le
    have _ := nhdsWithin_Iio_neBot' (a := c) ⟨0,hc₀⟩ le_rfl
    have _ := nhdsWithin_Ioi_neBot' (a := c) ⟨1,hc₁⟩ le_rfl
    have hl := hbound (𝓝[<] c) nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun _ h => ne_of_lt h)
    have hr := hbound (𝓝[>] c) nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun _ h => ne_of_gt h)
    rcases hside with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> by_cases h : i = 0
    · exact le_antisymm (hr.2 (h₂.mono fun t ht => (hsign t).2.mpr (Or.inl ⟨h,ht⟩)))
        (hl.1 (h₁.mono fun t ht => (hsign t).1.mpr (Or.inl ⟨h,ht⟩)))
    · exact le_antisymm (hl.2 (h₁.mono fun t ht => (hsign t).2.mpr (Or.inr ⟨h,ht⟩)))
        (hr.1 (h₂.mono fun t ht => (hsign t).1.mpr (Or.inr ⟨h,ht⟩)))
    · exact le_antisymm (hl.2 (h₁.mono fun t ht => (hsign t).2.mpr (Or.inl ⟨h,ht⟩)))
        (hr.1 (h₂.mono fun t ht => (hsign t).1.mpr (Or.inl ⟨h,ht⟩)))
    · exact le_antisymm (hr.2 (h₂.mono fun t ht => (hsign t).2.mpr (Or.inr ⟨h,ht⟩)))
        (hl.1 (h₁.mono fun t ht => (hsign t).1.mpr (Or.inr ⟨h,ht⟩)))
  have hb : Circle.exp b = 1 := by
    simp [b, f, Circle.exp_sub, hexp]
  have hfc : phase p q (γ c) = 1 := by rw [← hexp,sub_eq_zero.mp hzero,hb]
  obtain ⟨d,hd,hr,_⟩ := phase_coordinates (hp c) (hq c) i j hij hy
  rw [hfc, Circle.coe_one, Complex.one_re,hcross.2.2,sub_self,zero_pow (by norm_num),add_zero] at hr
  exact (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hcross.1) (sub_neg.mpr hcross.2.1)) hd).not_ge (hr ▸ zero_le_one)

/-- A closed loop with a single upward crossing of the horizontal segment
between two marks has nonzero winding difference. -/
theorem index_ne_zero_of_crossing {p q : Plane} {γ : I → Plane}
    (hγ : Continuous γ) (he : γ 0 = γ 1) (hpq : p 0 < q 0) (hy : p 1 = q 1)
    {c : I} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcross : p 0 < γ c 0 ∧ γ c 0 < q 0 ∧ γ c 1 = p 1)
    (hunique : ∀ t, γ t 1 = p 1 → p 0 ≤ γ t 0 → γ t 0 ≤ q 0 → t = c)
    (hbefore : ∀ᶠ t in 𝓝[<] c, γ t 1 < p 1)
    (hafter : ∀ᶠ t in 𝓝[>] c, p 1 < γ t 1) : index p q γ ≠ 0 := by
  exact index_ne_zero_of_crossing_any hγ he 0 1 (by decide) hpq hy hc₀ hc₁ hcross hunique
    (Or.inl ⟨hbefore,hafter⟩)

theorem separates_of_crossing {p q : Plane} {γ : I → Plane}
    (hγ : Continuous γ) (he : γ 0 = γ 1) (i j : Fin 2) (hij : i ≠ j)
    (hpq : p i < q i) (hy : p j = q j)
    {c : I} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcross : p i < γ c i ∧ γ c i < q i ∧ γ c j = p j)
    (hunique : ∀ t, γ t j = p j → p i ≤ γ t i → γ t i ≤ q i → t = c)
    (hside : ((∀ᶠ t in 𝓝[<] c, γ t j < p j) ∧ (∀ᶠ t in 𝓝[>] c, p j < γ t j)) ∨
      ((∀ᶠ t in 𝓝[<] c, p j < γ t j) ∧ (∀ᶠ t in 𝓝[>] c, γ t j < p j))) : q ∉ connectedComponentIn (range γ)ᶜ p := by
  obtain ⟨hp,hq⟩ := avoids_of_crossing i j hpq hy hcross hunique
  refine index_separates hγ he ?_ ?_
    (index_ne_zero_of_crossing_any hγ he i j hij hpq hy hc₀ hc₁ hcross hunique hside)
  · rintro ⟨t,ht⟩
    exact hp t ht
  · rintro ⟨t,ht⟩
    exact hq t ht

end
end Ritangle2020.Winding
