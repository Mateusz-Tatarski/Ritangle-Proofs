module

public import GlobalOptimality.InterfaceTransfer

@[expose] public section

open Set

open Achievability

namespace GlobalOptimality

private theorem differentiable_monotone {f f' : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hd : ∀ x ∈ S, HasDerivAt f (f' x) x) (hn : ∀ x ∈ S, 0 ≤ f' x) :
    MonotoneOn f S := by
  apply monotoneOn_of_deriv_nonneg hS
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact hn x hx'

private theorem arctan_secant {k x y : ℝ} (hk : 0 ≤ k) (hx : k ≤ x) (hxy : x ≤ y) :
    Real.arctan y-Real.arctan x ≤ (y-x)/(1+k^2) := by
  let f := fun t : ℝ => t/(1+k^2)-Real.arctan t
  have hd (t : ℝ) : HasDerivAt f (1/(1+k^2)-1/(1+t^2)) t :=
    ((hasDerivAt_id t).div_const _).sub (Real.hasDerivAt_arctan t)
  have hm := differentiable_monotone (convex_Ici k) (fun t _ => hd t) (by
    intro t ht
    have hkt : k ≤ t := ht
    have hs := pow_le_pow_left₀ hk hkt 2
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)))
  have h := hm hx (hx.trans hxy) hxy
  dsimp [f] at h
  rw [sub_div]
  linarith

private theorem arctan_global_secant {x y : ℝ} (hxy : x ≤ y) :
    Real.arctan y-Real.arctan x ≤ y-x := by
  let f := fun t : ℝ => t-Real.arctan t
  have hm := differentiable_monotone (convex_univ : Convex ℝ (univ : Set ℝ))
    (fun t _ => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)) (by
      intro t _
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < 1+t^2)).2 (by linarith [sq_nonneg t])))
  have h := hm (mem_univ x) (mem_univ y) hxy
  change x-Real.arctan x ≤ y-Real.arctan y at h
  linarith

private theorem arctan_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  simpa using arctan_global_secant hx

private theorem arctan_div_lower {x : ℝ} (hx : 0 ≤ x) : x/(1+x^2) ≤ Real.arctan x := by
  let f := fun t : ℝ => Real.arctan t-t/(1+x^2)
  have hm := differentiable_monotone (convex_Icc (0:ℝ) x)
    (fun t _ => (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).div_const (1+x^2))) (by
      intro t ht
      have hs := pow_le_pow_left₀ ht.1 ht.2 2
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)))
  have h := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simpa [f,sub_nonneg] using h

private theorem arctan_average_antitone :
    AntitoneOn (fun x : ℝ => Real.arctan x/x) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · intro x hx
    exact (Real.continuous_arctan.continuousAt.div continuous_id.continuousAt
      (ne_of_gt hx)).continuousWithinAt
  · intro x hx
    exact ((Real.hasDerivAt_arctan x).div (hasDerivAt_id x)
      (ne_of_gt (show 0 < x from interior_subset hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    have hd : HasDerivAt (fun y : ℝ => Real.arctan y/y)
        ((1/(1+x^2)*x-Real.arctan x*1)/x^2) x :=
      (Real.hasDerivAt_arctan x).div (hasDerivAt_id x) hx'.ne'
    rw [hd.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h := arctan_div_lower hx'.le
    change 1/(1+x^2)*x-Real.arctan x*1 ≤ 0
    linarith only [h,show 1/(1+x^2)*x=x/(1+x^2) by ring]

private theorem arctan_weighted_average_monotone :
    MonotoneOn (fun x : ℝ => (x+x⁻¹)*Real.arctan x) (Ioi 0) := by
  apply differentiable_monotone (convex_Ioi _)
    (f' := fun x => (1-x⁻¹^2)*Real.arctan x+(x+x⁻¹)/(1+x^2))
  · intro x hx
    have hx' : 0 < x := hx
    have hi := (hasDerivAt_inv hx'.ne')
    convert ((hasDerivAt_id x).add hi).mul (Real.hasDerivAt_arctan x) using 1
    · rfl
    simp only [Pi.add_apply,id_eq]
    field_simp [hx'.ne']
    ring
  · intro x hx
    have hx' : 0 < x := hx
    have he : (x+x⁻¹)/(1+x^2)=x⁻¹ := by
      field_simp [hx'.ne']
      ring
    rw [he]
    have hmul : x^2*((1-x⁻¹^2)*Real.arctan x+x⁻¹) =
        (x^2-1)*Real.arctan x+x := by
      field_simp [hx'.ne']
    apply nonneg_of_mul_nonneg_right (a := x^2) _ (sq_pos_of_pos hx')
    rw [hmul]
    by_cases hs : 1 ≤ x^2
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs) (Real.arctan_nonneg.mpr hx'.le)) hx'.le
    · have h := mul_le_mul_of_nonpos_left (arctan_le_self_nonneg hx'.le)
        (sub_nonpos.mpr (le_of_not_ge hs))
      nlinarith only [h, mul_nonneg (sq_nonneg x) hx'.le]

/-- The supporting-line estimate in unit-radius coordinates. The line
has normal coordinate d; x and y are the endpoint tangential coordinates
divided by d. The vertex lower bound is 1+a² on both endpoints. -/
theorem sector_supporting_line {a d x y : ℝ}
    (ha : 0 < a) (hd : 1 ≤ d) (hxy : x ≤ y)
    (hx : 1+a^2 ≤ d^2*(1+x^2)) (hy : 1+a^2 ≤ d^2*(1+y^2)) :
    sectorRatio a * (Real.arctan y-Real.arctan x) ≤ d^2*(y-x) := by
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have ha₀ : 0 < Real.arctan a := Real.arctan_pos.mpr ha
  have hfloor : sectorRatio a ≤ 1+a^2 := by
    unfold sectorRatio
    apply (div_le_iff₀ ha₀).2
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).1 (arctan_div_lower ha.le)
  have hratio : 0 ≤ sectorRatio a := div_nonneg ha.le ha₀.le
  by_cases hlarge : 1+a^2 ≤ d^2
  · calc
      _ ≤ sectorRatio a*(y-x) :=
        mul_le_mul_of_nonneg_left (arctan_global_secant hxy) hratio
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfloor.trans hlarge) (sub_nonneg.mpr hxy)
  · let k := Real.sqrt ((1+a^2)/d^2-1)
    have hd₂ : 0 < d^2 := sq_pos_of_pos hd₀
    have hkarg : 0 < (1+a^2)/d^2-1 :=
      sub_pos.mpr ((lt_div_iff₀ hd₂).2 (by linarith))
    have hk : 0 < k := Real.sqrt_pos.mpr hkarg
    have hk2 : k^2 = (1+a^2)/d^2-1 := Real.sq_sqrt hkarg.le
    have hid : d^2*(1+k^2)=1+a^2 := by
      rw [hk2]
      field_simp
      ring
    have hds : 1 ≤ d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d+1 by positivity)]
    have hka : k ≤ a := by
      by_contra! h
      have hklt := pow_lt_pow_left₀ h ha.le (by decide : 2 ≠ 0)
      have h₁ := mul_lt_mul_of_pos_left (show 1+a^2 < 1+k^2 by linarith) hd₂
      have h₂ := mul_le_mul_of_nonneg_right hds (show 0 ≤ 1+a^2 by positivity)
      nlinarith only [h₁,h₂,hid]
    have habs (u : ℝ) (hu : 1+a^2 ≤ d^2*(1+u^2)) : k ≤ |u| := by
      by_contra! hn
      have hh := pow_lt_pow_left₀ hn (abs_nonneg u) (by decide : 2 ≠ 0)
      rw [sq_abs] at hh
      have hh' := mul_lt_mul_of_pos_left (show 1+u^2 < 1+k^2 by linarith) hd₂
      linarith only [hu,hh',hid]
    have hax := habs x hx
    have hay := habs y hy
    have hsame (h : Real.arctan y-Real.arctan x ≤ (y-x)/(1+k^2)) :
        sectorRatio a*(Real.arctan y-Real.arctan x) ≤ d^2*(y-x) := by
      have hcoeff : sectorRatio a ≤ d^2*(1+k^2) := hfloor.trans_eq hid.symm
      have hmul := mul_le_mul_of_nonneg_left h hratio
      have hdif : 0 ≤ (y-x)/(1+k^2) := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
      apply hmul.trans ((mul_le_mul_of_nonneg_right hcoeff hdif).trans_eq ?_)
      have hh : (1+k^2) ≠ 0 := by positivity
      field_simp [hh]
    by_cases hx₀ : 0 ≤ x
    · rw [abs_of_nonneg hx₀] at hax
      exact hsame (arctan_secant hk.le hax hxy)
    · by_cases hy₀ : y ≤ 0
      · rw [abs_of_nonpos hy₀] at hay
        apply hsame
        have h := arctan_secant hk.le hay (show -y ≤ -x by linarith)
        rw [Real.arctan_neg,Real.arctan_neg] at h
        convert h using 1 <;> ring
      · have hx' : 0 < -x := by linarith
        have hy' : 0 < y := lt_of_not_ge hy₀
        rw [abs_of_nonpos (by linarith : x ≤ 0)] at hax
        rw [abs_of_pos hy'] at hay
        have h₁ := arctan_average_antitone hk hx' hax
        have h₂ := arctan_average_antitone hk hy' hay
        have h₁' := (div_le_iff₀ hx').1 h₁
        have h₂' := (div_le_iff₀ hy').1 h₂
        change Real.arctan (-x) ≤ _ at h₁'
        rw [Real.arctan_neg] at h₁'
        have hsum : Real.arctan y-Real.arctan x ≤ (Real.arctan k/k)*(y-x) := by
          linarith only [h₁',h₂',show (Real.arctan k/k)*(y-x)=
            (Real.arctan k/k)*y+(Real.arctan k/k)*(-x) by ring]
        have hmon := arctan_weighted_average_monotone hk ha hka
        have hinv (u : ℝ) (hu : 0 < u) : u+u⁻¹=(1+u^2)/u := by
          field_simp [hu.ne']
          ring
        change (k+k⁻¹)*Real.arctan k ≤ (a+a⁻¹)*Real.arctan a at hmon
        rw [hinv k hk,hinv a ha] at hmon
        have he₁ : (1+k^2)/k*Real.arctan k = (1+k^2)*(Real.arctan k/k) := by ring
        have he₂ : (1+a^2)/a*Real.arctan a = (1+a^2)*(Real.arctan a/a) := by ring
        rw [he₁,he₂,← hid] at hmon
        have hmon' := (mul_le_mul_iff_right₀ (show 0 < 1+k^2 by positivity)).1
          (show (1+k^2)*(Real.arctan k/k) ≤ (1+k^2)*(d^2*(Real.arctan a/a)) by
            linarith only [hmon,
              show (1+k^2)*(d^2*(Real.arctan a/a))=d^2*(1+k^2)*(Real.arctan a/a) by ring])
        have hcoef : sectorRatio a*(Real.arctan k/k) ≤ d^2 := by
          have h := mul_le_mul_of_nonneg_left hmon' hratio
          have he : sectorRatio a*(d^2*(Real.arctan a/a))=d^2 := by
            unfold sectorRatio
            field_simp [ha.ne',ha₀.ne']
          exact h.trans_eq he
        calc
          _ ≤ sectorRatio a*((Real.arctan k/k)*(y-x)) := mul_le_mul_of_nonneg_left hsum hratio
          _ = (sectorRatio a*(Real.arctan k/k))*(y-x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hxy)

/-- Rescale the supporting-line estimate to a physical radius r.
The side triangle has area d²(y-x)/2 in these coordinates. -/
theorem sector_triangle_area {r a d x y : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hd : r ≤ d) (hxy : x ≤ y)
    (hx : r^2*(1+a^2) ≤ d^2*(1+x^2)) (hy : r^2*(1+a^2) ≤ d^2*(1+y^2)) :
    sectorRatio a*(r^2*(Real.arctan y-Real.arctan x)/2) ≤ d^2*(y-x)/2 := by
  have h₁ : 1 ≤ d/r := (le_div_iff₀ hr).2 (by simpa using hd)
  have hnorm : (d/r)^2*r^2=d^2 := by field_simp
  have h₂ (u : ℝ) (hu : r^2*(1+a^2) ≤ d^2*(1+u^2)) :
      1+a^2 ≤ (d/r)^2*(1+u^2) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).1
    calc
      r^2*(1+a^2) ≤ d^2*(1+u^2) := hu
      _ = r^2*((d/r)^2*(1+u^2)) := by
        calc
          _ = ((d/r)^2*r^2)*(1+u^2) := by rw [hnorm]
          _ = _ := by ring
  have h := mul_le_mul_of_nonneg_right (sector_supporting_line ha h₁ hxy (h₂ x hx) (h₂ y hy))
    (show 0 ≤ r^2/2 by positivity)
  nlinarith only [h,show (d/r)^2*(y-x)*(r^2/2)=d^2*(y-x)/2 by rw [← hnorm]; ring]

/-- The angular width of a side is at most its length divided by its
normal distance. This supplies the length input of the interface transfer. -/
theorem sector_side_length {r d x y : ℝ} (hr : 0 ≤ r) (hd : r ≤ d) (hxy : x ≤ y) :
    r*(Real.arctan y-Real.arctan x) ≤ d*(y-x) :=
  (mul_le_mul_of_nonneg_left (arctan_global_secant hxy) hr).trans
    (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hxy))

end GlobalOptimality

end
