module

public import Ritangle2020.SpeedLength
public import Ritangle2020.Isoperimetric
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.CompMul

@[expose] public section

/-! Parametrised paths and additive line integrals. The normalisations
use a common parameter interval, with no speed hypotheses at the joins. -/
namespace Ritangle2020
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section

structure Curve where
  f : ℝ → Plane
  K : NNReal
  lip : LipschitzOnWith K f (Icc 0 1)

namespace Curve

def x (P : Curve) := fun t => P.f t 0
def y (P : Curve) := fun t => P.f t 1
def start (P : Curve) := P.f 0
def finish (P : Curve) := P.f 1
def trace (P : Curve) := P.f '' Icc 0 1
def core (P : Curve) := P.f '' Ioo 0 1
def length (P : Curve) := armLength P.y P.x
def moment (P : Curve) := armMoment P.y P.x

theorem xy (P : Curve) (t : ℝ) : Wide.point (P.x t) (P.y t) = P.f t := by
  ext i; fin_cases i <;> rfl

theorem coord_lip (P : Curve) (i : Fin 2) :
    LipschitzOnWith P.K (fun t => P.f t i) (Icc 0 1) :=
  LipschitzOnWith.of_dist_le_mul fun u hu v hv =>
    (PiLp.dist_apply_le _ _ i).trans (P.lip.dist_le_mul u hu v hv)

theorem hx (P : Curve) : AbsolutelyContinuousOnInterval P.x 0 1 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := P.K)
  rw [uIcc_of_le zero_le_one]
  exact P.coord_lip 0

theorem hy (P : Curve) : AbsolutelyContinuousOnInterval P.y 0 1 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := P.K)
  rw [uIcc_of_le zero_le_one]
  exact P.coord_lip 1

theorem length_nonneg (P : Curve) : 0 ≤ P.length :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)

theorem trace_eq (P : Curve) : P.trace = P.core ∪ {P.start,P.finish} := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h|h
    · exact Or.inr (Or.inl (congrArg P.f h.symm))
    rcases ht.2.eq_or_lt with h'|h'
    · exact Or.inr (Or.inr (congrArg P.f h'))
    exact Or.inl ⟨t,⟨h,h'⟩,rfl⟩
  · rintro (⟨t,ht,rfl⟩|rfl|rfl)
    · exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩
    · exact ⟨0,by simp,rfl⟩
    · exact ⟨1,by simp,rfl⟩

theorem length_eq (P : Curve) (hi : InjOn P.f (Icc 0 1)) : P.length = (μH[1] P.trace).toReal := by
  have h : (fun t => Wide.point (P.x t) (P.y t)) = P.f := funext P.xy
  have h₁ := hausdorff_le_armLength P.hx P.hy
  rw [h] at h₁
  have h₂ := armLength_le_hausdorff P.hx P.hy (h.symm ▸ hi)
    (h.symm ▸ h₁.trans_lt ENNReal.ofReal_lt_top)
  rw [h] at h₂
  exact le_antisymm h₂ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans
    (ENNReal.toReal_ofReal P.length_nonneg).le)

def reverse (P : Curve) : Curve where
  f := fun t => P.f (1-t)
  K := P.K
  lip := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := P.lip.dist_le_mul (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
      (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [Real.dist_eq,show 1-s-(1-t) = t-s by ring,abs_sub_comm t s,← Real.dist_eq] at h
    exact h

@[simp] theorem reverse_start (P : Curve) : P.reverse.start = P.finish := by simp [start,finish,reverse]
@[simp] theorem reverse_finish (P : Curve) : P.reverse.finish = P.start := by simp [start,finish,reverse]

theorem reverse_trace (P : Curve) : P.reverse.trace = P.trace := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by simp [reverse]⟩

theorem reverse_simple (P : Curve) (hi : InjOn P.f (Icc 0 1)) :
    InjOn P.reverse.f (Icc 0 1) := by
  intro u hu v hv h
  have e := hi (show 1-u ∈ Icc (0:ℝ) 1 from ⟨by linarith [hu.2],by linarith [hu.1]⟩)
    (show 1-v ∈ Icc (0:ℝ) 1 from ⟨by linarith [hv.2],by linarith [hv.1]⟩) h
  linarith

theorem reverse_moment (P : Curve) : P.reverse.moment = -P.moment := by
  unfold moment armMoment
  change (∫ t in (0:ℝ)..1, P.y (1-t) * deriv (fun s => P.x (1-s)) t) = _
  simp_rw [deriv_comp_const_sub,mul_neg]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left
    (fun t => P.y t * deriv P.x t) 1]
  simp

theorem reverse_length (P : Curve) : P.reverse.length = P.length := by
  unfold length armLength
  change (∫ t in (0:ℝ)..1, Real.sqrt ((deriv (fun s => P.x (1-s)) t)^2 +
      (deriv (fun s => P.y (1-s)) t)^2)) = _
  simp_rw [deriv_comp_const_sub,neg_sq]
  rw [intervalIntegral.integral_comp_sub_left
    (fun t => Real.sqrt ((deriv P.x t)^2 + (deriv P.y t)^2)) 1]
  simp

def glue (P Q : Curve) (he : P.finish = Q.start) : Curve where
  f := fun t => if t ≤ 1/2 then P.f (2*t) else Q.f (2*t-1)
  K := 2 * max P.K Q.K
  lip := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    wlog h : s ≤ t generalizing s t
    · rw [dist_comm,dist_comm s t]
      exact this t ht s hs (le_of_not_ge h)
    have hP := P.lip.weaken (le_max_left P.K Q.K)
    have hQ := Q.lip.weaken (le_max_right P.K Q.K)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    split_ifs with hs' ht' ht'
    · have hd := hP.dist_le_mul (2*s) ⟨by linarith [hs.1],by linarith⟩
        (2*t) ⟨by linarith [ht.1],by linarith⟩
      rw [Real.dist_eq,abs_of_nonpos (by linarith : 2*s-2*t ≤ 0)] at hd
      linarith
    · have hd := hP.dist_le_mul (2*s) ⟨by linarith [hs.1],by linarith⟩ 1 (by simp)
      have hd' := hQ.dist_le_mul 0 (by simp) (2*t-1) ⟨by linarith,by linarith [ht.2]⟩
      rw [Real.dist_eq,abs_of_nonpos (by linarith : 2*s-1 ≤ 0)] at hd
      rw [Real.dist_eq,abs_of_nonpos (by linarith : 0-(2*t-1) ≤ 0)] at hd'
      change P.f 1 = Q.f 0 at he
      rw [← he] at hd'
      linarith [dist_triangle (P.f (2*s)) (P.f 1) (Q.f (2*t-1))]
    · exact (hs' (h.trans ht')).elim
    · have hd := hQ.dist_le_mul (2*s-1) ⟨by linarith,by linarith [hs.2]⟩
        (2*t-1) ⟨by linarith,by linarith [ht.2]⟩
      rw [Real.dist_eq,abs_of_nonpos (by linarith : 2*s-1-(2*t-1) ≤ 0)] at hd
      linarith

variable {P Q : Curve} (he : P.finish = Q.start)

@[simp] theorem glue_start : (P.glue Q he).start = P.start := by simp [start,glue]
@[simp] theorem glue_finish : (P.glue Q he).finish = Q.finish := by norm_num [finish,glue]

theorem glue_left (t : ℝ) (ht : t ≤ 1/2) : (P.glue Q he).f t = P.f (2*t) := ite_eq_left ht
theorem glue_right (t : ℝ) (ht : 1/2 ≤ t) : (P.glue Q he).f t = Q.f (2*t-1) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,glue_left he _ le_rfl]
    norm_num
    exact he
  · exact ite_eq_right h.not_ge

theorem glue_trace : (P.glue Q he).trace = P.trace ∪ Q.trace := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases le_total t (1/2) with h|h
    · exact Or.inl ⟨2*t,⟨by linarith [ht.1],by linarith⟩,(glue_left he t h).symm⟩
    · exact Or.inr ⟨2*t-1,⟨by linarith,by linarith [ht.2]⟩,(glue_right he t h).symm⟩
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact ⟨t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,by
        rw [glue_left he _ (by linarith [ht.2]),show 2*(t/2)=t by ring]⟩
    · exact ⟨(t+1)/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,by
        rw [glue_right he _ (by linarith [ht.1]),show 2*((t+1)/2)-1=t by ring]⟩


theorem glue_simple (hp : InjOn P.f (Icc 0 1)) (hq : InjOn Q.f (Icc 0 1))
    (hd : P.trace ∩ Q.trace ⊆ {P.finish}) :
    InjOn (P.glue Q he).f (Icc 0 1) := by
  intro s hs t ht h
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs h.symm (le_of_not_ge hst)).symm
  by_cases ht' : t ≤ 1/2
  · rw [glue_left he _ (hst.trans ht'),glue_left he _ ht'] at h
    have e := hp (show 2*s ∈ Icc (0:ℝ) 1 from ⟨by linarith [hs.1],by linarith⟩)
      (show 2*t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith⟩) h
    linarith
  by_cases hs' : 1/2 ≤ s
  · rw [glue_right he _ hs',glue_right he _ (hs'.trans hst)] at h
    have e := hq (show 2*s-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith [hs.2]⟩)
      (show 2*t-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith [ht.2]⟩) h
    linarith
  rw [glue_left he _ (le_of_not_ge hs'),glue_right he _ (le_of_not_ge ht')] at h
  have hs₀ : 2*s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith⟩
  have ht₀ : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
  have e : P.f (2*s) = P.f 1 := hd ⟨⟨_,hs₀,rfl⟩,⟨_,ht₀,h.symm⟩⟩
  have a := hp hs₀ (by simp) e
  have b := hq ht₀ (by simp) (h.symm.trans (e.trans he))
  linarith

theorem glue_integral (F : Plane → Plane → ℝ)
    (hF : ∀ (z v : Plane), F z ((2:ℝ) • v) = 2 * F z v)
    (hi : IntervalIntegrable (fun t => F ((P.glue Q he).f t)
      (Wide.point (deriv (P.glue Q he).x t) (deriv (P.glue Q he).y t))) volume 0 1) :
    (∫ t in (0:ℝ)..1, F ((P.glue Q he).f t)
        (Wide.point (deriv (P.glue Q he).x t) (deriv (P.glue Q he).y t))) =
      (∫ t in (0:ℝ)..1, F (P.f t) (Wide.point (deriv P.x t) (deriv P.y t))) +
      (∫ t in (0:ℝ)..1, F (Q.f t) (Wide.point (deriv Q.x t) (deriv Q.y t))) := by
  let v := fun (R : Curve) (t : ℝ) => Wide.point (deriv R.x t) (deriv R.y t)
  let I := fun R : Curve => fun t => F (R.f t) (v R t)
  have h₁ := hi.mono_set (show uIcc (0:ℝ) (1/2) ⊆ uIcc 0 1 by
    rw [uIcc_of_le (by norm_num),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have h₂ := hi.mono_set (show uIcc (1/2:ℝ) 1 ⊆ uIcc 0 1 by
    rw [uIcc_of_le (by norm_num),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hleft : EqOn (I (P.glue Q he)) (fun t => 2 * I P (2*t)) (Ioo 0 (1/2)) := by
    intro t ht
    have hd (i : Fin 2) : deriv (fun s => (P.glue Q he).f s i) t =
        2 * deriv (fun s => P.f s i) (2*t) := by
      have h : (fun s => (P.glue Q he).f s i) =ᶠ[nhds t] (fun s => P.f (2*s) i) :=
        (gt_mem_nhds ht.2).mono fun s hs => congrArg (fun p => p i) (glue_left he s hs.le)
      rw [h.deriv_eq]
      exact deriv_comp_mul_left 2 (fun s => P.f s i) t
    have hv : v (P.glue Q he) t = (2:ℝ) • v P (2*t) := by
      apply PiLp.ext
      intro i
      rw [PiLp.smul_apply,smul_eq_mul]
      fin_cases i
      · exact hd 0
      · exact hd 1
    unfold I
    rw [glue_left he t ht.2.le,hv,hF]
  have hright : EqOn (I (P.glue Q he)) (fun t => 2 * I Q (2*t-1)) (Ioo (1/2) 1) := by
    intro t ht
    have hd (i : Fin 2) : deriv (fun s => (P.glue Q he).f s i) t =
        2 * deriv (fun s => Q.f s i) (2*t-1) := by
      have h : (fun s => (P.glue Q he).f s i) =ᶠ[nhds t] (fun s => Q.f (2*s-1) i) :=
        (lt_mem_nhds ht.1).mono fun s hs => congrArg (fun p => p i) (glue_right he s hs.le)
      rw [h.deriv_eq]
      rw [deriv_comp_mul_left 2 (fun s => Q.f (s-1) i) t,deriv_comp_sub_const (fun s => Q.f s i) 1]
      rfl
    have hv : v (P.glue Q he) t = (2:ℝ) • v Q (2*t-1) := by
      apply PiLp.ext
      intro i
      rw [PiLp.smul_apply,smul_eq_mul]
      fin_cases i
      · exact hd 0
      · exact hd 1
    unfold I
    rw [glue_right he t ht.1.le,hv,hF]
  change (∫ t in (0:ℝ)..1/2, I (P.glue Q he) t) + (∫ t in (1/2:ℝ)..1, I (P.glue Q he) t) =
    (∫ t in (0:ℝ)..1, I P t) + (∫ t in (0:ℝ)..1, I Q t)
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hleft,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hright,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_sub _ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  ring

theorem glue_moment : (P.glue Q he).moment = P.moment + Q.moment :=
  glue_integral he (fun z v => z 1 * v 0) (by intro z v; simp; ring)
    ((P.glue Q he).hx.intervalIntegrable_deriv.continuousOn_mul (P.glue Q he).hy.continuousOn)

theorem glue_length : (P.glue Q he).length = P.length + Q.length :=
  glue_integral he (fun _ v => Real.sqrt ((v 0)^2+(v 1)^2)) (by
    intro z v
    simp only [PiLp.smul_apply,smul_eq_mul, mul_pow,← mul_add,
      Real.sqrt_mul (sq_nonneg (2:ℝ)),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)])
    (arm_speed_integrable (P.glue Q he).hy (P.glue Q he).hx)

theorem closed_iso (P : Curve) (h : P.start = P.finish) :
    4 * Real.pi * |P.moment| ≤ P.length^2 := by
  have hx' : P.x 0 = P.x 1 := congrArg (fun z => z 0) h
  have hy' : P.y 0 = P.y 1 := congrArg (fun z => z 1) h
  have he' := isoperimetric_ac P.hy P.hx hy' hx'
  unfold length armLength
  simp_rw [add_comm (deriv P.x _ ^ 2)]
  exact he'

end Curve
end
end Ritangle2020

