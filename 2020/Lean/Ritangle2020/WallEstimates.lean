module

public import Ritangle2020.RouteAreas
public import Ritangle2020.EndPaths
public import Ritangle2020.CornerWulff

@[expose] public section

/-! Coordinate changes for the estimates on a path between two walls. -/
namespace Ritangle2020
open Set MeasureTheory Real
noncomputable section

namespace MixedPath
variable (p : MixedPath) (b : ℝ)

def flipS : MixedPath := ⟨fun t => b - p.s t,p.z,(LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval.sub p.hs,p.hz⟩
def flipZ : MixedPath := ⟨p.s,fun t => b - p.z t,p.hs,(LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval.sub p.hz⟩
def swap : MixedPath := ⟨p.z,p.s,p.hz,p.hs⟩

@[simp] theorem flipS_length : (p.flipS b).length = p.length := by
  simp [length,flipS,armLength,deriv_const_sub]

@[simp] theorem flipZ_length : (p.flipZ b).length = p.length := by
  simp [length,flipZ,armLength,deriv_const_sub]

@[simp] theorem swap_length : p.swap.length = p.length := by
  simp [length,swap,armLength,add_comm]

@[simp] theorem flipZ_moment : (p.flipZ b).moment = -p.moment := by
  simp [moment,flipZ,armMoment,deriv_const_sub,intervalIntegral.integral_neg]

theorem flipS_moment : (p.flipS b).moment = b*(p.z 1-p.z 0)-p.moment := by
  unfold flipS moment armMoment
  dsimp
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (p.hz.intervalIntegrable_deriv.const_mul b)
    (p.hz.intervalIntegrable_deriv.continuousOn_mul p.hs.continuousOn),
    intervalIntegral.integral_const_mul,p.hz.integral_deriv_eq_sub]

theorem swap_moment : p.swap.moment = p.s 1*p.z 1 - p.s 0*p.z 0 - p.moment := by
  have h := ac_parts p.hz p.hs
  simp_rw [mul_comm (deriv p.z _)] at h
  change armMoment p.s p.z + armMoment p.z p.s = _ at h
  change armMoment p.z p.s = _ - _ - armMoment p.s p.z
  linarith

theorem height_abs : |p.s 1 - p.s 0| ≤ p.length := by
  apply abs_le.mpr
  have h := (p.flipS 0).height
  rw [flipS_length] at h
  simp [flipS] at h
  exact ⟨by linarith,p.height⟩

theorem projection_abs : |p.z 1 - p.z 0| ≤ p.length := by
  rw [← p.swap_length]
  exact p.swap.height_abs

theorem max_height (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ p.s t) (hm : 0 < |p.moment|) :
    ∃ H : ℝ, 0 < H ∧ (∀ t ∈ Icc (0:ℝ) 1, |p.s t| ≤ H) ∧
      ∃ t ∈ Icc (0:ℝ) 1, p.s t = H := by
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (show ContinuousOn p.s (Icc 0 1) by simpa [uIcc_of_le zero_le_one] using p.hs.continuousOn)
  refine ⟨p.s t,?_,fun u hu => (abs_of_nonneg (hn u hu)).le.trans (ht' hu),t,ht,rfl⟩
  by_contra! h
  have h₀ : p.moment = 0 := by
    unfold moment armMoment
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      dsimp
      rw [le_antisymm ((ht' hs).trans h) (hn s hs),zero_mul])]
    simp
  simp [h₀] at hm

theorem wall_bound (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ p.s t)
    (h₀ : p.s 0 = 0) (h₁ : p.s 1 = 0) {A : ℝ}
    (hA : 0 < A) (hm : A ≤ |p.moment|) : √(2*π*A) ≤ p.length := by
  obtain ⟨H,hH,hb,hmax⟩ := p.max_height hn (hA.trans_le hm)
  have h := wall_isoperimetric p.hz p.hs h₀ h₁ hH hb hmax
  change |p.swap.moment| / H + _ ≤ _ at h
  simp only [p.swap_moment,h₀,h₁,zero_mul,sub_zero,zero_sub,abs_neg] at h
  have h' : A/H + π*H/2 ≤ p.length :=
    (add_le_add_left (div_le_div_of_nonneg_right hm hH.le) _).trans h
  have hp : 0 ≤ p.length := by linarith [p.height,h₀,h₁]
  apply Real.sqrt_le_iff.mpr
  refine ⟨hp,?_⟩
  have h₁' := sq_le_sq₀ (by positivity : 0 ≤ A/H + π*H/2) hp |>.mpr h'
  nlinarith [sq_nonneg (A/H - π*H/2),div_mul_cancel₀ A hH.ne']

theorem corner_bound (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ p.s t)
    (h₀ : p.s 0 = 0) (h₁ : p.z 1 = 0) {A : ℝ}
    (hA : 0 < A) (hm : A ≤ |p.moment|) : √(π*A) ≤ p.length := by
  obtain ⟨H,hH,hb,hmax⟩ := p.max_height hn (hA.trans_le hm)
  have h := corner_isoperimetric p.hz p.hs h₀ h₁ hH hb hmax
  change |p.swap.moment| / H + _ ≤ _ at h
  simp only [p.swap_moment,h₀,h₁,zero_mul,mul_zero,sub_zero,zero_sub,abs_neg] at h
  have h' : A/H + π*H/4 ≤ p.length :=
    (add_le_add_left (div_le_div_of_nonneg_right hm hH.le) _).trans h
  have hp : 0 ≤ p.length := by linarith [abs_nonneg (p.s 1-p.s 0),p.height_abs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨hp,?_⟩
  have h₁' := sq_le_sq₀ (by positivity : 0 ≤ A/H + π*H/4) hp |>.mpr h'
  nlinarith [sq_nonneg (A/H - π*H/4),div_mul_cancel₀ A hH.ne']

end MixedPath

namespace Curve
variable (P : Curve)

def coords : MixedPath := ⟨P.y,P.x,P.hy,P.hx⟩
theorem x₀ : P.x 0 = P.start 0 := rfl
theorem x₁ : P.x 1 = P.finish 0 := rfl
theorem y₀ : P.y 0 = P.start 1 := rfl
theorem y₁ : P.y 1 = P.finish 1 := rfl

theorem rect (P : Curve) {a : ℝ} (hi : P.core ⊆ interior (rectangle a))
    (hs : P.start ∈ frontier (rectangle a)) (ht : P.finish ∈ frontier (rectangle a)) :
    ∀ t ∈ Icc (0:ℝ) 1, P.f t ∈ rectangle a := by
  intro t ht'
  have hc : IsClosed (rectangle a) := by
    have x : Continuous (fun p : Plane => p 0) := by fun_prop
    have y : Continuous (fun p : Plane => p 1) := by fun_prop
    exact (isClosed_le continuous_const x).inter ((isClosed_le x continuous_const).inter
      ((isClosed_le continuous_const y).inter (isClosed_le y continuous_const)))
  rcases eq_or_lt_of_le ht'.1 with h|h
  · subst t
    exact hc.closure_eq ▸ hs.1
  rcases eq_or_lt_of_le ht'.2 with h'|h'
  · subst t
    exact hc.closure_eq ▸ ht.1
  exact interior_subset (hi ⟨_,⟨h,h'⟩,rfl⟩)

theorem chord : √((P.x 1-P.x 0)^2+(P.y 1-P.y 0)^2) ≤ P.length := by
  have h := speed_bound_chord P.hx P.hy (u := 0) (v := 1) (by simp) (by simp) zero_le_one
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two] at h
  simpa [Wide.point,Real.norm_eq_abs,sq_abs,length,armLength] using h

end Curve

/-- A wall is assigned according to the half-open convention at a corner. -/
inductive Side where
  | bottom | right | top | left
  deriving DecidableEq

namespace Side
def on : Side → ℝ → Prop
  | bottom => fun t => 0 ≤ t ∧ t < 1
  | right => fun t => 1 ≤ t ∧ t < 2
  | top => fun t => 2 ≤ t ∧ t < 3
  | left => fun t => 3 ≤ t ∧ t < 4

def index : Side → ℕ
  | bottom => 0
  | right => 1
  | top => 2
  | left => 3

def ofParam (s : ℝ) := if s < 1 then bottom else if s < 2 then right else
  if s < 3 then top else left

theorem ofParam_on {s : ℝ} (hs : s ∈ Ico 0 4) : (ofParam s).on s := by
  unfold ofParam
  split_ifs <;> simp only [on] <;> constructor <;> linarith [hs.1,hs.2]

theorem mono {s t : ℝ} {i j : Side} (hi : i.on s) (hj : j.on t) (hst : s < t) :
    i.index ≤ j.index := by
  cases i <;> cases j <;> simp only [index,on] at * <;> first | omega | linarith

theorem bottom_values {s a : ℝ} (h : bottom.on s) :
    frame a s 1 = 0 ∧ wallPrimitive a s = 0 := by
  rw [frame_first _ (by linarith [h.2])]
  exact ⟨((Excursions.wall_values a s).1 h.1 h.2.le).2,
    (wallPrimitive_eq a s).1 h.1 (by linarith [h.2])⟩

theorem right_values {s a : ℝ} (h : right.on s) :
    frame a s 0 = a ∧ wallPrimitive a s = 0 := by
  rw [frame_first _ (by linarith [h.2])]
  exact ⟨((Excursions.wall_values a s).2.1 h.1 h.2.le).1,
    (wallPrimitive_eq a s).1 (by linarith [h.1]) h.2.le⟩

theorem top_values {s a : ℝ} (h : top.on s) :
    frame a s 1 = 1 ∧ wallPrimitive a s = frame a s 0 - a := by
  rw [frame_first _ (by linarith [h.2])]
  obtain ⟨hx,hy⟩ := (Excursions.wall_values a s).2.2.1 h.1 h.2.le
  rw [hx,(wallPrimitive_eq a s).2.1 h.1 h.2.le]
  exact ⟨hy,by ring⟩

theorem left_values {s a : ℝ} (h : left.on s) :
    frame a s 0 = 0 ∧ wallPrimitive a s = -a := by
  rw [frame_first _ h.2.le]
  exact ⟨((Excursions.wall_values a s).2.2.2 h.1 h.2.le).1,
    (wallPrimitive_eq a s).2.2.1 h.1 (by linarith [h.2])⟩

end Side

/-- The area record for a directed path between two ordered contacts. -/
structure Between (a : ℝ) (s t : ℝ) where
  P : Curve
  start : P.start = frame a s
  finish : P.finish = frame a t
  inside : ∀ u ∈ Icc (0:ℝ) 1, P.f u ∈ rectangle a
  lower : a/4 ≤ P.moment - (wallPrimitive a t - wallPrimitive a s)
  upper : P.moment - (wallPrimitive a t - wallPrimitive a s) ≤ a-a/4

namespace Between
open Side
variable {a s t : ℝ} (B : Between a s t)

def area := B.P.moment - (wallPrimitive a t - wallPrimitive a s)
theorem yn (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ B.P.y u := (B.inside u hu).2.2.1
theorem yu (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : B.P.y u ≤ 1 := (B.inside u hu).2.2.2
theorem xn (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ B.P.x u := (B.inside u hu).1
theorem xu (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : B.P.x u ≤ a := (B.inside u hu).2.1

theorem same {A : ℝ} {i : Side} (hA : 0 < A) (h : A ≤ B.area)
    (hi : i.on s) (hj : i.on t) : √(2*π*A) ≤ B.P.length := by
  unfold area at h
  let p := B.P.coords
  have hz : p.z 0 = frame a s 0 := congrArg (· 0) B.start
  have hz' : p.z 1 = frame a t 0 := congrArg (· 0) B.finish
  have hy : p.s 0 = frame a s 1 := congrArg (· 1) B.start
  have hy' : p.s 1 = frame a t 1 := congrArg (· 1) B.finish
  change √(2*π*A) ≤ p.length
  change A ≤ p.moment - _ at h
  cases i
  · obtain ⟨e,e'⟩ := bottom_values (a := a) hi
    obtain ⟨f,f'⟩ := bottom_values (a := a) hj
    exact p.wall_bound B.yn (hy.trans e) (hy'.trans f) hA
      (by rw [e',f'] at h; linarith [le_abs_self p.moment])
  · obtain ⟨e,e'⟩ := right_values (a := a) hi
    obtain ⟨f,f'⟩ := right_values (a := a) hj
    rw [← p.swap_length,← p.swap.flipS_length a]
    apply (p.swap.flipS a).wall_bound (fun u hu => sub_nonneg.mpr (B.xu u hu))
      (sub_eq_zero.mpr (hz.trans e).symm) (sub_eq_zero.mpr (hz'.trans f).symm) hA
    rw [e',f'] at h
    rw [MixedPath.flipS_moment,MixedPath.swap_moment]
    simp only [MixedPath.swap]
    rw [hz,hz',e,f,show a*(p.s 1-p.s 0)-(p.s 1*a-p.s 0*a-p.moment) = p.moment by ring]
    linarith [le_abs_self p.moment]
  · obtain ⟨e,e'⟩ := top_values (a := a) hi
    obtain ⟨f,f'⟩ := top_values (a := a) hj
    rw [← p.flipS_length 1]
    apply (p.flipS 1).wall_bound (fun u hu => sub_nonneg.mpr (B.yu u hu))
      (sub_eq_zero.mpr (hy.trans e).symm) (sub_eq_zero.mpr (hy'.trans f).symm) hA
    rw [e',f'] at h
    rw [MixedPath.flipS_moment,hz,hz']
    linarith [neg_le_abs (1*(frame a t 0-frame a s 0)-p.moment)]
  · obtain ⟨e,e'⟩ := left_values (a := a) hi
    obtain ⟨f,f'⟩ := left_values (a := a) hj
    rw [← p.swap_length]
    apply p.swap.wall_bound B.xn (hz.trans e) (hz'.trans f) hA
    rw [MixedPath.swap_moment,hz,hz',e,f]
    rw [e',f'] at h
    simp only [mul_zero,sub_zero,zero_sub,abs_neg]
    linarith [le_abs_self p.moment]

theorem opposite {i j : Side} (hi : i.on s) (hj : j.on t)
    (h : i.index + 2 = j.index) (ha : 1 ≤ a) : 1 ≤ B.P.length := by
  cases i <;> cases j <;> simp [index] at h
  · have e := (bottom_values (a := a) hi).1
    have f := (top_values (a := a) hj).1
    have h := B.P.coords.height
    change B.P.y 1 - B.P.y 0 ≤ B.P.length at h
    rw [Curve.y₀,Curve.y₁,B.start,B.finish,e,f] at h
    linarith
  · have e := (right_values (a := a) hi).1
    have f := (left_values (a := a) hj).1
    have h := B.P.coords.projection_abs
    change |B.P.x 1 - B.P.x 0| ≤ B.P.length at h
    rw [Curve.x₀,Curve.x₁,B.start,B.finish,e,f] at h
    linarith [neg_le_abs (0-a)]

theorem adjacent {A : ℝ} {i j : Side} (hA : 0 < A) (h : A ≤ B.area)
    (hi : i.on s) (hj : j.on t) (hij : i.index + 1 = j.index) :
    √(π*A) ≤ B.P.length := by
  unfold area at h
  let p := B.P.coords
  have hz : p.z 0 = frame a s 0 := congrArg (· 0) B.start
  have hz' : p.z 1 = frame a t 0 := congrArg (· 0) B.finish
  have hy : p.s 0 = frame a s 1 := congrArg (· 1) B.start
  have hy' : p.s 1 = frame a t 1 := congrArg (· 1) B.finish
  change √(π*A) ≤ p.length
  change A ≤ p.moment - _ at h
  cases i <;> cases j <;> simp [index] at hij
  · obtain ⟨e,e'⟩ := bottom_values (a := a) hi
    obtain ⟨f,f'⟩ := right_values (a := a) hj
    rw [← p.flipZ_length a]
    apply (p.flipZ a).corner_bound B.yn (hy.trans e) (sub_eq_zero.mpr (hz'.trans f).symm) hA
    rw [e',f'] at h
    rw [MixedPath.flipZ_moment,abs_neg]
    linarith [le_abs_self p.moment]
  · obtain ⟨e,e'⟩ := right_values (a := a) hi
    obtain ⟨f,f'⟩ := top_values (a := a) hj
    rw [← p.swap_length,← p.swap.flipS_length a,← (p.swap.flipS a).flipZ_length 1]
    apply ((p.swap.flipS a).flipZ 1).corner_bound (fun u hu => sub_nonneg.mpr (B.xu u hu))
      (sub_eq_zero.mpr (hz.trans e).symm) (sub_eq_zero.mpr (hy'.trans f).symm) hA
    rw [e',f'] at h
    rw [MixedPath.flipZ_moment,abs_neg,MixedPath.flipS_moment,MixedPath.swap_moment]
    simp only [MixedPath.swap]
    rw [hz,hz',hy',e,f]
    rw [show a*(1-p.s 0)-(1*frame a t 0-p.s 0*a-p.moment) =
      p.moment - (frame a t 0-a) by ring]
    linarith [le_abs_self (p.moment - (frame a t 0-a))]
  · obtain ⟨e,e'⟩ := top_values (a := a) hi
    obtain ⟨f,f'⟩ := left_values (a := a) hj
    rw [← p.flipS_length 1]
    apply (p.flipS 1).corner_bound (fun u hu => sub_nonneg.mpr (B.yu u hu))
      (sub_eq_zero.mpr (hy.trans e).symm) (hz'.trans f) hA
    rw [e',f'] at h
    rw [MixedPath.flipS_moment,hz,hz',f]
    linarith [neg_le_abs (1*(0-frame a s 0)-p.moment)]

theorem across_origin {A : ℝ} (hA : 0 < A) (h : A ≤ a-B.area)
    (hi : bottom.on s) (hj : left.on t) : √(π*A) ≤ B.P.length := by
  obtain ⟨e,e'⟩ := bottom_values (a := a) hi
  obtain ⟨f,f'⟩ := left_values (a := a) hj
  unfold area at h
  rw [e',f'] at h
  exact B.P.coords.corner_bound B.yn ((congrArg (· 1) B.start).trans e)
    ((congrArg (· 0) B.finish).trans f) hA (by
      change A ≤ |B.P.moment|
      linarith [neg_le_abs B.P.moment])

theorem basic (ha : 1 ≤ a) (hst : s < t) (hs : s ∈ Ico 0 4) (ht : t ∈ Ico 0 4) :
    min 1 √(π*(a/4)) ≤ B.P.length := by
  have hi := ofParam_on hs
  have hj := ofParam_on ht
  have he := mono hi hj hst
  have hA : 0 < a/4 := by linarith
  rcases eq_or_ne (ofParam s) (ofParam t) with h|h
  · rw [← h] at hj
    refine (min_le_right _ _).trans (le_trans ?_ (B.same hA B.lower hi hj))
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  rcases eq_or_ne ((ofParam s).index + 1) (ofParam t).index with h'|h'
  · exact (min_le_right _ _).trans (B.adjacent hA B.lower hi hj h')
  rcases eq_or_ne ((ofParam s).index + 2) (ofParam t).index with h''|h''
  · exact (min_le_left _ _).trans (B.opposite hi hj h'' ha)
  have h₀ : ofParam s = bottom ∧ ofParam t = left := by
    cases h₁ : ofParam s <;> cases h₂ : ofParam t <;>
      simp [h₁,h₂,index] at h h' h'' he ⊢
  rw [h₀.1] at hi
  rw [h₀.2] at hj
  exact (min_le_right _ _).trans (B.across_origin hA (by unfold area; linarith [B.upper]) hi hj)

