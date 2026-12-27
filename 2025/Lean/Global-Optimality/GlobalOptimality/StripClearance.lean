import GlobalOptimality.LargeGap
import GlobalOptimality.CapacityGeometry

/-! # The strip between large discs

The first grid site above the lower boundary has a predecessor in the
strip. The distance between the two boundary curves is estimated by
secants of the square root.
-/

namespace GlobalOptimality
namespace StripClearance

noncomputable section

def level (R D x : ℝ) := Real.sqrt (R^2 - (D-|x|)^2)
def height (R D : ℝ) := Real.sqrt ((R+0.707)^2-D^2)
def reach (x : ℝ) := Real.sqrt (0.707^2-x^2)

theorem reach_sq {x : ℝ} (hx : |x| ≤ 0.5) : reach x ^ 2 = 0.707^2-x^2 := by
  apply Real.sq_sqrt
  nlinarith [abs_le.mp hx]

theorem reach_le (x : ℝ) : reach x ≤ 0.707 := by
  unfold reach
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num, by nlinarith [sq_nonneg x]⟩

theorem height_sq {R D : ℝ} (hR : 75 ≤ R) (hD : D ≤ R+0.5) (hd : R ≤ D) :
    height R D ^ 2 = (R+0.707)^2-D^2 := by
  exact Real.sq_sqrt (by nlinarith)

private theorem zero_gap {R v Y L : ℝ} (hR : 75 ≤ R) (hv' : v ≤ 0.5)
    (hy : 0 ≤ Y) (hl : 0 ≤ L) (hy' : Y^2 = 1.414*R+0.499849)
    (hl' : L^2 = 2*R*v-v^2) :
    1.676+8.6*(0.5-v) < Y-L := by
  let M := Real.sqrt (R-0.25)
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  have hm' : M^2 = R-0.25 := Real.sq_sqrt (by linarith)
  have h₁ : 3.352*M < 0.414*R+0.749849-1.676^2 := by
    have hsq : (3.352*M)^2 < (0.414*R+0.749849-1.676^2)^2 := by
      nlinarith only [hm',hR,sq_nonneg (R-75)]
    nlinarith
  have h₂ : 17.2*M ≤ 2*R-1 := by
    have hsq : (17.2*M)^2 ≤ (2*R-1)^2 := by
      nlinarith only [hm',hR,sq_nonneg (R-75)]
    nlinarith
  have h₃ : L ≤ M := by
    have hsq : L^2 ≤ M^2 := by
      nlinarith only [hl',hm',mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ 2*R-0.5-v by linarith)]
    nlinarith
  have h₄ : 8.6*(0.5-v) ≤ M-L := by
    apply le_of_mul_le_mul_right _ (show 0 < M+L by nlinarith)
    have h : 8.6*(M+L) ≤ 2*R-0.5-v := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hv'),hl',hm']
  have h₅ : 1.676+M < Y := by nlinarith only [hm,hm',h₁,hy,hy']
  linarith

/-- Moving the centres apart decreases the lower curve at least as
quickly as it decreases the height of the reduced third disc. -/
private theorem gap_compare {R g v Y L Y₀ L₀ : ℝ}
    (hR : 75 ≤ R) (hg : 0 ≤ g) (hgv : g ≤ v) (hv : v ≤ 0.5)
    (hy : 0 ≤ Y) (_hl : 0 ≤ L) (hy₀ : 0 ≤ Y₀) (hl₀ : 0 ≤ L₀)
    (hY : Y^2 = (R+0.707)^2-(R+g)^2) (hL : L^2 = R^2-(R+g-v)^2)
    (hY₀ : Y₀^2 = 1.414*R+0.499849) (hL₀ : L₀^2 = 2*R*v-v^2) :
    Y₀-L₀ ≤ Y-L := by
  have hv' : 0 ≤ v := hg.trans hgv
  have h₁ : L₀^2 ≤ R := by
    nlinarith only [hL₀, sq_nonneg v, mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ R by linarith)]
  have h₂ : L^2 ≤ L₀^2 := by
    nlinarith only [hL,hL₀,mul_nonneg hg (show 0 ≤ 2*R-2*v+g by linarith)]
  have h₃ : 1.16*L₀ ≤ Y₀ := by nlinarith only [h₁,hY₀,hR,hl₀,hy₀]
  have h₄ : 1.16*L ≤ Y := by
    have hdiff : 0.414*R ≤ Y^2-L^2 := by
      nlinarith only [hY,hL,hgv,hv,
        mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 2*R+2*g-0.5-v by linarith)]
    nlinarith only [hdiff,h₁,h₂,hR,hy]
  have h₅ : 0 < Y+Y₀ := by nlinarith only [hY₀,hR,hy,hy₀]
  have h₆ : 0 ≤ L₀-L := by nlinarith
  have h₇ : (Y₀-Y)*(Y₀+Y) ≤ 1.16*((L₀-L)*(L₀+L)) := by
    have h : 2*R+g ≤ 1.16*(2*R-2*v+g) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h hg,hY,hL,hY₀,hL₀]
  have h₈ := mul_le_mul_of_nonneg_left (show 1.16*(L₀+L) ≤ Y₀+Y by linarith) h₆
  have h₉ : Y₀-Y ≤ L₀-L :=
    le_of_mul_le_mul_right (by linarith only [h₇,h₈]) h₅
  linarith

theorem gap {R D x : ℝ} (hR : 75 ≤ R) (hd : R ≤ D) (hD : D ≤ R+0.5)
    (hx : |x| ≤ 0.5) :
    min 2.13 (1.676+8.6*(0.5-|x|)) < height R D - level R D x := by
  have hy : 0 ≤ height R D := Real.sqrt_nonneg _
  have hy' := height_sq hR hD hd
  by_cases h : D-R ≤ |x|
  · let Y₀ := Real.sqrt (1.414*R+0.499849)
    let L₀ := Real.sqrt (2*R*|x|-|x|^2)
    have hy₀ : 0 ≤ Y₀ := Real.sqrt_nonneg _
    have hl₀ : 0 ≤ L₀ := Real.sqrt_nonneg _
    have hy₀' : Y₀^2 = 1.414*R+0.499849 := Real.sq_sqrt (by linarith)
    have hl₀' : L₀^2 = 2*R*|x|-|x|^2 :=
      Real.sq_sqrt (by nlinarith [abs_nonneg x])
    have hl : 0 ≤ level R D x := Real.sqrt_nonneg _
    have hl' : level R D x ^ 2 = R^2-(R+(D-R)-|x|)^2 := by
      rw [show R+(D-R) = D by ring]
      exact Real.sq_sqrt (by nlinarith)
    exact (min_le_right _ _).trans_lt
      ((zero_gap hR hx hy₀ hl₀ hy₀' hl₀').trans_le
      (gap_compare hR (sub_nonneg.mpr hd) h hx hy hl hy₀ hl₀ (by rw [hy'];ring) hl' hy₀' hl₀'))
  · have hl : level R D x = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
    have h₁ : 5.5 < height R D := by nlinarith
    -- In this case only the uniform bound on the step is needed.
    rw [hl]
    exact (min_le_left _ _).trans_lt (by linarith)

/-- Bounds on the three possible predecessor steps. -/
theorem step {c t x z d : ℝ} (ht : 0 ≤ t) (hc : t ≤ c) (h : c^2+t^2 = 1)
    (hx : |x| ≤ 0.5) (hz : |z| ≤ 0.5)
    (hstep : (x = z+t ∧ d = c) ∨ (x = z-c ∧ d = t) ∨
      (x = z-c+t ∧ d = c+t ∧ 0.5-t < z ∧ z < c-0.5)) :
    d+reach z ≤ min 2.13 (1.676+8.6*(0.5-|x|)) := by
  have ht' : t ≤ 0.708 := by nlinarith
  have hc' : c ≤ 1 := by nlinarith
  have hd : d ≤ 1.415 := by
    rcases hstep with ⟨_,h₁⟩ | ⟨_,h₁⟩ | ⟨_,h₁,_⟩ <;> nlinarith [sq_nonneg (c-t)]
  have hb := reach_le z
  refine le_min (by linarith) ?_
  by_cases hs : |x| ≤ 0.43
  · linarith
  have hx' : 0.43 < |x| := lt_of_not_ge hs
  have hr := reach_sq hz
  have hp : 0 ≤ reach z := Real.sqrt_nonneg _
  rcases hstep with ⟨rfl,hd'⟩ | ⟨rfl,hd'⟩ | ⟨rfl,hd',h₁,h₂⟩
  · have h₃ : (t*z+c*reach z)^2 ≤ 0.707^2 := by
      nlinarith only [congrArg₂ (· * ·) h (show z^2+reach z^2 = 0.707^2 by linarith),
        sq_nonneg (c*z-t*reach z)]
    have h₄ : c+reach z ≤ 1.676 := by
      have h₅ : 0.43^2 < (z+t)^2 := by nlinarith only [sq_abs (z+t),hx']
      have h₆ : t*z+c*reach z ≤ 0.707 := by nlinarith only [h₃]
      nlinarith only [h,hr,h₆,h₅,hc,ht,hp]
    linarith
  · linarith
  · have hx₀ : z-c+t < 0 := by
      by_contra! hn
      rw [abs_of_nonneg hn] at hx'
      linarith
    rw [abs_of_neg hx₀] at hx ⊢
    have h₃ : reach z+0.57*z < 0.815 := by
      nlinarith only [hr, sq_nonneg (z-0.57*reach z)]
    have h₄ : c ≤ 1-t^2/2 := by nlinarith [sq_nonneg (1-c)]
    nlinarith only [h₃,h₄,h₁,hd',sq_nonneg (9.6*t-1.57)]

private theorem predecessor (X Y : ℤ × ℤ → ℝ) (p : ℤ × ℤ) {c t : ℝ}
    (ht : 0 ≤ t) (hc : t ≤ c) (hv : c^2+t^2 = 1) (hz : |X p| ≤ 0.5)
    (h₁ : ∀ q, ∃ w, X w = X q-c ∧ Y w = Y q-t)
    (h₂ : ∀ q, ∃ w, X w = X q+t ∧ Y w = Y q-c) :
    ∃ q, |X q| ≤ 0.5 ∧ Y q < Y p ∧
      Y p-Y q+reach (X p) ≤ min 2.13 (1.676+8.6*(0.5-|X q|)) := by
  have hpos : 0 < c := by nlinarith
  have hmax : c ≤ 1 := by nlinarith
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  by_cases ha : X p ≤ 0.5-t
  · obtain ⟨w,hw,hw'⟩ := h₂ p
    have hwx : |X w| ≤ 0.5 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨w,hwx,by linarith,step ht hc hv hwx hz (Or.inl ⟨hw,by linarith⟩)⟩
  obtain ⟨v,hv₁,hv₂⟩ := h₁ p
  by_cases hb : c-0.5 ≤ X p
  · have hvx : |X v| ≤ 0.5 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨v,hvx,by linarith,step ht hc hv hvx hz (Or.inr (Or.inl ⟨hv₁,by linarith⟩))⟩
  obtain ⟨w,hw,hw'⟩ := h₂ v
  have hwx : |X w| ≤ 0.5 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨w,hwx,by linarith,step ht hc hv hwx hz
    (Or.inr (Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩))⟩

private theorem shifts (a b : ℂ) (D : ℝ) (hne : a ≠ b) :
    ∃ X : ℤ × ℤ → ℝ, (∀ p, |X p| = |(normalFrame a b (grid p.1 p.2)).re-D|) ∧
    ∃ c t : ℝ, 0 ≤ t ∧ t ≤ c ∧ c^2+t^2 = 1 ∧
      (∀ q, ∃ w, X w = X q-c ∧
        (normalFrame a b (grid w.1 w.2)).im = (normalFrame a b (grid q.1 q.2)).im-t) ∧
      (∀ q, ∃ w, X w = X q+t ∧
        (normalFrame a b (grid w.1 w.2)).im = (normalFrame a b (grid q.1 q.2)).im-c) := by
  let u := normalRotation a b
  obtain ⟨i,j,hv,hc⟩ := horizontal_basis u (normalRotation_norm hne)
  let v := u*grid i j
  have hsq : v.re^2+v.im^2 = 1 := by
    have h : ‖v‖^2 = 1 := by rw [show ‖v‖ = 1 from hv,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    nlinarith
  have h : |v.im| ≤ v.re := by
    change Real.sqrt (1/2) ≤ v.re at hc
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
    have hpos := Real.sqrt_nonneg (1/2)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let f (q : ℤ × ℤ) := normalFrame a b (grid q.1 q.2)
  have shift (q : ℤ × ℤ) (m n : ℤ) :
      f (q.1-m,q.2-n) = f q-u*grid m n := by
    unfold f normalFrame
    change u*(grid _ _-a) = u*(grid _ _-a)-_
    rw [← mul_sub]
    congr 1
    apply Complex.ext <;> simp [grid,point] <;> ring
  have hi : u*grid (-j) i = v*Complex.I := by
    unfold v
    rw [mul_assoc]
    congr 1
    apply Complex.ext <;> simp [grid,point,Complex.mul_re,Complex.mul_im]
  by_cases hv' : 0 ≤ v.im
  · refine ⟨fun q => (f q).re-D,fun _ => rfl,v.re,|v.im|,abs_nonneg _,h,
      by rw [sq_abs]; exact hsq,?_,?_⟩
    · intro q
      refine ⟨(q.1-i,q.2-j),?_,?_⟩
      · dsimp only
        rw [shift,Complex.sub_re]
        change _ - v.re - D = _
        ring
      · change (f _).im = (f q).im-_
        rw [shift,Complex.sub_im,abs_of_nonneg hv']
    · intro q
      refine ⟨(q.1-(-j),q.2-i),?_,?_⟩
      · dsimp only
        rw [shift,hi,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,abs_of_nonneg hv']
        ring
      · change (f _).im = (f q).im-_
        rw [shift,hi,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im]
        ring
  · have hv'' := lt_of_not_ge hv'
    refine ⟨fun q => -((f q).re-D),fun _ => abs_neg _,v.re,|v.im|,abs_nonneg _,h,
      by rw [sq_abs]; exact hsq,?_,?_⟩
    · intro q
      have hn : u*grid (-i) (-j) = -v := by
        unfold v
        rw [← mul_neg]
        congr 1
      refine ⟨(q.1-(-i),q.2-(-j)),?_,?_⟩
      · dsimp only
        rw [shift,hn,Complex.sub_re,Complex.neg_re]
        ring
      · change (f _).im = (f q).im-_
        rw [shift,hn,Complex.sub_im,Complex.neg_im,abs_of_neg hv'']
    · intro q
      refine ⟨(q.1-(-j),q.2-i),?_,?_⟩
      · dsimp only
        rw [shift,hi,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,abs_of_neg hv'']
        ring
      · change (f _).im = (f q).im-_
        rw [shift,hi,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im]
        ring

private theorem first_site {a b : ℂ} (hne : a ≠ b) {R D : ℝ}
    (hR : 75 ≤ R) (hd : R ≤ D) (hD : D ≤ R+0.5) (he : dist a b = 2*D) :
    ∃ i j : ℤ, let z := normalFrame a b (grid i j)
      |z.re-D| ≤ 0.5 ∧ level R D (z.re-D) < z.im ∧
        z.im+reach (z.re-D) < height R D := by
  classical
  obtain ⟨X,hX,c,t,ht,hc,hv,h₁,h₂⟩ := shifts a b D hne
  let Y (q : ℤ × ℤ) := (normalFrame a b (grid q.1 q.2)).im
  let S := (discSiteFinset a (3*R)).filter
    (fun q => |X q| ≤ 0.5 ∧ level R D (X q) < Y q)
  have within (q : ℤ × ℤ) (hx : |X q| ≤ 0.5) (hy : level R D (X q) < Y q)
      (hy' : Y q ≤ R+2) : q ∈ S := by
    refine Finset.mem_filter.mpr ⟨mem_discSiteFinset.mpr ?_,hx,hy⟩
    have hy₀ : 0 < Y q := (Real.sqrt_nonneg _).trans_lt hy
    rw [hX] at hx
    rw [← normalFrame_dist hne, normalFrame_center]
    apply le_of_sq_le_sq _ (by linarith)
    rw [dist_sq_coordinates]
    simp only [Complex.zero_re,Complex.zero_im,sub_zero]
    change _ + Y q ^ 2 ≤ _
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    nlinarith
  obtain ⟨i,j,hx,hy⟩ := strip_site hne (R+1)
  rw [he, show 2*D/2 = D by ring] at hx
  have hs : Real.sqrt (1/2) < 1 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)]
  have hy' : R < Y (i,j) ∧ Y (i,j) ≤ R+2 := by
    change |Y (i,j)-(R+1)| ≤ _ at hy
    exact ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
  have hp : (i,j) ∈ S := within _ (by rw [hX]; linarith)
    (lt_of_le_of_lt (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith [sq_nonneg (D-|X (i,j)|)]⟩) hy'.1) hy'.2
  obtain ⟨p,hp',hmin⟩ := Finset.exists_min_image S Y ⟨_,hp⟩
  obtain ⟨hx',hy₁⟩ := (Finset.mem_filter.mp hp').2
  obtain ⟨q,hxq,hyq,hstep⟩ := predecessor X Y p ht hc hv hx' h₁ h₂
  have hpred : Y q ≤ level R D (X q) := by
    by_contra! hn
    exact hyq.not_ge (hmin q (within q hxq hn (hyq.le.trans ((hmin _ hp).trans hy'.2))))
  have hg := gap hR hd hD hxq
  have hgt : Y p+reach (X p) < height R D := by linarith
  have heq : reach (X p) = reach ((normalFrame a b (grid p.1 p.2)).re-D) := by
    unfold reach
    rw [← sq_abs (X p), hX, sq_abs]
  rw [heq] at hgt
  unfold level at hy₁
  rw [hX] at hy₁ hx'
  exact ⟨p.1,p.2,hx',hy₁,hgt⟩

private theorem third_disc {R D x y u v : ℝ}
    (hR : 75 ≤ R) (hd : R ≤ D) (hD : D ≤ R+0.5) (hx : |x| ≤ 0.5)
    (hy : 0 < y) (h₁ : (R+0.707)^2 ≤ (u+D)^2+v^2)
    (h₂ : (R+0.707)^2 ≤ (u-D)^2+v^2)
    (h₃ : (u-x)^2+(v-y)^2 ≤ 0.707^2) : height R D ≤ y+reach x := by
  have hY := height_sq hR hD hd
  have hY₀ : 0 ≤ height R D := Real.sqrt_nonneg _
  have hY₁ : 5 < height R D := by nlinarith
  have hY₂ : 6*height R D ≤ R := by
    have h : 36*height R D^2 ≤ R^2 := by
      nlinarith only [hY,hd,hR,mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ D+R by linarith),
        mul_nonneg (show 0 ≤ R by linarith) (show 0 ≤ R-75 by linarith)]
    nlinarith
  have hu : |u| ≤ 1.207 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (v-y)]
  have hv : height R D ^ 2+2*D*|u|-|u|^2 ≤ v^2 := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      linarith only [hY,h₂]
    · rw [abs_of_nonpos h]
      linarith only [hY,h₁]
  have hv' : height R D + 2.01*|u| ≤ v := by
    have h : 4.02*height R D+5.0401*|u| ≤ 2*D := by linarith
    have hsq : (height R D+2.01*|u|)^2 ≤ v^2 := by
      linarith only [hv, mul_le_mul_of_nonneg_right h (abs_nonneg u)]
    have hpos : 0 < v := by nlinarith [sq_nonneg (u-x),abs_nonneg u]
    nlinarith
  have hb := reach_sq hx
  have hb₀ : 0 ≤ reach x := Real.sqrt_nonneg _
  have hb₁ : 0.499 ≤ reach x := by
    nlinarith [sq_abs x,abs_nonneg x]
  have hcut : 2*u*x ≤ |u| := by
    have h : |u*x| ≤ |u| * 0.5 := by rw [abs_mul]; gcongr
    linarith [le_abs_self (u*x)]
  have hdist : (v-y)^2 ≤ (reach x+2.01*|u|)^2 := by
    nlinarith only [hb,h₃,hcut,sq_nonneg u,sq_nonneg |u|,abs_nonneg u,
      mul_le_mul_of_nonneg_right hb₁ (abs_nonneg u)]
  nlinarith [abs_nonneg u]

theorem gap_half {A : Arrangement} {d e : DiscAddress A} {R D : ℝ}
    (hd : d.size = R) (he : e.size = R) (hne : d ≠ e) (hr : 75 ≤ R)
    (hsmall : ∀ i, 0.707 ≤ A.radius i) (hD : dist d.position e.position = 2*D) :
    R+0.5 < D := by
  by_contra! hn
  have hsep := DiscAddress.separation hne
  rw [hd,he,hD] at hsep
  have hd' : R ≤ D := by linarith
  have hne' : d.position ≠ e.position := by
    intro h
    rw [h,dist_self] at hD
    linarith
  let f := normalFrame d.position e.position
  have hf : ∀ a b, dist (f a) (f b) = dist a b := normalFrame_dist hne'
  have hfd : f d.position = 0 := normalFrame_center _ _
  have hfe : f e.position = point (2*D) 0 := by
    rw [← hD]
    exact normalFrame_other hne'
  obtain ⟨i,j,hx,hy,hg⟩ := first_site hne' hr hd' hn hD
  let z := grid i j
  let x := (f z).re-D
  let y := (f z).im
  change |x| ≤ 0.5 at hx
  change level R D x < y at hy
  change y+reach x < height R D at hg
  have hy₀ : 0 < y := (Real.sqrt_nonneg _).trans_lt hy
  have hsq : R^2 < (D-|x|)^2+y^2 := by
    by_contra! h
    exact hy.not_ge (Real.le_sqrt_of_sq_le (by linarith))
  have h₁ : R^2 < (x+D)^2+y^2 := by
    have hs : (D-|x|)^2 ≤ (x+D)^2 := by nlinarith [neg_le_abs x, (abs_le.mp hx).1]
    linarith
  have h₂ : R^2 < (x-D)^2+y^2 := by
    have hs : (D-|x|)^2 ≤ (x-D)^2 := by nlinarith [le_abs_self x, (abs_le.mp hx).2]
    linarith
  obtain ⟨a,ha⟩ := A.covered_by_address i j
  change dist z a.position ≤ a.size at ha
  have hnot : a ≠ d := by
    intro h
    rw [h, hd, ← hf, hfd] at ha
    have hs := pow_le_pow_left₀ dist_nonneg ha 2
    rw [dist_sq_coordinates] at hs
    simp only [Complex.zero_re, Complex.zero_im, sub_zero] at hs
    dsimp [x,y] at h₁
    linarith
  have hnot' : a ≠ e := by
    intro h
    rw [h, he, ← hf, hfe] at ha
    have hs := pow_le_pow_left₀ dist_nonneg ha 2
    rw [dist_sq_coordinates] at hs
    change ((f z).re-2*D)^2+((f z).im-0)^2 ≤ R^2 at hs
    dsimp [x,y] at h₂
    linarith
  obtain ⟨w,hw,hwz⟩ := shrink_toward a.position z (by norm_num : (0:ℝ) ≤ 0.707)
    (hsmall a.index) (le_refl 0) (by rw [add_zero]; exact ha)
  rw [add_zero, ← hf, dist_comm] at hwz
  have hw₁ := shrink_preserves_separation (DiscAddress.separation hnot) hw
    (show dist d.position d.position ≤ d.size - d.size by simp)
  have hw₂ := shrink_preserves_separation (DiscAddress.separation hnot') hw
    (show dist e.position e.position ≤ e.size - e.size by simp)
  rw [hd, ← hf, hfd] at hw₁
  rw [he, ← hf, hfe] at hw₂
  have hs₁ := pow_le_pow_left₀ (show 0 ≤ 0.707 + R by linarith) hw₁ 2
  have hs₂ := pow_le_pow_left₀ (show 0 ≤ 0.707 + R by linarith) hw₂ 2
  rw [dist_sq_coordinates] at hs₁ hs₂
  change (0.707+R)^2 ≤ ((f w).re-0)^2 + ((f w).im-0)^2 at hs₁
  change (0.707+R)^2 ≤ ((f w).re-2*D)^2 + ((f w).im-0)^2 at hs₂
  have hz := pow_le_pow_left₀ dist_nonneg hwz 2
  rw [dist_sq_coordinates] at hz
  apply hg.not_ge
  apply third_disc (u := (f w).re-D) (v := (f w).im) hr hd' hn hx hy₀
  · linarith
  · linarith
  · dsimp [x,y]
    linarith

end
end StripClearance

theorem Arrangement.strip_gap (A : Arrangement) {R b : ℝ} (hR : 75 ≤ R)
    (hb : 0.707 ≤ b) (hb' : b ≤ 1.7) (hsmall : ∀ i, b ≤ A.radius i)
    {d e : DiscAddress A} (hd : d.size = R) (he : e.size = R) (hne : d ≠ e) :
    (R+b)^2 ≤ (dist d.position e.position/2)^2+(b+0.708)^2 := by
  let D := dist d.position e.position/2
  have hD : dist d.position e.position = 2*D := by dsimp [D]; ring
  have hfar := StripClearance.gap_half hd he hne hR (fun i => hb.trans (hsmall i)) hD
  have h := near_owner hd he hne hR (by linarith) hb' hsmall 0 le_rfl D hD (by
    intro x y hx _
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    constructor <;> nlinarith [sq_nonneg y])
  change _ ≤ D^2+_
  linarith only [h]

theorem Arrangement.clearance_690 (A : Arrangement) {R : ℝ} (hR : 75 ≤ R)
    (hsmall : ∀ i, 0.707 ≤ A.radius i)
    {d e : DiscAddress A} (hd : d.size = R) (he : e.size = R) (hne : d ≠ e) :
    2*(R+0.69) ≤ dist d.position e.position := by
  have h := A.strip_gap hR le_rfl (by norm_num) hsmall hd he hne
  nlinarith [dist_nonneg (x := d.position) (y := e.position)]

end GlobalOptimality
