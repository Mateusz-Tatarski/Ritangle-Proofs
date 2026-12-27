import GlobalOptimality.ChordIndices

/-! # Refinement of the four-coordinate boxes

The lower and upper bounds on z ± x and z ± y are intersected in
opposite pairs. Only the upper endpoint of the small radius interval
enters the lens estimate. The bounds in this file are closed.
-/

namespace GlobalOptimality.FourIndices.Arc
open Real
noncomputable section
set_option maxHeartbeats 900000

structure Closed (f : Frame) {R s : ℝ} (I : Indices R s) : Prop where
  n_eq : I.n = f.n
  radius : (f.L:ℝ) ≤ R ∧ R ≤ (f.U:ℝ)
  x : (f.xl:ℝ) ≤ I.x ∧ I.x ≤ (f.xh:ℝ)
  y : (f.yl:ℝ) ≤ I.y ∧ I.y ≤ (f.yh:ℝ)
  z : (f.zl:ℝ) ≤ I.z ∧ I.z ≤ (f.zh:ℝ)

def Frame.root (N : ℕ) : Frame :=
  let n := (N:ℚ)/2
  ⟨n,n+0.5,n+0.854,0,0.177,0,0.177,0.5,0.856⟩

def yTest (S Y : ℚ) : Bool :=
  decide (S ≤ 0.91 ∧ 0 ≤ Y ∧ S^2-1/4 ≤ Y^2)

variable {R s : ℝ} {I : Indices R s} {N : ℕ} {k : Quad} {f : Frame} {S Y : ℚ}

theorem root_closed (h : HasIndices I N k) : Closed (Frame.root N) I := by
  have h₁ := I.x_pos
  have h₂ := I.xy
  have h₃ := I.y_bound
  have h₄ := h.centre
  have h₅ := I.top.thin
  have h₆ := I.bottom.thick
  obtain ⟨h₇,h₈⟩ := I.z_bounds
  constructor <;> norm_num [Frame.root] <;> first | linarith | constructor <;> linarith

private theorem lens_raise (hs : 0.78 ≤ s) (hu : s ≤ (S:ℝ))
    (ht : yTest S Y = true) {w : ℝ} (hw : 344 ≤ w) (hw' : R ≤ w+1) :
    √(s^2-1/4)*w-s*R ≤ (Y:ℝ)*w-(S:ℝ)*R := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true ht
  have h₄ := Rat.cast_le (K:=ℝ) |>.mpr h₁
  norm_num at h₄
  have h₅ : (0:ℝ) ≤ Y := by exact_mod_cast h₂
  have h₆ := Rat.cast_le (K:=ℝ) |>.mpr h₃
  push_cast at h₆
  have hq : √(s^2-1/4) ≤ s-0.14 := by
    rw [sqrt_le_iff]; constructor <;> linarith
  have hq' : √(s^2-1/4) + 1.01*((S:ℝ)-s) ≤ Y := by
    apply le_of_sq_le_sq _ h₅
    have he := sq_sqrt (show 0 ≤ s^2-1/4 by nlinarith)
    have h₇ : 1.01*(2*√(s^2-1/4)+1.01*((S:ℝ)-s)) ≤ S+s := by linarith
    linarith only [he,h₆,mul_le_mul_of_nonneg_right h₇ (sub_nonneg.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_right hq' (by linarith : 0 ≤ w),
    mul_le_mul_of_nonneg_left (show R ≤ 1.01*w by linarith) (sub_nonneg.mpr hu)]

structure Span where
  lo : ℚ
  hi : ℚ

def sideSpan (f : Frame) (S Y : ℚ) (j : ℕ) (h t : ℚ) : Span :=
  let k := (j:ℚ)/2
  ⟨max (1/2) (k*(k+2*t)/(2*f.n)),
    min 0.856 (((k+2.5)*(k+2.5-2*t)+2*Y*(f.n-h)-2*S*f.L-1/4)/(2*f.n))⟩

private theorem side_closed (hf : Closed f I) (hs : 0.78 ≤ s) (hu : s ≤ (S:ℝ))
    (ht : yTest S Y = true) {u v a : ℝ} {j : ℕ} {h t : ℚ}
    (B : Bounds R s I.n I.z u v a) (hj : 2*a = j)
    (he : -I.y ≤ u) (he' : u ≤ I.y)
    (hh : (h:ℝ) ≤ u) (hv : (t:ℝ) ≤ v) :
    ((sideSpan f S Y j h t).lo:ℝ) ≤ I.z+u ∧ I.z+u ≤ ((sideSpan f S Y j h t).hi:ℝ) := by
  have hn : 0 < I.n := by linarith [I.n_lo]
  have ha : 0 ≤ a := by linarith [B.min]
  have hY : (0:ℝ) ≤ Y := by exact_mod_cast (of_decide_eq_true ht).2.1
  have hS : (0:ℝ) ≤ S := by linarith
  have hw : 344 ≤ I.n-u := by linarith [I.y_bound,I.n_lo]
  have hw' : R ≤ I.n-u+1 := by linarith [I.top.thin]
  have hr := lens_raise hs hu ht hw hw'
  norm_num only [sideSpan]
  push_cast
  rw [← hf.n_eq,show (j:ℝ)/2 = a by linarith]
  rw [max_le_iff,le_min_iff,div_le_iff₀ (by positivity : 0 < 2*I.n),
    le_div_iff₀ (by positivity : 0 < 2*I.n)]
  norm_num
  exact ⟨⟨by linarith [I.z_bounds.1,I.bottom.thick],
    by linarith only [B.lo,mul_le_mul_of_nonneg_left hv ha]⟩,
    by linarith [I.z_bounds.2,I.top.thin],
    by linarith only [B.lens,hr,mul_le_mul_of_nonneg_left hf.radius.1 hS,
      mul_le_mul_of_nonneg_left hh hY,
      mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ a + 2.5)]⟩

private def reframe (f : Frame) (a b c d : Span) : Frame :=
  let zl := max f.zl (max ((a.lo+d.lo)/2) ((b.lo+c.lo)/2))
  let zh := min f.zh (min ((a.hi+d.hi)/2) ((b.hi+c.hi)/2))
  let xl := max f.xl (max ((c.lo-b.hi)/2) (max (c.lo-zh) (zl-b.hi)))
  let yl := max f.yl (max ((d.lo-a.hi)/2) (max (d.lo-zh) (max (zl-a.hi) xl)))
  let L := max f.L (max (f.n+zl-0.002) (f.n+1/2+yl))
  let U := min f.U (min (f.n+zh) (f.n+0.854-yl))
  let yh := min f.yh (min ((d.hi-a.lo)/2) (min (d.hi-zl) (min (zh-a.lo) (0.854-L+f.n))))
  let xh := min f.xh (min ((c.hi-b.lo)/2) (min (c.hi-zl) (min (zh-b.lo) yh)))
  ⟨f.n,L,U,xl,xh,yl,yh,zl,zh⟩

private theorem reframe_sound (hf : Closed f I) {a b c d : Span}
    (ha : (a.lo:ℝ) ≤ I.z + -I.y ∧ I.z + -I.y ≤ (a.hi:ℝ))
    (hb : (b.lo:ℝ) ≤ I.z + -I.x ∧ I.z + -I.x ≤ (b.hi:ℝ))
    (hc : (c.lo:ℝ) ≤ I.z + I.x ∧ I.z + I.x ≤ (c.hi:ℝ))
    (hd : (d.lo:ℝ) ≤ I.z + I.y ∧ I.z + I.y ≤ (d.hi:ℝ)) :
    Closed (reframe f a b c d) I := by
  have hn := hf.n_eq
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  obtain ⟨hc₁,hc₂⟩ := hc
  obtain ⟨hd₁,hd₂⟩ := hd
  have h₁ := I.xy
  have h₂ := I.top.thin
  have h₃ := I.bottom.thick
  obtain ⟨h₄,h₅⟩ := I.z_bounds
  obtain ⟨hL,hU⟩ := hf.radius
  obtain ⟨hxl,hxh⟩ := hf.x
  obtain ⟨hyl,hyh⟩ := hf.y
  obtain ⟨hzl,hzh⟩ := hf.z
  generalize hzlo : max f.zl (max ((a.lo+d.lo)/2) ((b.lo+c.lo)/2)) = zl
  generalize hzhi : min f.zh (min ((a.hi+d.hi)/2) ((b.hi+c.hi)/2)) = zh
  have hl : (zl:ℝ) ≤ I.z := by
    rw [← hzlo]; push_cast; simp only [max_le_iff]; exact ⟨hzl,by linarith,by linarith⟩
  have hu : I.z ≤ (zh:ℝ) := by
    rw [← hzhi]; push_cast; simp only [le_min_iff]; exact ⟨hzh,by linarith,by linarith⟩
  let xl := max f.xl (max ((c.lo-b.hi)/2) (max (c.lo-zh) (zl-b.hi)))
  let yl := max f.yl (max ((d.lo-a.hi)/2) (max (d.lo-zh) (max (zl-a.hi) xl)))
  let L := max f.L (max (f.n+zl-0.002) (f.n+1/2+yl))
  let U := min f.U (min (f.n+zh) (f.n+0.854-yl))
  let yh := min f.yh (min ((d.hi-a.lo)/2) (min (d.hi-zl) (min (zh-a.lo) (0.854-L+f.n))))
  let xh := min f.xh (min ((c.hi-b.lo)/2) (min (c.hi-zl) (min (zh-b.lo) yh)))
  have hx₁ : (xl:ℝ) ≤ I.x := by
    unfold xl; push_cast; simp only [max_le_iff]
    exact ⟨hxl,by linarith,by linarith,by linarith⟩
  have hy₁ : (yl:ℝ) ≤ I.y := by
    unfold yl; push_cast; simp only [max_le_iff]
    exact ⟨hyl,by linarith,by linarith,by linarith,hx₁.trans h₁⟩
  have h₆ : (L:ℝ) ≤ R := by
    unfold L; norm_num; exact ⟨hL,by linarith,by linarith⟩
  have h₇ : R ≤ (U:ℝ) := by
    unfold U; norm_num; exact ⟨hU,by linarith,by linarith⟩
  have hy₂ : I.y ≤ (yh:ℝ) := by
    unfold yh; norm_num; exact ⟨hyh,by linarith,by linarith,by linarith,by linarith⟩
  have hx₂ : I.x ≤ (xh:ℝ) := by
    unfold xh; push_cast; simp only [le_min_iff]
    exact ⟨hxh,by linarith,by linarith,by linarith,h₁.trans hy₂⟩
  unfold reframe
  rw [hzlo,hzhi]
  exact ⟨hn,⟨h₆,h₇⟩,⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩,⟨hl,hu⟩⟩

def tighten (k : Quad) (S Y : ℚ) (f : Frame) : Frame :=
  reframe f (sideSpan f S Y k.a (-f.yh) f.xl) (sideSpan f S Y k.b (-f.xh) f.yl)
    (sideSpan f S Y k.c f.xl f.yl) (sideSpan f S Y k.d f.yl f.xl)

theorem tighten_sound (h : HasIndices I N k) (hr : 345 ≤ R) (hr' : R ≤ 460)
    (hs : 0.78 ≤ s) (hu : s ≤ (S:ℝ)) (ht : yTest S Y = true) (hf : Closed f I) :
    Closed (tighten k S Y f) I := by
  obtain ⟨hD,hC,hB,hA⟩ := I.constraints hr hr'
  have hx := I.x_pos
  have hxy := I.xy
  apply reframe_sound hf
  · exact side_closed hf hs hu ht hA h.bottom le_rfl (by linarith)
      (by rw [Rat.cast_neg]; linarith [hf.y.2]) hf.x.1
  · exact side_closed hf hs hu ht hB h.left (by linarith) (by linarith)
      (by rw [Rat.cast_neg]; linarith [hf.x.2]) hf.y.1
  · exact side_closed hf hs hu ht hC h.right (by linarith) hxy hf.x.1 hf.y.1
  · exact side_closed hf hs hu ht hD h.top (by linarith) le_rfl hf.y.1 hf.x.1

def narrow (N : ℕ) (k : Quad) (S Y : ℚ) (m : ℕ) : Frame :=
  (tighten k S Y)^[m] (Frame.root N)

theorem narrow_sound (h : HasIndices I N k) (hr : 345 ≤ R) (hr' : R ≤ 460)
    (hs : 0.78 ≤ s) (hu : s ≤ (S:ℝ)) (ht : yTest S Y = true) (m : ℕ) :
    Closed (narrow N k S Y m) I := by
  induction m with
  | zero => exact root_closed h
  | succ i ih =>
    unfold narrow
    rw [Function.iterate_succ_apply']
    exact tighten_sound h hr hr' hs hu ht ih


end
end GlobalOptimality.FourIndices.Arc
