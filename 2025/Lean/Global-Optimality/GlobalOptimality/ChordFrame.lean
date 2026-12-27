import GlobalOptimality.ChordGeometry

/-! # Coordinates of a short arc

Translate the large centre to a box around a half-integral point. The
variable z absorbs the quadratic terms in the centre coordinates. Both
the squared excess of a site and the determinant of two sight lines
are affine in x, y and z. All bounds below are rational. The upper
endpoint for z is open, including when it is an exact lattice jump.
-/

namespace GlobalOptimality.FourIndices.Arc
open FourDirections StraightRows
noncomputable section

structure Frame where
  n : ℚ
  L : ℚ
  U : ℚ
  xl : ℚ
  xh : ℚ
  yl : ℚ
  yh : ℚ
  zl : ℚ
  zh : ℚ

structure Fits (f : Frame) {R s : ℝ} (I : Indices R s) : Prop where
  n_eq : I.n = f.n
  radius : (f.L:ℝ) ≤ R ∧ R ≤ (f.U:ℝ)
  x : (f.xl:ℝ) ≤ I.x ∧ I.x ≤ (f.xh:ℝ)
  y : (f.yl:ℝ) ≤ I.y ∧ I.y ≤ (f.yh:ℝ)
  z : (f.zl:ℝ) ≤ I.z ∧ I.z < (f.zh:ℝ)

def Frame.valid (f : Frame) : Bool := decide (0 < f.n ∧ 0 < f.L)

structure Site where
  i : ℤ
  j : ℤ
  lo : ℚ
  hi : ℚ
  small : ℚ
  middle : ℚ

def Site.a (p : Site) (f : Frame) : ℚ := f.n+p.i
def Site.b (p : Site) (f : Frame) : ℚ := f.n+p.j
def Site.pt (p : Site) (f : Frame) := point (p.a f) (p.b f)
def Site.ray (p : Site) (f : Frame) (x y : ℝ) := p.pt f - point x y
def Site.base (p : Site) (f : Frame) := (p.a f)^2+(p.b f)^2-f.n^2

def minProd (p l u : ℚ) : ℚ := min (p*l) (p*u)
def maxProd (p l u : ℚ) : ℚ := max (p*l) (p*u)

def Site.bottom (p : Site) (f : Frame) : ℚ :=
  p.base f - 2*f.n*f.zh - 2*maxProd (p.a f) f.xl f.xh - 2*maxProd (p.b f) f.yl f.yh
def Site.top (p : Site) (f : Frame) : ℚ :=
  p.base f - 2*f.n*f.zl - 2*minProd (p.a f) f.xl f.xh - 2*minProd (p.b f) f.yl f.yh

def Site.valid (p : Site) (f : Frame) (neg : Bool) : Bool := decide (
  0 ≤ p.lo ∧ 0 ≤ p.hi ∧ p.hi ≤ 0.779 ∧
  p.lo*(2*f.U+p.lo) ≤ p.bottom f ∧ p.top f ≤ p.hi*(2*f.L+p.hi) ∧
  12 ≤ (if neg then f.yl - p.b f else p.b f - f.yh))

def orientation (neg : Bool) : ℝ := if neg then -1 else 1

def Site.localRay (p : Site) (f : Frame) (neg : Bool) (x y : ℝ) :=
  (orientation neg : ℂ) * p.ray f x y

theorem minProd_le {l u : ℚ} {x : ℝ} (h : (l:ℝ) ≤ x ∧ x ≤ (u:ℝ)) (p : ℚ) :
    (minProd p l u:ℝ) ≤ (p:ℝ)*x := by
  unfold minProd
  push_cast
  rcases le_total 0 (p:ℝ) with hp|hp
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hp)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hp)

theorem le_maxProd {l u : ℚ} {x : ℝ} (h : (l:ℝ) ≤ x ∧ x ≤ (u:ℝ)) (p : ℚ) :
    (p:ℝ)*x ≤ (maxProd p l u:ℝ) := by
  unfold maxProd
  push_cast
  rcases le_total 0 (p:ℝ) with hp|hp
  · exact (mul_le_mul_of_nonneg_left h.2 hp).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_left h.1 hp).trans (le_max_left _ _)

variable {R s : ℝ} {I : Indices R s} {f : Frame} {p q : Site} {neg : Bool}

theorem Site.grid (h : Fits f I) (p : Site) : OnGrid I.n (p.pt f) := by
  refine ⟨⟨p.i,?_⟩,⟨p.j,?_⟩⟩ <;> simp [Site.pt,point,Site.a,Site.b,h.n_eq]

theorem orientation_sq (neg : Bool) : (orientation neg)^2 = 1 := by
  cases neg <;> norm_num [orientation]

@[simp] theorem Site.norm_local (p : Site) (f : Frame) (neg : Bool) (x y : ℝ) :
    ‖p.localRay f neg x y‖ = ‖p.ray f x y‖ := by
  cases neg <;> simp [Site.localRay,orientation]

structure Enclosure (p : Site) (R : ℝ) (w : ℂ) : Prop where
  exterior : R < ‖w‖
  lower : R+(p.lo:ℝ) ≤ ‖w‖
  upper : ‖w‖ ≤ R+(p.hi:ℝ)
  above : 12 ≤ w.im

theorem Site.enclosure (h : Fits f I) (hf : f.valid = true) (hp : p.valid f neg = true) :
    Enclosure p R (p.localRay f neg I.x I.y) := by
  obtain ⟨hn,hL⟩ := of_decide_eq_true hf
  obtain ⟨hl,hh,_,hl',hh',hy⟩ := of_decide_eq_true hp
  have hn' : (0:ℝ) < f.n := by exact_mod_cast hn
  have hL' : (0:ℝ) < f.L := by exact_mod_cast hL
  have hR := hL'.trans_le h.radius.1
  have h₁ : (0:ℝ) ≤ p.lo := by exact_mod_cast hl
  have h₂ : (0:ℝ) ≤ p.hi := by exact_mod_cast hh
  have h₃ : (p.lo:ℝ)*(2*(f.U:ℝ)+p.lo) ≤ (p.bottom f:ℝ) := by exact_mod_cast hl'
  have h₄ : (p.top f:ℝ) ≤ (p.hi:ℝ)*(2*(f.L:ℝ)+p.hi) := by exact_mod_cast hh'
  have he : ‖p.localRay f neg I.x I.y‖^2 - R^2 =
      (p.base f:ℝ) - 2*(f.n:ℝ)*I.z - 2*(p.a f:ℝ)*I.x - 2*(p.b f:ℝ)*I.y := by
    rw [Site.norm_local,Site.ray,← dist_eq_norm,dist_sq_coordinates]
    simp only [pt,point,base]
    push_cast
    have hz := I.z_eq
    rw [h.n_eq] at hz
    linarith only [hz]
  unfold bottom at h₃
  unfold top at h₄
  push_cast at h₃ h₄
  have hlt : (R+(p.lo:ℝ))^2 < ‖p.localRay f neg I.x I.y‖^2 := by
    linarith only [h₃,he,mul_le_mul_of_nonneg_left h.radius.2 h₁,
      mul_lt_mul_of_pos_left h.z.2 hn',le_maxProd h.x (p.a f),le_maxProd h.y (p.b f)]
  have hlt' := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  refine ⟨(le_add_of_nonneg_right h₁).trans_lt hlt',hlt'.le,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₄,he,mul_le_mul_of_nonneg_left h.radius.1 h₂,
      mul_le_mul_of_nonneg_left h.z.1 hn'.le,minProd_le h.x (p.a f),minProd_le h.y (p.b f)]
  · cases neg <;> simp [localRay,orientation,ray,pt,point] at hy ⊢
    · have : (12:ℝ) ≤ (p.b f:ℝ)-f.yh := by exact_mod_cast hy
      linarith only [this,h.y.2]
    · have : (12:ℝ) ≤ (f.yl:ℝ)-p.b f := by exact_mod_cast hy
      linarith only [this,h.y.1]

def distanceSq (p q : Site) (f : Frame) : ℚ :=
  (p.a f-q.a f)^2 + (p.b f-q.b f)^2

def detFloor (p q : Site) (f : Frame) : ℚ :=
  p.b f*q.a f - p.a f*q.b f +
  minProd (q.b f - p.b f) f.xl f.xh + minProd (p.a f - q.a f) f.yl f.yh

theorem span_sq (p q : Site) (f : Frame) (neg : Bool) (x y : ℝ) :
    dist (p.localRay f neg x y) (q.localRay f neg x y)^2 = (distanceSq p q f:ℝ) := by
  unfold Site.localRay
  rw [dist_eq_norm,← mul_sub,norm_mul,mul_pow,Complex.norm_real, Real.norm_eq_abs,
    sq_abs,orientation_sq,one_mul,← dist_eq_norm,Site.ray,Site.ray,dist_sub_right,
    dist_sq_coordinates]
  simp [distanceSq,Site.pt,point]

theorem order (h : Fits f I) (hdet : 0 ≤ detFloor p q f) (neg : Bool) :
    0 ≤ wedge (p.localRay f neg I.x I.y) (q.localRay f neg I.x I.y) := by
  have h₁ := minProd_le h.x (q.b f-p.b f)
  have h₂ := minProd_le h.y (p.a f-q.a f)
  have h₃ : (0:ℝ) ≤ (detFloor p q f:ℝ) := by exact_mod_cast hdet
  unfold detFloor at h₃
  push_cast at h₁ h₂ h₃
  cases neg <;> simp [Site.localRay,Site.ray,Site.pt,point,orientation,wedge] <;>
    linarith only [h₁,h₂,h₃]

end
end GlobalOptimality.FourIndices.Arc
