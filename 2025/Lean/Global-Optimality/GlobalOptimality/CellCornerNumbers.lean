import GlobalOptimality.CellDeductions
import GlobalOptimality.CellSegment

/-! # Endpoint bounds for a weighted unit-square test -/
namespace GlobalOptimality.Cells
open Real
noncomputable section
set_option maxHeartbeats 1000000

variable {m L R : ℕ} {r s : ℝ} {N D M : ℤ}

private theorem endvalues {d a : ℝ} (g : Gauge m L R r)
    (hc : cornerCheck N D M m L R = true) (hn : (0:ℝ) ≤ N)
    (hd : (m:ℝ)^2*d ≤ D) (ha : (m:ℝ)*a ≤ M) :
    d - N * (r^2+2*r*(707/1000)+1/2) + max 0 (2*a-N) * (√2*(707/1000)-1) < 0 ∧
    d - N * (r^2+2*r*1+1/2) + max 0 (2*a-N) * (√2*1-1) < 0 := by
  have hm : (0:ℝ) < m := by exact_mod_cast g.pos
  have hx : (m:ℝ)*max 0 (2*a-N) ≤ max 0 (2*(M:ℝ)-N*m) := by
    rw [mul_max_of_nonneg _ _ hm.le,mul_zero]
    exact max_le_max le_rfl (by linarith only [ha])
  have hu := mul_le_mul_of_nonneg_left hx hm.le
  have hv := mul_le_mul_of_nonneg_left g.square hn
  have hw := mul_le_mul_of_nonneg_right g.radius
    (show 0 ≤ (N:ℝ)*m*m by positivity)
  simp only [cornerCheck,decide_eq_true_eq] at hc
  have h₁ := Int.cast_lt (R := ℝ) |>.mpr hc.1
  have h₂ := Int.cast_lt (R := ℝ) |>.mpr hc.2
  push_cast at h₁ h₂
  have hs : √2 ≤ 141422/100000 := by
    rw [sqrt_le_iff]
    norm_num
  have hf := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (m:ℝ)^2*max 0 (2*a-N) from mul_nonneg (sq_nonneg _) (le_max_left _ _))
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg (m:ℝ))
    linarith only [h₁,hv,hw,hd,hf,mul_nonneg (sq_nonneg (m:ℝ)) (le_max_left 0 (2*a-N))]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (m:ℝ))
  linarith only [h₂,hv,hw,hd,hf,hu,mul_nonneg (sq_nonneg (m:ℝ)) (le_max_left 0 (2*a-N))]

def asComplex (x : Pt) : ℂ := ⟨x.1,x.2⟩

theorem complex_distance (x y : Pt) :
    dist (asComplex x) (asComplex y)^2 = sqdist x y := (xy_dist _ _).symm

def midpoint (x : ℤ) (u : Bool) : ℝ := x+sign u/2
def squareCenter (z : Lattice) (u v : Bool) : Pt := (midpoint z.1 u,midpoint z.2 v)

theorem middle_eq (hm : m%2 = 0) (x : ℤ) (u : Bool) :
    (m:ℝ)*midpoint x u = midIndex m x u := by
  have hp : (↑(m/2:ℕ):ℝ)*2 = m := by exact_mod_cast (show m/2*2=m by omega)
  cases u <;> simp only [midIndex,midpoint,sign,Bool.false_eq_true,ite_false,ite_true,Int.cast_add,
    Int.cast_mul,Int.cast_neg,Int.cast_natCast] <;> linarith only [hp]

def Plot.asTriple (t : Plot) : Fin 3 → ℂ := ![asComplex t.A,asComplex t.B,asComplex t.C]
def weights (a b c : ℕ) : Fin 3 → ℝ := ![↑a,↑b,↑c]

theorem weights_nonneg (a b c : ℕ) (i : Fin 3) : 0 ≤ weights a b c i := by
  fin_cases i <;> simp [weights]

variable {t : Plot} {f : Frame} {o : Pt} {i : Lattice} {mesh : MeshWords.Raster} {a b c : ℕ}

private theorem sum_dist (h : t.Fits f mesh)
    (hx : mesh.m*o.1 = i.1) (hy : mesh.m*o.2 = i.2) :
    (mesh.m:ℝ)^2*(∑ j, weights a b c j*dist (asComplex o) (t.asTriple j)^2) ≤
      ((a*(f.a.relativeTo i).squared+b*(f.b.relativeTo i).squared+c*(f.c.relativeTo i).squared:ℤ):ℝ) := by
  simp only [Fin.sum_univ_three,weights,Plot.asTriple,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,dist_comm (asComplex o),complex_distance]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (h.box.a.distance hx hy) (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left (h.box.b.distance hx hy) (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left (h.box.c.distance hx hy) (Nat.cast_nonneg (α := ℝ) c)]

private theorem sum_bound (h : t.Fits f mesh)
    (hx : mesh.m*o.1 = i.1) (hy : mesh.m*o.2 = i.2) :
    let z := ∑ j, weights a b c j • (asComplex o - t.asTriple j)
    (mesh.m:ℝ)*max |z.re| |z.im| ≤
      (((f.a.relativeTo i).times a).plus ((f.b.relativeTo i).times b) |>.plus
        ((f.c.relativeTo i).times c)).top := by
  have hh := ((((h.box.a.xyz i).times a).plus ((h.box.b.xyz i).times b)).plus
    ((h.box.c.xyz i).times c)).top
  rw [← hx,← hy] at hh
  simp only [Fin.sum_univ_three,weights,Plot.asTriple,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,asComplex,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) mesh.m)]
  refine le_trans ?_ hh
  have abs_of_flip (u v : ℝ) (he : mesh.m*u = -v) : (mesh.m:ℝ)*|u| ≤ |v| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) mesh.m),← abs_mul,he,abs_neg]
  apply max_le_max <;> apply abs_of_flip <;> ring

theorem squares_negative (h : t.Fits f mesh) (g : Gauge mesh.m L R r)
    (hx : mesh.m*o.1 = i.1) (hy : mesh.m*o.2 = i.2)
    (hl : 707/1000 ≤ s) (hu : s ≤ 1)
    (hc : squares (f.a.relativeTo i) (f.b.relativeTo i) (f.c.relativeTo i) a b c mesh.m L R = true) :
    cornerTest t.asTriple (weights a b c) (asComplex o) r s < 0 := by
  have he := endvalues g hc (by push_cast; positivity)
    (sum_dist (a := a) (b := b) (c := c) h hx hy)
    (sum_bound (a := a) (b := b) (c := c) h hx hy)
  have hn : ∑ j, weights a b c j = ((a+b+c:ℤ):ℝ) := by simp [Fin.sum_univ_three,weights]
  apply cornerTest_negative hl hu <;> simp only [cornerTest,hn]
  · exact he.1
  exact he.2

end
end GlobalOptimality.Cells
