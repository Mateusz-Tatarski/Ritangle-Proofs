import Solution.Graph

/-! Stride optimisation, feasibility, and a symmetric expression for the time. -/
namespace Ritangle2022.Proof

noncomputable section

theorem max_on_circle (x y t : ℝ) (h : x^2 + y^2 = 1) :
    x * Real.cos t + y * Real.sin t ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t - x), sq_nonneg (Real.sin t - y)]

theorem optimal_speed (g x y v : ℝ) (h : x^2 + y^2 = 1) (hp : 0 < y)
    (hg : g * y = x) (hv : v * y = 2 * (x + 1)) :
    IsGreatest (Set.range (mapSpeed g)) v := by
  constructor
  · refine ⟨Real.arccos x / 2,?_⟩
    have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
    unfold mapSpeed
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cos_arccos hx.1 hx.2,
      Real.sin_arccos, show 1-x^2 = y^2 by linarith, Real.sqrt_sq hp.le]
    apply mul_right_cancel₀ hp.ne'
    rw [hv]
    calc
      _ = 2 * (g*y + g*y*x + y^2) := by ring
      _ = _ := by rw [hg]; nlinarith
  · rintro _ ⟨t,rfl⟩
    apply le_of_mul_le_mul_right _ hp
    unfold mapSpeed
    rw [hv]
    calc
      _ = 2 * (g*y + g*y * Real.cos (2*t) + y * Real.sin (2*t)) := by ring
      _ ≤ _ := by rw [hg]; linarith [max_on_circle x y (2*t) h]

def speeds : Speeds where
  grade := 3/4
  flat := 2
  uphill := 1
  downhill := 4
  positive := by norm_num
  flatMax := optimal_speed 0 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  uphillMax := optimal_speed (-(3/4)) (-(3/5)) (4/5) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  downhillMax := optimal_speed (3/4) (3/5) (4/5) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ratio := by norm_num

theorem cast_dist_sq (x y : ℕ) : (Nat.dist x y : ℝ)^2 = ((x : ℝ) - y)^2 := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

theorem distance_eq (p q : Point) : distance p q = Real.sqrt (d2 p q : ℝ) := by
  unfold distance d2
  simp only [Nat.cast_add, Nat.cast_pow, cast_dist_sq]

theorem allowed_iff (a b : Peak) : Allowed speeds a.stop b.stop ↔ canRun a b = true := by
  simp only [Allowed, Peak.stop, speeds, canRun, decide_eq_true_eq, distance_eq]
  have h : 0 ≤ (3:ℝ)/4 * Real.sqrt (d2 a.point b.point : ℝ) := by positivity
  rw [← sq_le_sq₀ (abs_nonneg _) h, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  have hcast : Nat.dist a.c b.c ^ 2 ≤ 16 * d2 a.point b.point ↔
      (Nat.dist a.c b.c : ℝ)^2 ≤ 16 * (d2 a.point b.point : ℝ) := by norm_cast
  rw [hcast, cast_dist_sq]
  constructor <;> intro h' <;> linarith

/-- Multiply by 125/4 to convert the symmetric cost to seconds. -/
def value (k : Key) : ℝ := 16*Real.sqrt (k.1 : ℝ) + min (4*Real.sqrt (k.1 : ℝ)) (k.2 : ℝ)

theorem leg_eq (a b : Peak) :
    legSeconds speeds a.stop b.stop =
      125/4 * value (raw a b) + 375/4 * ((b.c : ℝ) - a.c) := by
  simp only [legSeconds, saddle, speeds, Peak.stop, value, raw, distance_eq, Nat.cast_add]
  rcases le_total (4*Real.sqrt (d2 a.point b.point : ℝ)) ((a.c : ℝ) + b.c) with h|h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

end
end Ritangle2022.Proof
