module

public import GlobalOptimality.ArcBin
public import GlobalOptimality.ArcGeometry

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real

noncomputable section

theorem ceilDiv_ge {a d : ℕ} (hd : 0 < d) :
    (a:ℝ) ≤ ceilDiv a d * (d:ℝ) := by
  have h := Nat.lt_div_mul_add (a := a+d-1) hd
  unfold ceilDiv
  exact_mod_cast (show a ≤ (a+d-1)/d*d by omega)

theorem radiusScale_bounds (i : ℕ) :
    (radiusScale i:ℝ) ≤ 10^6*√(1+((i:ℝ)/256)^2) ∧
    10^6*√(1+((i:ℝ)/256)^2) < (radiusScale i:ℝ)+1 := by
  let n := (256^2+i^2)*10^12
  have h1 : 256*radiusScale i ≤ Nat.sqrt n := Nat.mul_div_le _ _
  have h2 : Nat.sqrt n < 256*(radiusScale i+1) := Nat.lt_mul_div_succ _ (by decide)
  have h3 : (256*radiusScale i)^2 ≤ n := Nat.le_sqrt'.mp h1
  have h4 : n < (256*(radiusScale i+1))^2 := Nat.sqrt_lt'.mp h2
  have hs : (√(1+((i:ℝ)/256)^2))^2 = 1+((i:ℝ)/256)^2 := Real.sq_sqrt (by positivity)
  have h3' := Nat.cast_le (α := ℝ) |>.mpr h3
  have h4' := Nat.cast_lt (α := ℝ) |>.mpr h4
  unfold n at h3' h4'
  push_cast at h3' h4'
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, hs]
    linarith
  · rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, hs]
    linarith

theorem slope_bounds {i : ℕ} {v : ℝ} (h0 : i/256 ≤ v) (h1 : v ≤ (i+1:ℝ)/256) :
    0 < radiusScale i ∧ (radiusScale i:ℝ) ≤ 10^6*√(1+v^2) ∧
    10^6*√(1+v^2) ≤ (radiusScale (i+1):ℝ)+1 := by
  have h2 : 0 ≤ v := le_trans (by positivity) h0
  have h3 : 1 ≤ √(1+((i:ℝ)/256)^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  refine ⟨?_, (radiusScale_bounds i).1.trans ?_, ?_⟩
  · have h := (radiusScale_bounds i).2
    exact Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  · gcongr
  · apply le_trans _ (radiusScale_bounds (i+1)).2.le
    push_cast
    gcongr

theorem intercept_bounds {i j : ℕ} {v b : ℝ} (x : ℤ)
    (hv : i/256 ≤ v) (hv' : v ≤ (i+1:ℝ)/256)
    (hb : j/64 ≤ b) (hb' : b ≤ (j+1:ℝ)/64) :
    ((j:ℤ)*4+x*i+min 0 x:ℤ) ≤ 256*(b+x*v) ∧
    256*(b+x*v) ≤ (((j:ℤ)+1)*4+x*i+max 0 x:ℤ) := by
  push_cast
  rcases le_total 0 (x:ℝ) with h|h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hv h, mul_le_mul_of_nonneg_left hv' h]
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith [mul_le_mul_of_nonpos_left hv h, mul_le_mul_of_nonpos_left hv' h]

/-- Enclosing the normal coordinate in millionths by integer division. -/
theorem normal_bounds {q Q : ℕ} {l h y : ℤ} {d e : ℝ}
    (hq : 0 < q) (hd : 0 < d) (hql : (q:ℝ) ≤ 10^6*d) (hqU : 10^6*d ≤ Q)
    (hl : (l:ℝ) ≤ 256*e) (hh : 256*e ≤ (h:ℝ)) (hy : h < 256*y) :
    let z : ℕ := (256*y-h).toNat*10^12/(256*Q)
    let Z := ceilDiv ((256*y-l).toNat*10^12) (256*q)
    (z:ℝ) ≤ 10^6*((y-e)/d) ∧ 10^6*((y-e)/d) ≤ Z := by
  have h1 : (h:ℝ) < 256*y := by exact_mod_cast hy
  have h2 : l ≤ 256*y := by exact_mod_cast (show (l:ℝ) ≤ 256*y by linarith)
  have h3 : (y:ℝ)-e > 0 := by linarith
  have h4 := Nat.div_mul_le_self ((256*y-h).toNat*10^12) (256*Q)
  have h5 := ceilDiv_ge (a := (256*y-l).toNat*10^12) (d := 256*q) (by positivity)
  have h6 := Nat.cast_le (α := ℝ) |>.mpr h4
  have h7 : ((256*y-h).toNat:ℝ) = 256*y-h := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hy.le)
  have h8 : ((256*y-l).toNat:ℝ) = 256*y-l := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h2)
  push_cast at h6 h5
  rw [h7] at h6
  rw [h8] at h5
  dsimp only
  rw [← mul_div_assoc, le_div_iff₀ hd, div_le_iff₀ hd]
  norm_num only [show (10:ℕ)^12 = 1000000000000 by decide] at h6 h5 ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hqU
      (Nat.cast_nonneg (α := ℝ) ((256*y-h).toNat*10^12/(256*Q)))]
  · nlinarith [mul_le_mul_of_nonneg_left hql
      (Nat.cast_nonneg (α := ℝ) (ceilDiv ((256*y-l).toNat*10^12) (256*q)))]

theorem tangent_bounds {i q Q z Z : ℕ} {x : ℤ} {d u v : ℝ}
    (hql : (q:ℝ) ≤ 10^6*d) (hqU : 10^6*d ≤ Q)
    (hz : (z:ℝ) ≤ 10^6*u) (hZ : 10^6*u ≤ Z)
    (hv : i/256 ≤ v) (hv' : v ≤ (i+1:ℝ)/256) :
    let t := min (x*q) (x*Q) + (i*z/256:ℕ)
    let T := max (x*q) (x*Q) + ceilDiv ((i+1)*Z) 256
    (t:ℝ) ≤ 10^6*(x*d+v*u) ∧ 10^6*(x*d+v*u) ≤ T := by
  have hu : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) z]
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hv1 : (i:ℝ) ≤ 256*v := by linarith
  have hv2 : 256*v ≤ i+1 := by linarith
  have ht1 : (i*z/256:ℕ) ≤ (10^6:ℝ)*v*u := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self (i*z) 256)
    push_cast at h
    nlinarith [mul_le_mul hv1 hz (Nat.cast_nonneg _) (show 0 ≤ 256*v by positivity)]
  have ht2 : (10^6:ℝ)*v*u ≤ ceilDiv ((i+1)*Z) 256 := by
    have h := ceilDiv_ge (a := (i+1)*Z) (d := 256) (by decide)
    push_cast at h
    nlinarith [mul_le_mul hv2 hZ (by positivity) (show 0 ≤ (i:ℝ)+1 by positivity)]
  dsimp only
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_min, Int.cast_max, Int.cast_mul]
  rcases le_total 0 (x:ℝ) with hx|hx
  · constructor
    · nlinarith [min_le_left ((x:ℝ)*q) (x*Q), mul_le_mul_of_nonneg_left hql hx]
    · nlinarith [le_max_right ((x:ℝ)*q) (x*Q), mul_le_mul_of_nonneg_left hqU hx]
  · constructor
    · nlinarith [min_le_right ((x:ℝ)*q) (x*Q), mul_le_mul_of_nonpos_left hqU hx]
    · nlinarith [le_max_left ((x:ℝ)*q) (x*Q), mul_le_mul_of_nonpos_left hql hx]


theorem height_bounds (band : Band) {t T : ℤ} {Z : ℕ} {a z : ℝ}
    (ht : (t:ℝ) ≤ 10^6*a) (hT : 10^6*a ≤ T) (hz : 10^6*z ≤ Z) :
    let d := max t.natAbs T.natAbs + 708000
    let u := Z + ceilDiv (d*d) (2*band.A*10^6)
    10^6*(|a|+0.708) ≤ d ∧ 10^6*(z+(|a|+0.708)^2/(2*band.A)) ≤ u := by
  let d := max t.natAbs T.natAbs + 708000
  have hd : 10^6*(|a|+0.708) ≤ d := by
    have ht' : (t.natAbs:ℝ) = |(t:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hT' : (T.natAbs:ℝ) = |(T:ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    unfold d
    push_cast
    rw [ht', hT']
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
      linarith [le_max_right |(t:ℝ)| |(T:ℝ)|, le_abs_self (T:ℝ)]
    · rw [abs_of_nonpos h]
      linarith [le_max_left |(t:ℝ)| |(T:ℝ)|, neg_le_abs (t:ℝ)]
  have hA : 0 < (band.A:ℝ) := by linarith [band.lower_radius]
  have hA' := Nat.cast_pos (α := ℝ) |>.mp hA
  have h1 := ceilDiv_ge (a := d*d) (d := 2*band.A*10^6) (by positivity)
  have h2 := pow_le_pow_left₀ (show 0 ≤ 10^6*(|a|+0.708) by positivity) hd 2
  have h3 : 10^6*((|a|+0.708)^2/(2*band.A)) ≤ ceilDiv (d*d) (2*band.A*10^6) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast at h1
    nlinarith
  dsimp only
  refine ⟨hd, ?_⟩
  push_cast
  linarith

theorem deviation_bounds (band : Band) {u : ℕ} {U : ℝ}
    (_hU : 0 ≤ U) (hu : 10^6*U ≤ u) (hu' : u ≤ 970000) :
    10^6*(deviation U + band.slack) ≤ Nat.sqrt (u*(6030000-u))+1+band.slackMicro := by
  have h1 : (u:ℝ) ≤ 970000 := by exact_mod_cast hu'
  have h2 : U ≤ (u:ℝ)/10^6 := by linarith
  have h3 := deviation_mono h2 (show (u:ℝ)/10^6 ≤ 0.97 by linarith)
  have h4 : 10^6*deviation ((u:ℝ)/10^6) ≤ (Nat.sqrt (u*(6030000-u)):ℝ)+1 := by
    have h := Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt (u*(6030000-u))))
    have h' := Nat.cast_lt (α := ℝ) |>.mpr h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h'
    unfold deviation
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt]
    · linarith
    · exact mul_nonneg (by positivity) (by linarith)
  unfold Band.slack
  linarith

theorem tick_enclosure {t T : ℤ} {a j : ℕ} (hj : j < 700)
    (hl : (t:ℝ)-a ≤ 10^6*tickCoord j)
    (hh : 10^6*tickCoord j ≤ (T:ℝ)+a) :
    ceilDiv (t-a+17500000).toNat 50000 ≤ j ∧ j ≤ (T+a+17500000).toNat/50000 := by
  unfold tickCoord at hl hh
  have h1 : t-a+17500000 ≤ 50000*(j:ℤ) := by
    exact_mod_cast (show (t:ℝ)-a+17500000 ≤ 50000*j by linarith)
  have h2 : (j:ℤ)*50000 ≤ T+a+17500000 := by
    exact_mod_cast (show (j:ℝ)*50000 ≤ (T:ℝ)+a+17500000 by linarith)
  constructor
  · unfold ceilDiv
    omega
  · omega

/-- Selection and enclosure for one lattice site. The final hypothesis
describes a rounded owner displacement in the local tangent frame. -/
theorem testInterval_sound (band : Band) {i q Q : ℕ} {x y l h : ℤ} {p : TickInterval}
    {v e : ℝ} (hq : 0 < q)
    (hql : (q:ℝ) ≤ 10^6*√(1+v^2)) (hqU : 10^6*√(1+v^2) ≤ Q)
    (hv : i/256 ≤ v) (hv' : v ≤ (i+1:ℝ)/256)
    (hl : (l:ℝ) ≤ 256*e) (hh : 256*e ≤ (h:ℝ)) (hy : h < 256*y)
    (htest : testInterval band i q Q x y l h = some p) :
    let z := (y-e)/√(1+v^2)
    let t := x*√(1+v^2)+v*z
    let U := z+(|t|+0.708)^2/(2*band.A)
    0 < z ∧ |t|+0.708 < band.ell ∧ U ≤ 0.97 ∧
    ∀ j < 700, t-deviation U-band.slack ≤ tickCoord j →
      tickCoord j ≤ t+deviation U+band.slack → p.1 ≤ j ∧ j ≤ p.2 := by
  have hd : 0 < √(1+v^2) := by positivity
  obtain ⟨hz,hZ⟩ := normal_bounds hq hd hql hqU hl hh hy
  obtain ⟨ht,hT⟩ := tangent_bounds (x := x) hql hqU hz hZ hv hv'
  obtain ⟨hD,hU⟩ := height_bounds band ht hT hZ
  unfold testInterval at htest
  dsimp only at htest
  split at htest
  · contradiction
  rename_i h0
  split at htest
  · contradiction
  rename_i h1
  split at htest
  · contradiction
  rename_i h2
  injection htest with he
  subst p
  have hz' : 0 < (y-e)/√(1+v^2) := by
    have h' := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (not_or.mp h0).1)
    linarith
  have hD' := Nat.cast_lt (α := ℝ) |>.mpr (lt_of_not_ge h1)
  have hU' := Nat.cast_le (α := ℝ) |>.mpr (le_of_not_gt h2)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hD'
  simp only [Nat.cast_ofNat] at hU'
  have hA : 0 < (band.A:ℝ) := by linarith [band.lower_radius]
  have h3 := deviation_bounds band (by positivity) hU (le_of_not_gt h2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hD hU hD' hU'
  dsimp only
  refine ⟨hz', by linarith, by linarith, ?_⟩
  intro j hj hL hH
  apply tick_enclosure hj
  · push_cast only [Nat.cast_add, Nat.cast_one]; linarith
  · push_cast only [Nat.cast_add, Nat.cast_one]; linarith

end
end GlobalOptimality.MovingArc
