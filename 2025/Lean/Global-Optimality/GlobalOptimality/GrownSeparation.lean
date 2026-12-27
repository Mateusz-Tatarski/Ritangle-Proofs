module

public import GlobalOptimality.ForcedTriple

@[expose] public section

namespace GlobalOptimality

noncomputable def grownRadius (r b h : ℝ) := Real.sqrt ((r+b)^2-(b+h)^2)

/-- A point between two centres splits its direction vector into parts
with lengths s and D-s and signed projection onto the centre line. -/
private theorem segment_point {c d : ℂ} {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ dist c d)
    (hD : 0 < dist c d) :
    ∃ p : ℂ, dist p c = s ∧ dist p d = dist c d-s ∧
      p-c = ((s/dist c d:ℝ):ℂ)*(d-c) ∧
      p-d = (((s/dist c d-1):ℝ):ℂ)*(d-c) := by
  let D := dist c d
  let k := s/D
  have hk : 0 ≤ k := div_nonneg hs hD.le
  have hk₁ : k ≤ 1 := (div_le_iff₀ hD).2 (by simpa using ht)
  have hkn : k*D=s := div_mul_cancel₀ _ hD.ne'
  let p := c+(k:ℂ)*(d-c)
  have hp : p-c=(k:ℂ)*(d-c) := by dsimp [p]; abel
  have hq : p-d=((k-1:ℝ):ℂ)*(d-c) := by
    dsimp [p]
    push_cast
    ring
  refine ⟨p,?_,?_,hp,hq⟩
  · rw [dist_eq_norm,hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hk,← dist_eq_norm,dist_comm d c]
    exact hkn
  · rw [dist_eq_norm,hq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith),← dist_eq_norm,dist_comm d c]
    change -(k-1)*D=D-s
    linarith [show -(k-1)*D = D-k*D by ring]

private theorem planeDot_mul_real (x y : ℂ) (k : ℝ) :
    planeDot x ((k:ℂ)*y) = k*planeDot x y := by
  simp [planeDot,Complex.mul_re,Complex.mul_im]
  ring

private theorem norm_sq_add_dot (x y : ℂ) :
    ‖x+y‖^2 = ‖x‖^2+‖y‖^2+2*planeDot x y := by
  simp only [← planeDot_norm_sq,planeDot,Complex.add_re,Complex.add_im]
  ring

/-- If the closed enlargements of a pair are disjoint, the pair can be
grown to the clearance radii from the report. The third disc covering
an intermediate point is shrunk toward that point. -/
theorem Arrangement.grown_separation (A : Arrangement) {d e : DiscAddress A}
    {b : ℝ} (hb : 0 < b) (hsmall : ∀ f : DiscAddress A, b ≤ f.size)
    (hsep : d.size+e.size+2*((707107:ℝ)/1000000) < dist d.position e.position)
    (hd : d.size+(707107:ℝ)/1000000 < grownRadius d.size b (707107/1000000))
    (he : e.size+(707107:ℝ)/1000000 < grownRadius e.size b (707107/1000000)) :
    grownRadius d.size b (707107/1000000)+grownRadius e.size b (707107/1000000) ≤
      dist d.position e.position := by
  let h := (707107:ℝ)/1000000
  let r := d.size
  let t := e.size
  let D := dist d.position e.position
  let R := grownRadius r b h
  let T := grownRadius t b h
  have hh : 0 < h := by norm_num [h]
  have hr : 0 < r := A.radius_pos d.index
  have ht : 0 < t := A.radius_pos e.index
  change R+T ≤ D
  change r+t+2*h < D at hsep
  change r+h < R at hd
  change t+h < T at he
  by_contra! hbad
  have hs : max (r+h) (D-T) < min R (D-(t+h)) := by
    apply lt_min
    · exact max_lt hd (by linarith)
    · exact max_lt (by linarith) (by linarith)
  let s := (max (r+h) (D-T)+ min R (D-(t+h)))/2
  have hs₁ : max (r+h) (D-T) < s := by dsimp [s]; linarith
  have hs₂ : s < min R (D-(t+h)) := by dsimp [s]; linarith
  have hsr := (le_max_left (r+h) (D-T)).trans_lt hs₁
  have hst := hs₂.trans_le (min_le_right R (D-(t+h)))
  have hsR := hs₂.trans_le (min_le_left R (D-(t+h)))
  have hsT : D-s < T := by linarith [(le_max_right (r+h) (D-T)).trans_lt hs₁]
  have hs₀ : 0 < s := by linarith
  have hsD : s < D := by linarith
  have hD : 0 < D := hs₀.trans hsD
  obtain ⟨p,hpd,hpe,hv,hw⟩ := segment_point (c := d.position) (d := e.position)
    hs₀.le hsD.le hD
  obtain ⟨i,j,k,hcov⟩ := A.rational_enlarged_cover p
  let f : DiscAddress A := ⟨i,j,k⟩
  change dist p f.position ≤ f.size+h at hcov
  have hfd : f ≠ d := by intro hfd; rw [hfd,hpd] at hcov; linarith
  have hfe : f ≠ e := by intro hfe; rw [hfe,hpe] at hcov; change D-s ≤ t+h at hcov; linarith
  obtain ⟨q,hq,hqp⟩ := shrink_toward f.position p hb.le (hsmall f) hh.le hcov
  have hqd := shrink_preserves_separation (DiscAddress.separation hfd) hq
    (show dist d.position d.position ≤ r-r by simp)
  have hqe := shrink_preserves_separation (DiscAddress.separation hfe) hq
    (show dist e.position e.position ≤ t-t by simp)
  have hqp' : ‖q-p‖ ≤ b+h := by rwa [← dist_eq_norm,dist_comm]
  have hqpSq := pow_le_pow_left₀ (norm_nonneg (q-p)) hqp' 2
  have hvdot : planeDot (q-p) (p-d.position) =
      (s/D)*planeDot (q-p) (e.position-d.position) := by
    rw [hv,planeDot_mul_real]
  have hwdot : planeDot (q-p) (p-e.position) =
      (s/D-1)*planeDot (q-p) (e.position-d.position) := by
    rw [hw,planeDot_mul_real]
  have hbound (u : ℂ) (hsum : b+r ≤ dist q u)
      (hpos : planeDot (q-p) (p-u) ≤ 0) (hn : dist p u = s) :
      (b+r)^2 ≤ (b+h)^2+s^2 := by
    have hh := norm_sq_add_dot (q-p) (p-u)
    rw [show q-p+(p-u) = q-u by abel,← dist_eq_norm q u,← dist_eq_norm p u,hn] at hh
    nlinarith [pow_le_pow_left₀ (show 0 ≤ b+r by positivity) hsum 2]
  by_cases hdot : planeDot (q-p) (e.position-d.position) ≤ 0
  · have hpos : planeDot (q-p) (p-d.position) ≤ 0 := by
      rw [hvdot]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdot
    have hh₁ := hbound d.position hqd hpos hpd
    have hs' : R^2 = (r+b)^2-(b+h)^2 := Real.sq_sqrt
      (Real.sqrt_pos.mp (show 0 < R by linarith)).le
    nlinarith only [hh₁, hs', pow_lt_pow_left₀ hsR hs₀.le (by decide : 2 ≠ 0)]
  · have hsD' : s/D ≤ 1 := (div_le_iff₀ hD).2 (by simpa using hsD.le)
    have hpos : planeDot (q-p) (p-e.position) ≤ 0 := by
      rw [hwdot]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsD') (le_of_lt (lt_of_not_ge hdot))
    have hh₁ := norm_sq_add_dot (q-p) (p-e.position)
    rw [show q-p+(p-e.position) = q-e.position by abel,← dist_eq_norm q e.position,
      ← dist_eq_norm p e.position,hpe] at hh₁
    have hs' : T^2 = (t+b)^2-(b+h)^2 := Real.sq_sqrt
      (Real.sqrt_pos.mp (show 0 < T by linarith)).le
    change dist q e.position ^ 2 = ‖q-p‖^2+(D-s)^2+2*planeDot (q-p) (p-e.position) at hh₁
    nlinarith only [hh₁, hpos, hqpSq, hs',
      pow_le_pow_left₀ (show 0 ≤ b+t by positivity) hqe 2,
      pow_lt_pow_left₀ hsT (sub_nonneg.mpr hsD.le) (by decide : 2 ≠ 0)]

end GlobalOptimality

end
