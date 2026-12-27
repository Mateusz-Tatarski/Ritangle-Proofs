import GlobalOptimality.ColumnCounting
import GlobalOptimality.ColumnBounds

/-! # Owners of the first exterior sites -/

namespace GlobalOptimality.Columns
open Real Finset
open scoped Classical
noncomputable section
variable {A : Arrangement}

def Clear (C : Classes A) : Prop :=
  ∀ d e : DiscAddress A, d.size = C.R → e.size = C.R → d ≠ e →
    2*C.R+1 < dist d.position e.position

theorem clear (C : Classes A)
    (h : (58 ≤ C.R ∧ 1 ≤ C.s) ∨ (49 ≤ C.R ∧ 1.25 ≤ C.s)) : Clear C := by
  obtain ⟨a,b,ha,hb,ht,hg⟩ : ∃ a b : ℚ, (a:ℝ) ≤ C.R ∧ (b:ℝ) ≤ C.s ∧
      forbiddenTriple (707107/1000000) a a b = true ∧
      C.R + 707107/1000000 < grownRadius C.R b (707107/1000000) := by
    rcases h with ⟨hr,hs⟩|⟨hr,hs⟩
    · refine ⟨58,1,by norm_num; exact hr,by norm_num; exact hs,by decide +kernel,?_⟩
      unfold grownRadius
      norm_num
      apply lt_sqrt_of_sq_lt
      linarith
    · refine ⟨49,1.25,by norm_num; exact hr,by norm_num at hs ⊢; exact hs,by decide +kernel,?_⟩
      unfold grownRadius
      norm_num
      apply lt_sqrt_of_sq_lt
      linarith
  intro d e hd he hne
  have h₁ := forbiddenTriple_sound ht
  have hb' : 0 < (b:ℝ) := h₁.1.trans h₁.2.2.2.1
  have hsep := A.enlarged_separation_of_forbidden_third hne fun f hfd hfe => by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      A.no_triple_of_forbidden hne hfe.symm hfd ht (ha.trans_eq hd.symm)
        (ha.trans_eq he.symm) (hb.trans (C.radius_min f))
  have hh := A.grown_separation hb' (fun f => hb.trans (C.radius_min f)) hsep
    (hd.symm ▸ hg) (he.symm ▸ hg)
  rw [hd,he] at hh
  linarith

def offset (d e : DiscAddress A) : ℂ := e.position-d.position

def largeSet (C : Classes A) (d : DiscAddress A) :=
  (A.finite_positions_in_closedBall d.position (2*C.R+1)).toFinset.filter
    (fun e => e.size = C.R ∧ e ≠ d)

def smallSet (C : Classes A) (d : DiscAddress A) :=
  C.owners d (C.R+C.s+1)

def sm (C : Classes A) (d : DiscAddress A) (oct : Bool) :=
  part oct (offset d) (smallSet C d)

def lg (C : Classes A) (d : DiscAddress A) :=
  part false (offset d) (largeSet C d)

/-- Two different sources of a bound on the length of a run. -/
def LengthCap (a : ℝ) (m : ℕ) : Prop :=
  2*a < m ∨ (1 ≤ a ∧ 8*a-4 < (m:ℝ)^2)

private theorem run_diam {R a : ℝ} {x y c : ℂ} {m : ℕ}
    (hp : 0 < R) (_ha : 0 < a) (hm : LengthCap a m)
    (hx : ‖x‖ ≤ R+1) (hy : ‖y‖ ≤ R+1)
    (hc : R+a ≤ ‖c‖) (hu : dist x c ≤ a) (hv : dist y c ≤ a) :
    dist x y < m := by
  rcases hm with h | ⟨h₁,h₂⟩
  · linarith [dist_triangle x c y,dist_comm c y]
  let z := point ((x.re+y.re)/2) ((x.im+y.im)/2)
  have h₃ : dist z c^2 + dist x y^2/4 ≤ a^2 := endpoint_midpoint_sq hu hv
  rw [← dist_zero_right] at hx hy hc
  have h₄ : dist z 0^2 + dist x y^2/4 ≤ (R+1)^2 := endpoint_midpoint_sq hx hy
  have h₅ : dist z 0 ≤ R+1 := le_of_sq_le_sq
    (by linarith only [h₄,sq_nonneg (dist x y)]) (by positivity)
  have h₆ : a-1 ≤ dist z c := by
    linarith [dist_triangle c z 0,dist_comm z c]
  by_contra! hh
  have h₇ := pow_le_pow_left₀ (show 0 ≤ a-1 by linarith) h₆ 2
  linarith only [h₂,h₃,h₇,pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2]

def Margins (R s lo hi : ℝ) (oct : Bool) : Prop :=
  -hi ≤ lo ∧ lo ≤ hi ∧ hi ≤ 0.68 ∧
    (oct = true → s < lo*R) ∧ 2*s^2 < ((0.733-hi)*R)^2

private theorem cone_of_near {x z : ℂ} {s : ℝ} {oct : Bool}
    (hs : 0 ≤ s) (h : dist x z ≤ s) (hx : oct = true → s < x.re)
    (hp : |x.re| < x.im) (hm : 2*s^2 < (x.im-|x.re|)^2) : cone oct z := by
  have h₁ := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_sq_coordinates] at h₁
  have h₂ : x.re-z.re ≤ s :=
    le_of_sq_le_sq (by linarith [sq_nonneg (x.im-z.im)]) hs
  have h₃ : (x.re-z.re)^2+(x.im-z.im)^2 < (x.im-|x.re|)^2/2 := by linarith
  have h₄ : z.re-x.re+(x.im-z.im) < x.im-|x.re| := by
    by_contra! he
    linarith only [h₃,pow_le_pow_left₀ (sub_nonneg.mpr hp.le) he 2,
      sq_nonneg (z.re-x.re-(x.im-z.im))]
  have h₅ : x.re-z.re+(x.im-z.im) < x.im-|x.re| := by
    by_contra! he
    linarith only [h₃,pow_le_pow_left₀ (sub_nonneg.mpr hp.le) he 2,
      sq_nonneg (x.re-z.re-(x.im-z.im))]
  exact ⟨fun ho => by linarith [hx ho],by linarith [le_abs_self x.re],
    by linarith [neg_le_abs x.re]⟩

structure Selection (C : Classes A) (d : DiscAddress A) (lo hi : ℝ) (v : Direction) (n : ℕ)
    extends Strip C.R lo hi (frame v d.position) n where
  owner : ℕ → DiscAddress A
  cov : ∀ i, dist (site i) (frame v (offset d (owner i))) ≤ (owner i).size
  other : ∀ i < n, owner i ≠ d

theorem select (C : Classes A) (d : DiscAddress A) (hd : d.size = C.R)
    {lo hi : ℝ} {oct : Bool} (hm : Margins C.R C.s lo hi oct)
    (hR : 49 ≤ C.R) (v : Direction) : ∃ n, Nonempty (Selection C d lo hi v n) := by
  obtain ⟨hl,hle,hr,_⟩ := hm
  obtain ⟨n,⟨r⟩⟩ := strip_exists hR (by linarith : -0.68 ≤ lo) hr hle (frame v d.position)
  have hcover (i : ℕ) : ∃ e : DiscAddress A,
      dist (r.site i) (frame v (e.position-d.position)) ≤ e.size := by
    obtain ⟨a,b,he⟩ := r.lattice i
    obtain ⟨u,w,huw⟩ := grid_frame v a b
    obtain ⟨e,hcov⟩ := A.covered_by_address u w
    refine ⟨e,?_⟩
    rw [he,← huw,frame_sub,dist_sub_right,frame_dist]
    exact hcov
  choose e hc using hcover
  refine ⟨n,⟨⟨r,e,hc,?_⟩⟩⟩
  intro i hi he
  have h := hc i
  rw [he,sub_self,dist_eq_norm] at h
  have h₁ : frame v 0 = 0 := by
    rcases v with ⟨a,b,c⟩
    cases a <;> apply Complex.ext <;> simp [frame,point]
  rw [h₁,sub_zero,hd] at h
  exact (r.exterior i hi).not_ge h

namespace Selection
variable {C : Classes A} {d : DiscAddress A} {lo hi : ℝ} {v : Direction} {n : ℕ}
    (S : Selection C d lo hi v n)

def pos (i : ℕ) := frame v (offset d (S.owner i))

theorem pos_norm (i : ℕ) : ‖S.pos i‖ = dist (S.owner i).position d.position := by
  rw [pos,frame_norm,offset,dist_eq_norm]

theorem sep (hd : d.size = C.R) {i : ℕ} (hi : i < n) :
    C.R+(S.owner i).size ≤ ‖S.pos i‖ := by
  rw [S.pos_norm,add_comm,← hd]
  exact DiscAddress.separation (S.other _ hi)

theorem near {i : ℕ} (hi : i < n) :
    ‖S.pos i‖ ≤ C.R+(S.owner i).size+1 := by
  have h := norm_le_insert' (S.pos i) (S.site i)
  rw [← dist_eq_norm,dist_comm] at h
  have hcov : dist (S.site i) (S.pos i) ≤ (S.owner i).size := S.cov i
  linarith [S.height _ hi]

theorem classes (hd : d.size = C.R) (hc : Clear C) {i : ℕ} (hi : i < n) :
    (S.owner i).size = C.s ∨ (S.owner i).size = C.r := by
  rcases C.all (S.owner i).index with h|h|h
  · exact .inl h
  · exact .inr h
  · have hb : (S.owner i).size = C.R := h
    have h₁ := S.near hi
    rw [S.pos_norm,hb] at h₁
    linarith [hc _ _ hb hd (S.other i hi)]

theorem sm_mem {oct : Bool} (hm : Margins C.R C.s lo hi oct) {i : ℕ} (hi₀ : i < n)
    (he : (S.owner i).size = C.s) : S.owner i ∈ sm C d oct v := by
  obtain ⟨hl,_,hr,ho,hs⟩ := hm
  have h₁ := S.near hi₀
  rw [S.pos_norm,he] at h₁
  refine mem_filter.mpr ⟨(C.mem_owners _ _ _).mpr ⟨he,h₁⟩,?_⟩
  have h₂ : |(S.site i).re| ≤ hi*C.R := by
    apply abs_le.mpr
    exact ⟨by linarith [S.left i hi₀,mul_le_mul_of_nonneg_right hl C.hR.le],S.right i hi₀⟩
  have h₃ : 0 < (0.733-hi)*C.R :=
    mul_pos (by linarith) C.hR
  have h₄ : (0.733-hi)*C.R ≤ (S.site i).im-|(S.site i).re| := by
    linarith [S.tall _ hi₀]
  exact cone_of_near C.hs.le ((S.cov i).trans_eq he)
    (fun ht => (ho ht).trans_le (S.left i hi₀)) (by linarith)
    (hs.trans_le (pow_le_pow_left₀ h₃.le h₄ 2))

theorem span_of (hd : d.size = C.R) {m i j : ℕ} (h : i < n) (h' : j < n)
    (heq : S.owner i = S.owner j) (hm : LengthCap (S.owner i).size m) : j < i+m := by
  have hcov := S.cov j
  rw [← heq] at hcov
  have ha : 0 < (S.owner i).size := A.radius_pos _
  have h₁ := run_diam C.hR ha hm (S.height _ h) (S.height _ h') (S.sep hd h) (S.cov i) hcov
  have h₂ : (j:ℝ) < (i:ℝ)+m := by linarith [S.toStrip.span i j]
  exact_mod_cast h₂

theorem small_span (hd : d.size = C.R) {m : ℕ} (hm : LengthCap C.s m) (oct : Bool) :
    Span n m S.owner (sm C d oct v) := by
  intro i j hi hj he he'
  have hs := ((C.mem_owners _ _ _).mp (mem_filter.mp he).1).1
  exact S.span_of hd hi hj he' (hs.symm ▸ hm)

theorem lg_mem (hd : d.size = C.R) (hR : 58 ≤ C.R)
    (hl : lo = -0.60) (hr : hi = 0.60)
    {i : ℕ} (hi₀ : i < n) (he : (S.owner i).size = C.R) : S.owner i ∈ lg C d v := by
  subst lo hi
  have h₁ := S.near hi₀
  rw [S.pos_norm,he,← two_mul] at h₁
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,he,S.other i hi₀⟩,?_⟩
  · rw [Set.Finite.mem_toFinset,Set.mem_ofPred,Metric.mem_closedBall]
    exact h₁
  let x := S.site i
  let p := S.pos i
  have hx : |x.re| ≤ 0.60*C.R := abs_le.mpr
    ⟨by linarith [show -0.60*C.R ≤ x.re from S.left _ hi₀],S.right _ hi₀⟩
  have ht : 0.80*C.R < x.im := by
    have h₂ : C.R < ‖x‖ := S.exterior _ hi₀
    have h₃ := pow_lt_pow_left₀ h₂ C.hR.le (by decide : 2 ≠ 0)
    rw [← dist_zero_right,dist_sq_coordinates] at h₃
    simp only [Complex.zero_re,Complex.zero_im,sub_zero] at h₃
    by_contra! hf
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h₄
    linarith only [h₃,h₄,pow_le_pow_left₀
      (show 0 ≤ x.im by linarith [show 0.733*C.R ≤ x.im from S.tall _ hi₀]) hf 2]
  have h₂ : 2*C.R ≤ ‖p‖ := by simpa only [he,two_mul] using S.sep hd hi₀
  have h₃ : dist x p ≤ C.R := (S.cov i).trans_eq he
  have h₄ : dist (2*x) p ≤ √(4*C.R+2) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by linarith)]
    have h₅ : ‖x‖ ≤ C.R+1 := S.height _ hi₀
    have h₆ : dist (2*x) p^2 = 2*‖x‖^2+2*dist x p^2-‖p‖^2 := by
      rw [← dist_zero_right x,← dist_zero_right p]
      simp only [dist_sq_coordinates,Complex.mul_re,Complex.mul_im,Complex.zero_re,Complex.zero_im]
      norm_num
      ring
    linarith only [h₆, pow_le_pow_left₀ (norm_nonneg _) h₅ 2, pow_le_pow_left₀ dist_nonneg h₃ 2,
      pow_le_pow_left₀ (show 0 ≤ 2*C.R by linarith) h₂ 2]
  have h₅ : 0.4*C.R ≤ (2*x).im-|(2*x).re| := by
    norm_num [Complex.mul_im,Complex.mul_re,abs_mul]
    linarith
  refine cone_of_near (sqrt_nonneg _) h₄ (by simp) (by linarith) ?_
  rw [sq_sqrt (by linarith)]
  linarith only [pow_le_pow_left₀ (show 0 ≤ 0.4*C.R by linarith) h₅ 2,
    mul_nonneg (show 0 ≤ C.R-58 by linarith) (show 0 ≤ C.R+8 by linarith),hR]

theorem large_span (hd : d.size = C.R) (hR : C.R ≤ 75) :
    Span n 18 S.owner (lg C d v) := by
  intro i j hi hj he he'
  have h₀ : (S.owner i).size = C.R := (mem_filter.mp (mem_filter.mp he).1).2.1
  let p := S.pos i
  let x := S.site i
  let y := S.site j
  let z := point ((x.re+y.re)/2) ((x.im+y.im)/2)
  have h₁ : dist x p ≤ C.R := (S.cov i).trans_eq h₀
  have h₂ : dist y p ≤ C.R := by
    have h := S.cov j
    rw [← he',h₀] at h
    exact h
  have h₃ : dist z p^2+dist x y^2/4 ≤ C.R^2 := endpoint_midpoint_sq h₁ h₂
  have h₄ : dist z 0^2+dist x y^2/4 ≤ (C.R+1)^2 := endpoint_midpoint_sq
    (by rw [dist_zero_right]; exact S.height _ hi) (by rw [dist_zero_right]; exact S.height _ hj)
  have h₅ : 2*C.R ≤ ‖p‖ := by simpa only [h₀,two_mul] using S.sep hd hi
  have h₆ : 2*C.R ≤ dist z 0+dist z p := by
    rw [← dist_zero_right] at h₅
    linarith [dist_triangle p z 0,dist_comm p z]
  have h₇ := pow_le_pow_left₀ (show 0 ≤ 2*C.R by linarith [C.hR]) h₆ 2
  have h₈ : dist x y^2 ≤ 4*C.R+2 := by
    linarith only [h₃,h₄,h₇,sq_nonneg (dist z 0-dist z p)]
  have h₉ : dist x y < 18 := by
    by_contra! h
    linarith only [h₈,hR,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18) h 2]
  have h₁₀ : (j:ℝ) < (i:ℝ)+18 := by
    change dist (S.site i) (S.site j) < 18 at h₉
    linarith [S.toStrip.span i j]
  exact_mod_cast h₁₀

end Selection
end
end GlobalOptimality.Columns
