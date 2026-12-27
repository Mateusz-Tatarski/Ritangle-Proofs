import GlobalOptimality.InitialProfile

/-! # Local boundary counts for the initial radius reduction

The first row is checked by disjoint groups of sites. Its geometric
test compares projected directions for the middle radius, and bounds
the number of groups that any one large neighbour can reach.
-/

namespace GlobalOptimality
namespace Initial

open Finset Real MovingArc
open scoped Classical
noncomputable section

variable {A : Arrangement}

theorem nearby_large (C : Classes A) (d : DiscAddress A)
    (hd : d.size = C.R) (hR : 58 ≤ C.R) (H : ℝ) (hH : H ≤ 1.15) :
    let F := (A.finite_positions_in_closedBall d.position (2*C.R+H)).toFinset.filter
      (fun e => e.size = C.R ∧ e ≠ d)
    F.card ≤ 6 := by
  intro F
  let scale := 75/C.R
  have ht : 0 < scale := by unfold scale; positivity
  have he : scale*C.R = 75 := by unfold scale; field_simp [C.hR.ne']
  let angle (e : DiscAddress A) := Classes.neighbourAngle (e.position-d.position)
  let distance (e : DiscAddress A) := scale*dist e.position d.position
  apply MovingArc.at_most_six F angle distance (by norm_num : (75:ℝ) ≤ 75)
  · intro e _
    exact Classes.neighbourAngle_range _
  · intro e he'
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp he'
    have h₃ := DiscAddress.separation h₂
    rw [hd,h₁] at h₃
    have h₄ : dist e.position d.position ≤ 2*C.R+H := by
      rw [Set.Finite.mem_toFinset,Set.mem_ofPred,Metric.mem_closedBall] at h₀
      exact h₀
    have hb : scale*H ≤ 2*0.97 := by
      unfold scale
      rw [div_mul_eq_mul_div, div_le_iff₀ C.hR]
      linarith
    dsimp [distance]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h₃ ht.le]
    · linarith [mul_le_mul_of_nonneg_left h₄ ht.le]
  · intro e he' f hf hne
    have h₀ := DiscAddress.separation hne
    rw [(mem_filter.mp he').2.1,(mem_filter.mp hf).2.1,← two_mul] at h₀
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 2*C.R by positivity) h₀ 2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg scale)
    rw [← dist_sub_right _ _ d.position, polar_sq] at h₂
    dsimp [distance,angle]
    rw [dist_eq_norm,dist_eq_norm,polarSq,Classes.neighbourAngle_cos]
    unfold polarSq at h₂
    linarith only [h₂,congrArg (fun t : ℝ => t^2) he]

private theorem close_grid {a b c d : ℤ} (h : dist (grid a b) (grid c d) < 2) :
    dist (grid a b) (grid c d) ≤ Real.sqrt 2 := by
  have h₁ := pow_lt_pow_left₀ h dist_nonneg (by decide : 2 ≠ 0)
  rw [dist_sq_coordinates] at h₁
  change ((a:ℝ)-c)^2+((b:ℝ)-d)^2 < 2^2 at h₁
  have h₂ : (a-c)^2 + (b-d)^2 < 4 := by
    norm_num at h₁
    exact_mod_cast h₁
  have h₃ : (a-c)^2+(b-d)^2 ≤ 2 := by
    have hx : -1 ≤ a-c ∧ a-c ≤ 1 := by
      constructor <;> by_contra! h <;> nlinarith [sq_nonneg (b-d)]
    have hy : -1 ≤ b-d ∧ b-d ≤ 1 := by
      constructor <;> by_contra! h <;> nlinarith [sq_nonneg (a-c)]
    nlinarith [mul_nonneg (show 0 ≤ 1-(a-c) by linarith) (show 0 ≤ 1+(a-c) by linarith),
      mul_nonneg (show 0 ≤ 1-(b-d) by linarith) (show 0 ≤ 1+(b-d) by linarith)]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num),dist_sq_coordinates]
  change ((a:ℝ)-c)^2+((b:ℝ)-d)^2 ≤ 2
  exact_mod_cast h₃

private def gap (x y : ℂ) : ℝ := arccos (cos (x.arg-y.arg))

private theorem gap_tri (x y z : ℂ) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  rw [show x.arg-z.arg = (x.arg-y.arg)+(y.arg-z.arg) by ring]
  exact MovingArc.angle_triangle _ _

private theorem gap_comm (x y : ℂ) : gap x y = gap y x := by
  unfold gap
  rw [cos_sub,cos_sub]
  ring_nf

private theorem gap_real (x y : ℂ) : cos (gap x y) = cos (x.arg-y.arg) :=
  cos_arccos (neg_one_le_cos _) (cos_le_one _)


def phi (r a e : ℝ) : ℝ := arccos ((r^2+e^2-a^2)/(2*r*e))

private theorem gap_upper {x y : ℂ} {r a e : ℝ}
    (hr : 0 < r) (he : 0 < e) (hx : ‖x‖ = r) (hy : ‖y‖ = e)
    (h : dist x y ≤ a) : gap x y ≤ phi r a e := by
  have h₁ := pow_le_pow_left₀ dist_nonneg h 2
  rw [polar_sq,hx,hy,polarSq] at h₁
  have h₂ : (r^2+e^2-a^2)/(2*r*e) ≤ cos (x.arg-y.arg) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact arccos_le_arccos h₂

private theorem gap_lower {x y : ℂ} {r a e : ℝ}
    (hr : 0 < r) (he : 0 < e) (hx : ‖x‖ = r) (hy : ‖y‖ = e)
    (ha : 0 ≤ a) (h : a ≤ dist x y) : phi r a e ≤ gap x y := by
  have h₁ := pow_le_pow_left₀ ha h 2
  rw [polar_sq,hx,hy,polarSq] at h₁
  have h₂ : cos (x.arg-y.arg) ≤ (r^2+e^2-a^2)/(2*r*e) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact arccos_le_arccos h₂

/-- The pair test depends only on two site coordinates and the permitted
upper and lower radial distances of their owners. -/
def PairTest (T a b : ℝ) (x y : ℂ) : Prop :=
  ∀ u v : ℝ, T+a ≤ u → u ≤ ‖x‖+a → T+b ≤ v → v ≤ ‖y‖+b →
    gap x y + phi ‖x‖ a u + phi ‖y‖ b v < phi u (a+b) v

def RunTest (T a : ℝ) (x y : ℂ) : Prop :=
  ∀ u : ℝ, T+a ≤ u → u ≤ ‖x‖+a → u ≤ ‖y‖+a →
    phi ‖x‖ a u + phi ‖y‖ a u < gap x y

private theorem pair_false {T a b : ℝ} {x y p q : ℂ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hx : T ≤ ‖x‖) (hy : T ≤ ‖y‖)
    (hp : T+a ≤ ‖p‖) (hq : T+b ≤ ‖q‖)
    (hpx : dist x p ≤ a) (hqy : dist y q ≤ b) (hsep : a+b ≤ dist p q)
    (h : PairTest T a b x y) : False := by
  have hp' : ‖p‖ ≤ ‖x‖+a := by
    have h := norm_le_insert' p x
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have hq' : ‖q‖ ≤ ‖y‖+b := by
    have h := norm_le_insert' q y
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have g₁ := gap_upper (hT.trans_le hx) (by linarith : 0 < ‖p‖) rfl rfl hpx
  have g₂ := gap_upper (hT.trans_le hy) (by linarith : 0 < ‖q‖) rfl rfl hqy
  have g₃ := gap_lower (by linarith : 0 < ‖p‖) (by linarith : 0 < ‖q‖) rfl rfl (by linarith) hsep
  linarith [h _ _ hp hp' hq hq',gap_tri p x q,gap_tri x y q,gap_comm p x]

private theorem run_false {T a : ℝ} {x y p : ℂ}
    (hT : 0 < T) (ha : 0 < a) (hx : T ≤ ‖x‖) (hy : T ≤ ‖y‖)
    (hp : T+a ≤ ‖p‖) (hpx : dist x p ≤ a) (hpy : dist y p ≤ a)
    (h : RunTest T a x y) : False := by
  have hp' : ‖p‖ ≤ ‖x‖+a := by
    have h := norm_le_insert' p x
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have hq' : ‖p‖ ≤ ‖y‖+a := by
    have h := norm_le_insert' p y
    rw [← dist_eq_norm,dist_comm] at h
    linarith
  have g₁ := gap_upper (hT.trans_le hx) (by linarith : 0 < ‖p‖) rfl rfl hpx
  have g₂ := gap_upper (hT.trans_le hy) (by linarith : 0 < ‖p‖) rfl rfl hpy
  linarith [h _ hp hp' hq',gap_tri x p y,gap_comm p y]


/-- Each group contains a run with impossible endpoints if all its
sites have middle owners. -/
structure Group (T r : ℝ) (O : ℂ) where
  last : ℕ
  site : ℕ → ℤ × ℤ
  inner : ∀ i ≤ last, T ≤ ‖grid (site i).1 (site i).2-O‖
  step : ∀ i < last, PairTest T r r
    (grid (site i).1 (site i).2-O) (grid (site (i+1)).1 (site (i+1)).2-O)
  conflict : ∃ i ≤ last, ∃ j ≤ last, RunTest T r
    (grid (site i).1 (site i).2-O) (grid (site j).1 (site j).2-O)

def Group.point {T r : ℝ} {O : ℂ} (G : Group T r O) (i : ℕ) : ℂ := grid (G.site i).1 (G.site i).2

private theorem Group.reject_middle (C : Classes A) (d : DiscAddress A)
    {T : ℝ} {O : ℂ} (G : Group T C.r O) (hT : 0 < T) (hd : d.size = C.R)
    (hO : dist O d.position + T ≤ C.R)
    (hout : ∀ i ≤ G.last, C.R < dist (G.point i) d.position)
    (own : ℕ → DiscAddress A)
    (hcov : ∀ i, dist (G.point i) (own i).position ≤ (own i).size)
    (hsize : ∀ i ≤ G.last, (own i).size = C.r) : False := by
  have h₀ (i : ℕ) (hi : i ≤ G.last) : own i ≠ d := by
    intro he
    have h := hcov i
    rw [he,hd] at h
    exact (hout i hi).not_ge h
  have hsep (i : ℕ) (hi : i ≤ G.last) : T+C.r ≤ ‖(own i).position-O‖ := by
    have h := DiscAddress.separation (h₀ i hi)
    rw [hd,hsize i hi] at h
    rw [← dist_eq_norm]
    linarith [dist_triangle (own i).position O d.position]
  have hcov' (i : ℕ) (hi : i ≤ G.last) :
      dist (G.point i-O) ((own i).position-O) ≤ C.r := by
    rw [dist_sub_right]
    exact (hcov i).trans_eq (hsize i hi)
  have hs (i : ℕ) (hi : i ≤ G.last) : own 0 = own i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      apply (ih (by omega)).trans
      by_contra he
      have h := DiscAddress.separation he
      rw [hsize i (by omega), hsize (i+1) hi, ← dist_sub_right _ _ O] at h
      exact pair_false hT C.hs' C.hs' (G.inner i (by omega)) (G.inner (i+1) hi)
        (hsep i (by omega)) (hsep (i+1) hi) (hcov' i (by omega)) (hcov' (i+1) hi)
        h (G.step i hi)
  obtain ⟨i,hi,j,hj,hc⟩ := G.conflict
  have he := (hs i hi).symm.trans (hs j hj)
  have h := hcov' j hj
  rw [← he] at h
  exact run_false hT C.hs' (G.inner i hi) (G.inner j hj) (hsep i hi) (hcov' i hi) h hc

/-- Finite numeric input for the first row of the boundary calculation.
The last condition tests the number of groups that can be reached by a
disc at one admissible radial distance from the true centre. -/
structure SmallRow (c : ℂ) (R r H : ℝ) (p : ℕ) where
  T : ℝ
  O : ℂ
  inner : 0 < T
  fit : dist O c + T ≤ R
  n : ℕ
  groups : Fin n → Group T r O
  exterior : ∀ k i, i ≤ (groups k).last → R < dist ((groups k).point i) c
  outer : ∀ k i, i ≤ (groups k).last → dist ((groups k).point i) c ≤ R+H
  distant : ∀ k l, k ≠ l → ∀ i j, i ≤ (groups k).last → j ≤ (groups l).last →
    Real.sqrt 2 < dist ((groups k).point i) ((groups l).point j)
  maxHit : ℕ
  count : 2*p + 6*maxHit ≤ n
  hits : ∀ z : ℂ, 2*R ≤ dist z c → dist z c ≤ 2*R+H →
    (univ.filter (fun k => ∃ i ≤ (groups k).last, dist ((groups k).point i) z ≤ R)).card ≤ maxHit

theorem SmallRow.count_owners {C : Classes A} {d : DiscAddress A}
    {H : ℝ} {p : ℕ} (w : SmallRow d.position C.R C.r H p)
    (hR : 58 ≤ C.R) (hH : H ≤ 1.15) (hs : C.s < 1) (hd : d.size = C.R) :
    2*(p:ℝ) ≤ (C.owners d (C.R+C.s+H)).card := by
  let F := (A.finite_positions_in_closedBall d.position (2*C.R+H)).toFinset.filter
    (fun e => e.size = C.R ∧ e ≠ d)
  let hit (e : DiscAddress A) := univ.filter (fun k =>
    ∃ i ≤ (w.groups k).last, dist ((w.groups k).point i) e.position ≤ C.R)
  let G := F.biUnion hit
  let M := (univ : Finset (Fin w.n)) \ G
  have hF : F.card ≤ 6 := nearby_large C d hd hR H hH
  have hhit (e : DiscAddress A) (he : e ∈ F) : (hit e).card ≤ w.maxHit := by
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp he
    have h₄ := DiscAddress.separation h₃
    rw [h₂,hd,← two_mul] at h₄
    rw [Set.Finite.mem_toFinset,Set.mem_ofPred,Metric.mem_closedBall] at h₁
    exact w.hits e.position h₄ h₁
  have hG : G.card ≤ 6*w.maxHit := by
    calc
      _ ≤ ∑ e ∈ F, (hit e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ F, w.maxHit := sum_le_sum hhit
      _ = F.card*w.maxHit := by rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hF
  have hM : 2*p ≤ M.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ G)
    rw [card_univ,Fintype.card_fin] at h
    have h₁ := w.count
    change M.card + G.card = w.n at h
    omega
  have hgood (k : Fin w.n) (hk : k ∈ M) :
      ∃ e ∈ C.owners d (C.R+C.s+H), ∃ i ≤ (w.groups k).last,
        dist ((w.groups k).point i) e.position ≤ C.s := by
    let q := w.groups k
    have hcov (i : ℕ) : ∃ e : DiscAddress A, dist (q.point i) e.position ≤ e.size :=
      A.covered_by_address (q.site i).1 (q.site i).2
    choose own hc using hcov
    by_contra h
    apply q.reject_middle C d w.inner hd w.fit (w.exterior k) own hc
    intro i hi
    have h₁ := hc i
    have h₂ := w.outer k i hi
    have h₃ := w.exterior k i hi
    rcases C.all (own i).index with h₄ | h₄ | h₄
    · have h₅ : (own i).size = C.s := h₄
      apply (h ⟨own i, (C.mem_owners _ _ _).mpr ⟨h₅,?_⟩, i, hi, h₁.trans_eq h₅⟩).elim
      change dist (q.point i) d.position ≤ C.R+H at h₂
      linarith [dist_triangle (own i).position (q.point i) d.position,dist_comm (own i).position (q.point i)]
    · exact h₄
    · have hr : (own i).size = C.R := h₄
      have hne : own i ≠ d := by
        intro he
        rw [he,hd] at h₁
        exact h₃.not_ge h₁
      have hF' : own i ∈ F := by
        refine mem_filter.mpr ⟨?_,hr,hne⟩
        rw [Set.Finite.mem_toFinset,Set.mem_ofPred,Metric.mem_closedBall]
        change dist (q.point i) d.position ≤ C.R+H at h₂
        linarith [dist_triangle (own i).position (q.point i) d.position,dist_comm (own i).position (q.point i)]
      have hhit' : k ∈ hit (own i) := mem_filter.mpr ⟨mem_univ _,i,hi,h₁.trans_eq hr⟩
      exact ((mem_sdiff.mp hk).2 (mem_biUnion.mpr ⟨_,hF',hhit'⟩)).elim
  let : Nonempty (DiscAddress A) := ⟨d⟩
  choose! e he hcov using hgood
  have hinj : Set.InjOn e (↑M : Set (Fin w.n)) := by
    intro k hk l hl heq
    by_contra hne
    obtain ⟨i,hi,h₁⟩ := hcov k hk
    obtain ⟨j,hj,h₂⟩ := hcov l hl
    rw [← heq] at h₂
    have h₃ : dist ((w.groups k).point i) ((w.groups l).point j) < 2 := by
      linarith [dist_triangle ((w.groups k).point i) (e k).position ((w.groups l).point j),
        dist_comm (e k).position ((w.groups l).point j)]
    exact (w.distant k l hne i j hi hj).not_ge (close_grid h₃)
  have hsub : M.image e ⊆ C.owners d (C.R+C.s+H) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact he k hk
  have hcard := card_le_card hsub
  rw [card_image_iff.mpr hinj] at hcard
  exact_mod_cast hM.trans hcard


private def ray (ρ θ : ℝ) : ℂ := point (ρ*cos θ) (ρ*sin θ)

private theorem ray_dist (ρ θ : ℝ) (c : ℂ) :
    dist (ray ρ θ) c ^ 2 = ρ^2 + ‖c‖^2 - 2*ρ*‖c‖*cos (θ-c.arg) := by
  have h : ‖c‖^2 = c.re^2+c.im^2 := by simpa using dist_sq_coordinates c 0
  rw [dist_sq_coordinates, cos_sub]
  simp [ray,point]
  linarith only [h,congrArg (fun t : ℝ => 2*ρ*cos θ*t) (Complex.norm_mul_cos_arg c),
    congrArg (fun t : ℝ => 2*ρ*sin θ*t) (Complex.norm_mul_sin_arg c),
    congrArg (fun t : ℝ => ρ^2*t) (sin_sq_add_cos_sq θ)]

private theorem ray_inside {T H a : ℝ} {x c : ℂ}
    (hT : 0 < T) (ha : 0 < a) (hH : 0 < H)
    (hheight : 2*T*H+H^2 ≤ 2*T*a)
    (_hx : T ≤ ‖x‖) (hx' : ‖x‖ < T+H)
    (hc : T+a ≤ ‖c‖) (hcov : dist x c ≤ a) :
    dist (ray (T+H) (Classes.neighbourAngle x)) c < a := by
  have h₁ := pow_le_pow_left₀ dist_nonneg hcov 2
  rw [polar_sq,polarSq] at h₁
  have h₂ : (T+H)*‖x‖ < ‖c‖^2-a^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ T+a) hc 2,
      mul_lt_mul_of_pos_left hx' (by positivity : 0 < T+H)]
  have h₃ : dist (ray (T+H) (Classes.neighbourAngle x)) c ^ 2 < a^2 := by
    rw [ray_dist]
    have hcos : cos (Classes.neighbourAngle x-c.arg) = cos (x.arg-c.arg) := by
      unfold Classes.neighbourAngle
      split
      · rw [show x.arg+2*π-c.arg = x.arg-c.arg+2*π by ring,cos_add_two_pi]
      · rfl
    rw [hcos]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ ‖x‖ by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ T+H),
      mul_lt_mul_of_pos_right h₂ (show 0 < T+H-‖x‖ by linarith)]
  by_contra! h
  exact h₃.not_ge (pow_le_pow_left₀ ha.le h 2)

private theorem ray_between {ρ a α β θ : ℝ} {c : ℂ}
    (hρ : 0 < ρ) (ha : 0 < a) (hc : a < ‖c‖)
    (hα : dist (ray ρ α) c < a) (hβ : dist (ray ρ β) c < a)
    (h₁ : α ≤ θ) (h₂ : θ ≤ β) (h₃ : β-α ≤ π) :
    dist (ray ρ θ) c < a := by
  have h₄ := pow_lt_pow_left₀ hα dist_nonneg (by decide : 2 ≠ 0)
  have h₅ := pow_lt_pow_left₀ hβ dist_nonneg (by decide : 2 ≠ 0)
  rw [ray_dist] at h₄ h₅
  let B := ρ^2 + ‖c‖^2-a^2
  have hB : 0 < B := by dsimp [B]; nlinarith
  have hα' : B < 2*ρ*‖c‖*cos (α-c.arg) := by dsimp [B]; linarith
  have hβ' : B < 2*ρ*‖c‖*cos (β-c.arg) := by dsimp [B]; linarith
  have hspan : β-α < π := by
    by_contra! h
    rw [show β-c.arg = α-c.arg+π by linarith,cos_add_pi] at hβ'
    linarith
  rcases h₁.eq_or_lt with h | h
  · rw [← h]; exact hα
  rcases h₂.eq_or_lt with h' | h'
  · rw [h']; exact hβ
  have hs₁ : 0 < sin (β-θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs₂ : 0 < sin (θ-α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs₃ : 0 < sin (β-α) := sin_pos_of_pos_of_lt_pi (by linarith) hspan
  have hs₄ : sin (β-α) ≤ sin (β-θ)+sin (θ-α) := by
    rw [show β-α = (β-θ)+(θ-α) by ring,sin_add]
    linarith [mul_le_mul_of_nonneg_left (cos_le_one (θ-α)) hs₁.le,
      mul_le_mul_of_nonneg_right (cos_le_one (β-θ)) hs₂.le]
  have hmix : sin (β-α)*cos (θ-c.arg) = sin (β-θ)*cos (α-c.arg)+sin (θ-α)*cos (β-c.arg) := by
    rw [sin_sub,sin_sub,sin_sub,cos_sub,cos_sub,cos_sub]
    ring
  have hcut : B < 2*ρ*‖c‖*cos (θ-c.arg) := by
    apply lt_of_mul_lt_mul_left _ hs₃.le
    linarith only [mul_lt_mul_of_pos_left hα' hs₁,mul_lt_mul_of_pos_left hβ' hs₂,
      mul_le_mul_of_nonneg_right hs₄ hB.le,congrArg (fun t : ℝ => 2*ρ*‖c‖*t) hmix]
  by_contra! hbad
  have h₆ := pow_le_pow_left₀ ha.le hbad 2
  rw [ray_dist] at h₆
  dsimp [B] at hcut
  linarith


/-- Starting indices of runs of small owners in a linear list. -/
def starts (n : ℕ) (small fresh : ℕ → Prop) :=
  (range n).filter (fun i => small i ∧ (i = 0 ∨ fresh i))

/-- The scalar run test. The direction of each selected owner is a real
angle modulo a full turn. A fresh owner must pass the pair test. -/
def RunCount (n p : ℕ) (T s r : ℝ) (x : ℕ → ℂ) : Prop :=
  ∀ (small fresh : ℕ → Prop) (angle radius : ℕ → ℝ),
    (∀ i < n, radius i = if small i then s else r) →
    (∀ i < n, ∃ u : ℝ, T+radius i ≤ u ∧ u ≤ ‖x i‖+radius i ∧
      arccos (cos ((x i).arg-angle i)) ≤ phi ‖x i‖ (radius i) u) →
    (∀ i, i+1 < n → ¬ fresh (i+1) →
      radius i = radius (i+1) ∧ angle i = angle (i+1)) →
    (∀ i, i+1 < n → fresh (i+1) →
      ¬ PairTest T (radius i) (radius (i+1)) (x i) (x (i+1))) →
    2*p+1 ≤ (starts n small fresh).card

/-- Numeric data for the rows with small radius at least one. -/
structure LargeRow (c : ℂ) (R r s H : ℝ) (p : ℕ) where
  T : ℝ
  O : ℂ
  n : ℕ
  site : ℕ → ℤ × ℤ
  hT : 0 < T
  fit : dist O c + T ≤ R
  hH : 0 < H
  height : 2*T*H+H^2 ≤ 2*T*s
  clearance : ∃ a b : ℚ, (a:ℝ) ≤ R ∧ (b:ℝ) ≤ s ∧
    forbiddenTriple (707107/1000000) a a b = true ∧
    R+707107/1000000 < grownRadius R b (707107/1000000) ∧
    2*R+H < 2*grownRadius R b (707107/1000000)
  exterior : ∀ i < n, R < dist (grid (site i).1 (site i).2) c
  outer : ∀ i < n, dist (grid (site i).1 (site i).2) c ≤ R+H
  inner : ∀ i < n, T ≤ ‖grid (site i).1 (site i).2-O‖ ∧ ‖grid (site i).1 (site i).2-O‖ < T+H
  sorted : ∀ i j, i < j → j < n →
    Classes.neighbourAngle (grid (site i).1 (site i).2-O) ≤
      Classes.neighbourAngle (grid (site j).1 (site j).2-O)
  count : RunCount n p T s r (fun i => grid (site i).1 (site i).2-O)

private theorem LargeRow.no_large {C : Classes A} {d : DiscAddress A}
    {H : ℝ} {p : ℕ} (w : LargeRow d.position C.R C.r C.s H p)
    (hd : d.size = C.R) {e : DiscAddress A} (hne : e ≠ d) (he : e.size = C.R) :
    2*C.R+H < dist e.position d.position := by
  obtain ⟨a,b,ha,hb,ht,hg,hgrown⟩ := w.clearance
  have hb' : 0 < (b:ℝ) := (forbiddenTriple_sound ht).1.trans (forbiddenTriple_sound ht).2.2.2.1
  have hsep := A.enlarged_separation_of_forbidden_third hne fun f hfe hfd => by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      A.no_triple_of_forbidden hne hfd.symm hfe ht (ha.trans_eq he.symm)
        (ha.trans_eq hd.symm) (hb.trans (C.radius_min f))
  have hh := A.grown_separation hb' (fun f => hb.trans (C.radius_min f)) hsep
    (he.symm ▸ hg) (hd.symm ▸ hg)
  rw [he,hd,← two_mul] at hh
  exact hgrown.trans_le hh


private theorem arc_runs {s : ℝ} (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (θ : ℕ → ℝ) (hrange : ∀ i < n, 0 ≤ θ i ∧ θ i < 2*π)
    (horder : ∀ i j, i < j → j < n → θ i ≤ θ j)
    (e : ℕ → DiscAddress A) (O : ℂ)
    (hpos : ∀ i < n, (e i).size < ‖(e i).position-O‖)
    (hinside : ∀ i < n, dist (ray ρ (θ i)) ((e i).position-O) < (e i).size)
    (L : Finset (DiscAddress A)) (hL : ∀ i < n, (e i).size = s → e i ∈ L) :
    (starts n (fun i => (e i).size = s) (fun i => e (i-1) ≠ e i)).card ≤ L.card+1 := by
  let S := starts n (fun i => (e i).size = s) (fun i => e (i-1) ≠ e i)
  let D := S.filter (fun i => ∃ j ∈ S, j < i ∧ e j = e i)
  have hS (i : ℕ) (hi : i ∈ S) : i < n ∧ (e i).size = s ∧ (i = 0 ∨ e (i-1) ≠ e i) := by
    simp only [S, starts, mem_filter, mem_range] at hi
    exact hi
  have huniq (i j : ℕ) (z : ℂ)
      (h₁ : dist z ((e i).position-O) < (e i).size)
      (h₂ : dist z ((e j).position-O) < (e j).size) : e i = e j := by
    by_contra h
    have hsep := DiscAddress.separation h
    rw [← dist_sub_right _ _ O] at hsep
    linarith [dist_triangle ((e i).position-O) z ((e j).position-O),dist_comm z ((e i).position-O)]
  have hspan (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) (he : e i = e j) :
      π < θ j - θ i := by
    have hi' := (hS i hi).1
    have hj' := (hS j hj).1
    have hm : j-1 < n := by omega
    have h₁ : θ i ≤ θ (j-1) := by
      rcases (show i ≤ j-1 by omega).eq_or_lt with h | h
      · rw [h]
      exact horder _ _ h hm
    by_contra! h
    have h₂ := hinside i hi'
    rw [he] at h₂
    have h₃ := ray_between hρ (A.radius_pos (e j).index) (hpos j hj') h₂ (hinside j hj')
      h₁ (horder _ _ (by omega) hj') h
    exact ((hS j hj).2.2.resolve_left (by omega)) (huniq _ _ _ (hinside _ hm) h₃)
  have hwrap (i : ℕ) (hi : i ∈ D) : dist (ray ρ (2*π)) ((e i).position-O) < (e i).size := by
    obtain ⟨hi',j,hj,hji,he⟩ := mem_filter.mp hi
    have hi'' := (hS i hi').1
    have hj' := (hS j hj).1
    have h₁ := hinside j hj'
    rw [he] at h₁
    have h₂ : dist (ray ρ (θ j+2*π)) ((e i).position-O) < (e i).size := by
      simpa only [ray,cos_add_two_pi,sin_add_two_pi] using h₁
    exact ray_between hρ (A.radius_pos (e i).index) (hpos i hi'') (hinside _ hi'') h₂
      (hrange _ hi'').2.le (le_add_of_nonneg_left (hrange _ hj').1)
      (by linarith [hspan j i hj hi' hji he])
  have hone : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have he := huniq i j _ (hwrap i hi) (hwrap j hj)
    have hlt (a b : ℕ) (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) (he' : e a = e b) : False := by
      obtain ⟨ha',k,hk,hka,hke⟩ := mem_filter.mp ha
      have hb' := (mem_filter.mp hb).1
      linarith [hspan k a hk ha' hka hke,hspan a b ha' hb' hab he',
        (hrange _ (hS k hk).1).1,(hrange _ (hS b hb').1).2]
    exact le_antisymm (le_of_not_gt fun h => hlt j i hj hi h he.symm)
      (le_of_not_gt fun h => hlt i j hi hj h he)
  have hinj : Set.InjOn e (↑(S \ D) : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
    obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
    exact le_antisymm
      (le_of_not_gt fun h => hi'' (mem_filter.mpr ⟨hi',j,hj',h,he.symm⟩))
      (le_of_not_gt fun h => hj'' (mem_filter.mpr ⟨hj',i,hi',h,he⟩))
  have hsub : (S \ D).image e ⊆ L := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := hS j (mem_sdiff.mp hj).1
    exact hL j h.1 h.2.1
  have h := card_le_card hsub
  rw [card_image_iff.mpr hinj] at h
  have hc := card_sdiff_add_card_eq_card (filter_subset (fun i => ∃ j ∈ S, j < i ∧ e j = e i) S)
  change (S \ D).card + D.card = S.card at hc
  change S.card ≤ _
  omega


theorem LargeRow.count_owners {C : Classes A} {d : DiscAddress A}
    {H : ℝ} {p : ℕ} (w : LargeRow d.position C.R C.r C.s H p)
    (hd : d.size = C.R) : 2*(p:ℝ) ≤ (C.owners d (C.R+C.s+H)).card := by
  let z (i : ℕ) := grid (w.site i).1 (w.site i).2
  let x (i : ℕ) := z i-w.O
  have hcov (i : ℕ) : ∃ e : DiscAddress A, dist (z i) e.position ≤ e.size :=
    A.covered_by_address (w.site i).1 (w.site i).2
  choose e he using hcov
  let y (i : ℕ) := (e i).position-w.O
  let a (i : ℕ) := (e i).size
  have hsize (i : ℕ) (hi : i < w.n) : a i = C.s ∨ a i = C.r := by
    have h₁ := he i
    have h₂ : C.R < dist (z i) d.position := w.exterior i hi
    have h₃ : dist (z i) d.position ≤ C.R+H := w.outer i hi
    rcases C.all (e i).index with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hR : (e i).size = C.R := h
      have hne : e i ≠ d := by
        intro h'
        rw [h',hd] at h₁
        exact h₂.not_ge h₁
      linarith [w.no_large hd hne hR,dist_triangle (e i).position (z i) d.position,
        dist_comm (e i).position (z i)]
  have hdist (i : ℕ) (hi : i < w.n) : w.T + a i ≤ ‖y i‖ := by
    have hne : e i ≠ d := by
      intro h'
      have h := he i
      rw [h',hd] at h
      exact (w.exterior i hi).not_ge h
    have h := DiscAddress.separation hne
    rw [hd] at h
    unfold y a
    rw [← dist_eq_norm]
    linarith [w.fit,dist_triangle (e i).position w.O d.position]
  have hpos (i : ℕ) : 0 < a i := A.radius_pos (e i).index
  have hy (i : ℕ) : dist (x i) (y i) ≤ a i := by
    unfold x y
    rw [dist_sub_right]
    exact he i
  have hcount := w.count (fun i => a i = C.s) (fun i => e (i-1) ≠ e i) (fun i => (y i).arg) a
  have h₁ : 2*p+1 ≤ (starts w.n (fun i => a i = C.s) (fun i => e (i-1) ≠ e i)).card := by
    apply hcount
    · intro i hi
      split
      · assumption
      · exact (hsize i hi).resolve_left ‹_›
    · intro i hi
      have h := norm_le_insert' (y i) (x i)
      rw [← dist_eq_norm (y i) (x i),dist_comm] at h
      refine ⟨‖y i‖,hdist i hi,h.trans (add_le_add le_rfl (hy i)),?_⟩
      exact gap_upper (w.hT.trans_le (w.inner i hi).1) (by linarith [hdist i hi,hpos i,w.hT])
        rfl rfl (hy i)
    · intro i _ hf
      have eq := not_ne_iff.mp hf
      rw [Nat.add_sub_cancel] at eq
      simp only [a,y,eq,and_self]
    · intro i hi hf
      rw [Nat.add_sub_cancel] at hf
      have h := DiscAddress.separation hf
      rw [← dist_sub_right _ _ w.O] at h
      exact pair_false w.hT (hpos i) (hpos _) (w.inner i (by omega)).1 (w.inner _ hi).1
        (hdist i (by omega)) (hdist _ hi) (hy i) (hy _) h
  have h₂ := arc_runs (s := C.s) w.n (w.T+H) (add_pos w.hT w.hH)
    (fun i => Classes.neighbourAngle (x i)) (fun _ _ => Classes.neighbourAngle_range _)
    w.sorted e w.O (fun i hi => by
      change a i < ‖y i‖
      linarith [hdist i hi,w.hT])
    (fun i hi => by
      apply ray_inside w.hT (hpos i) w.hH _ (w.inner i hi).1 (w.inner i hi).2 (hdist i hi) (hy i)
      have hl := mul_le_mul_of_nonneg_left (C.radius_min (e i)) (by linarith [w.hT] : 0 ≤ 2*w.T)
      linarith [w.height])
    (C.owners d (C.R+C.s+H)) (fun i hi hs => by
      refine (C.mem_owners _ _ _).mpr ⟨hs,?_⟩
      have h₃ : dist (z i) d.position ≤ C.R+H := w.outer i hi
      linarith [he i,dist_triangle (e i).position (z i) d.position,dist_comm (e i).position (z i)])
  have h₃ := h₁.trans h₂
  exact_mod_cast (Nat.le_of_add_le_add_right h₃)


/-- The remaining boundary input is a test on lattice sites, their scalar
angles and the three radii. No arrangement or owner is part of this test. -/
def BoundaryChecks : Prop :=
  ∀ w ∈ boundaryRows, ∀ s r R : ℝ, 0 < s → s < r → r < R → w.applies s r R →
    ∀ c : ℂ, (w.lowS = 0 → Nonempty (SmallRow c R r ((w.height:ℝ)/1000) w.p)) ∧
      (w.lowS ≠ 0 → Nonempty (LargeRow c R r s ((w.height:ℝ)/1000) w.p))

theorem boundary_of_checks (tests : BoundaryChecks) : BoundaryCounts := by
  intro A C w hw ha d hd
  obtain ⟨h₁,h₂⟩ := tests w hw C.s C.r C.R C.hs C.hsr C.hrR ha d.position
  by_cases h : w.lowS = 0
  · have hh : ∀ u ∈ boundaryRows, u.lowS = 0 → 58 ≤ u.lowR ∧ u.height ≤ 1150 := by
      decide +kernel
    obtain ⟨hR,hH⟩ := hh w hw h
    have hR' : (58:ℝ) ≤ w.lowR := by exact_mod_cast hR
    have hH' : (w.height:ℝ) ≤ 1150 := by exact_mod_cast hH
    exact (h₁ h).some.count_owners (hR'.trans ha.1) (by linarith) (ha.2.2.2.2.1 h) hd
  · exact (h₂ h).some.count_owners hd

end
end Initial
end GlobalOptimality
