import GlobalOptimality.CriticalPairs
import GlobalOptimality.CriticalFootprints

/-! # An uncovered site for the unrounded centre -/

namespace GlobalOptimality.Critical

open Real Set

noncomputable section

structure Owners (r : ℝ) (S : Set ℂ) : Prop where
  outer : ∀ x ∈ S, 2*r ≤ ‖x‖
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r ≤ dist x y

def missed (r : ℝ) (S : Set ℂ) (p : ℂ) : Prop :=
  r < ‖p‖ ∧ ‖p‖^2 < 2*r^2 ∧ ∀ x ∈ S, r < dist x p

def lineSite (swap : Bool) (h t k : ℝ) : ℂ :=
  if swap then point (t+k) h else point h (t+k)

theorem line_norm (swap : Bool) (h t k : ℝ) :
    ‖lineSite swap h t k‖^2 = h^2+(t+k)^2 := by
  rw [← dist_zero_right,dist_sq_coordinates]
  unfold lineSite
  split <;> simp [point, add_comm]

theorem line_cross (swap : Bool) {h t k : ℝ} (hh : 3 ≤ h) :
    crossTerm (lineSite swap h t (k+1)) (lineSite swap h t k) =
      h^2+(t+k+1/2)^2-1/4+√3*h := by
  unfold lineSite crossTerm dot det
  split <;> simp [point]
  · rw [show (t+(k+1))*h-h*(t+k) = h by ring, abs_of_nonneg (by linarith)]
    ring
  · rw [show h*(t+k)-(t+(k+1))*h = -h by ring,abs_neg,abs_of_nonneg (by linarith)]
    ring

theorem line_dist (swap : Bool) (h t k : ℝ) :
    dist (lineSite swap h t (k+1)) (lineSite swap h t k)^2 = 1 := by
  rw [dist_sq_coordinates]
  unfold lineSite
  split <;> simp [point]

theorem line_extent {h t r : ℝ} (hr : 17/2 ≤ r^2) (hr' : 0 < r)
    (hh : 3 ≤ h) (hh' : h ≤ 3.28) (ht : 0 ≤ t) (ht' : t ≤ 0.5)
    (h₀ : r^2 < h^2+t^2) (swap : Bool) {k : ℝ} (hk : -2 ≤ k) (hk' : k ≤ 1)
    (hk₀ : k ≤ -1 ∨ 0 ≤ k) :
    r < ‖lineSite swap h t k‖ ∧ ‖lineSite swap h t k‖^2 < 2*r^2 := by
  have he := line_norm swap h t k
  have h1 : t^2 ≤ (t+k)^2 := by
    rcases hk₀ with he|he
    · nlinarith [mul_nonneg (show 0 ≤ -k by linarith) (show 0 ≤ -k-2*t by linarith)]
    · nlinarith [mul_nonneg he ht]
  have h2 : (t+k)^2 ≤ 4 := by nlinarith
  exact ⟨by nlinarith [norm_nonneg (lineSite swap h t k)], by nlinarith⟩

/-- The midpoint argument for the two ends of the line or corner. -/
theorem ends {x p q : ℂ} {r k : ℝ}
    (hp : dist x p ≤ r) (hq : dist x q ≤ r) (hd : dist p q ^ 2 = 4*k^2) :
    ‖x-(p+q)/2‖^2 ≤ r^2-k^2 := by
  have h1 := pow_le_pow_left₀ dist_nonneg hp 2
  have h2 := pow_le_pow_left₀ dist_nonneg hq 2
  rw [← dist_eq_norm,dist_sq_coordinates]
  rw [dist_sq_coordinates] at h1 h2 hd
  simp at *
  nlinarith

theorem end_exclusion {x p q : ℂ} {r k a : ℝ}
    (hp : dist x p ≤ r) (hq : dist x q ≤ r) (hd : dist p q ^ 2 = 4*k^2)
    (hx : 2*r ≤ ‖x‖) (ha : ‖(p+q)/2‖^2 ≤ a)
    (hr : 0 < r) (h₁ : 0 < 4*r^2-a-(r^2-k^2))
    (h₂ : 4*a*(r^2-k^2) < (4*r^2-a-(r^2-k^2))^2) : False := by
  have h0 := ends hp hq hd
  let m := (p+q)/2
  have hm : 2*r ≤ ‖m‖ + ‖x-m‖ := by
    have he := norm_sub_norm_le x m
    linarith
  have hm0 : 0 ≤ ‖m‖ := norm_nonneg _
  have hm1 : 0 ≤ ‖x-m‖ := norm_nonneg _
  change ‖m‖^2 ≤ a at ha
  change ‖x-m‖^2 ≤ r^2-k^2 at h0
  have hprod := mul_le_mul ha h0 (sq_nonneg _) (le_trans (sq_nonneg _) ha)
  have hgap : 4*r^2-a-(r^2-k^2) ≤ 2*‖m‖*‖x-m‖ := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*r) hm 2]
  nlinarith [pow_le_pow_left₀ h₁.le hgap 2]

theorem line_ends {x : ℂ} {r h t : ℝ} (swap : Bool)
    (hr : 17/2 ≤ r^2) (hr' : 0 < r)
    (hc : h ≤ 3.25 ∨ h ≤ 3.28 ∧ 9 ≤ r^2)
    (hh : 3 ≤ h) (ht : 0 ≤ t) (ht' : t ≤ 0.5)
    (hx : 2*r ≤ ‖x‖) (hp : dist x (lineSite swap h t (-2)) ≤ r)
    (hq : dist x (lineSite swap h t 1) ≤ r) : False := by
  have hd : dist (lineSite swap h t (-2)) (lineSite swap h t 1)^2 = 4*(1.5:ℝ)^2 := by
    rw [dist_sq_coordinates]
    unfold lineSite
    split <;> simp [point] <;> ring
  have hmid : ‖(lineSite swap h t (-2)+lineSite swap h t 1)/2‖^2 = h^2+(t-1/2)^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    unfold lineSite
    split <;> simp [point] <;> ring
  rcases hc with h1|⟨h1,h2⟩
  · apply end_exclusion hp hq hd hx (a := 3.25^2+0.5^2) (by rw [hmid]; nlinarith) hr'
    · nlinarith
    · nlinarith [sq_nonneg (r^2-8.5)]
  · apply end_exclusion hp hq hd hx (a := 3.28^2+0.5^2) (by rw [hmid]; nlinarith) hr'
    · nlinarith
    · nlinarith [sq_nonneg (r^2-9)]


theorem line_miss {r h t : ℝ} {S : Set ℂ} (hS : Owners r S)
    (hr : 17/2 ≤ r^2) (hr' : 0 < r)
    (hh : 3 ≤ h) (ht : 0 ≤ t) (ht' : t ≤ 0.5) (h₀ : r^2 < h^2+t^2)
    (hc : (h ≤ 3.25 ∧ h ≤ 3+t) ∨ (h ≤ 3.28 ∧ 9 ≤ r^2))
    (swap : Bool) :
    ∃ k : ℤ, missed r S (lineSite swap h t k) := by
  have hh' : h ≤ 3.28 := by rcases hc with h|h <;> linarith [h.1]
  have hex (k : ℝ) (hk : -2 ≤ k) (hk' : k ≤ 1) (hk₀ : k ≤ -1 ∨ 0 ≤ k) :=
    line_extent hr hr' hh hh' ht ht' h₀ swap hk hk' hk₀
  by_contra! hn
  have hit (k : ℤ) (hk : -2 ≤ k) (hk' : k ≤ 1) :
      ∃ x ∈ S, dist x (lineSite swap h t k) ≤ r := by
    have h := hex k (by exact_mod_cast hk) (by exact_mod_cast hk')
      (by exact_mod_cast (show k ≤ -1 ∨ 0 ≤ k by omega))
    by_contra! hm
    exact hn k ⟨h.1,h.2,hm⟩
  have same (k : ℝ) (hk : -2 ≤ k) (hk' : k ≤ 0)
      (hk₀ : k ≤ -1 ∨ 0 ≤ k) (hk₁ : k+1 ≤ -1 ∨ 0 ≤ k+1)
      {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
      (hxp : dist x (lineSite swap h t (k+1)) ≤ r) (hyq : dist y (lineSite swap h t k) ≤ r) :
      x = y := by
    by_contra hne
    obtain ⟨hp,hp'⟩ := hex (k+1) (by linarith) (by linarith) hk₁
    obtain ⟨hq,hq'⟩ := hex k hk (by linarith) hk₀
    have hy' : |t+k+1/2| ≤ 1.5-t := abs_le.mpr ⟨by linarith,by linarith⟩
    have hv : (h ≤ 3.25 ∧ |t+k+1/2| ≤ 4.5-h) ∨
        (h ≤ 3.28 ∧ |t+k+1/2| ≤ 1.5 ∧ 9 ≤ r^2) := by
      rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl ⟨h1, by linarith⟩
      · exact Or.inr ⟨h1,by linarith,h2⟩
    exact line_pair hr' hr hh hv (by rw [line_norm]; ring) (by rw [line_norm]; ring)
      (line_cross swap hh) (by rw [line_dist]; norm_num) hp hq hp'.le hq'.le
      (hS.outer x hx) (hS.outer y hy) hxp hyq (hS.sep x hx y hy hne)
  obtain ⟨a,ha,ha'⟩ := hit (-2) (by decide) (by decide)
  obtain ⟨b,hb,hb'⟩ := hit (-1) (by decide) (by decide)
  obtain ⟨c,hc',hc''⟩ := hit 0 (by decide) (by decide)
  obtain ⟨d,hd,hd'⟩ := hit 1 (by decide) (by decide)
  norm_num at ha' hb' hc'' hd'
  have h1 := same (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb ha (by norm_num; exact hb') ha'
  have h2 := same (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hc' hb (by norm_num; exact hc'') hb'
  have h3 := same 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hd hc' (by norm_num; exact hd') hc''
  rw [h3,h2,h1] at hd'
  exact line_ends swap hr hr' (hc.imp And.left id) hh ht ht' (hS.outer a ha) ha' hd'


theorem corner_miss {r h t : ℝ} {S : Set ℂ} (hS : Owners r S)
    (hr : 9 ≤ r^2) (hr' : 0 < r) (hr₁ : r^2 ≤ 581/64)
    (hh : 3 ≤ h) (hh' : h ≤ 3.014)
    (ht : 0 ≤ t) (ht' : t ≤ 0.014) :
    missed r S (point (h+1) t) ∨ missed r S (point h (t+1)) ∨
      missed r S (point h (t-1)) := by
  let p := point (h+1) t
  let q := fun k : ℝ => point h (t+k)
  have hp : ‖p‖^2 = (h+1)^2+t^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    simp [p,point]
  have hq (k : ℝ) : ‖q k‖^2 = h^2+(t+k)^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    simp [q,point]
  have hp₁ : r < ‖p‖ := by nlinarith [norm_nonneg p]
  have hp₂ : ‖p‖^2 ≤ 16.113 := by nlinarith
  have hq₁ (k : ℝ) (hk : k = 1 ∨ k = -1) : r < ‖q k‖ := by
    rcases hk with rfl|rfl <;> nlinarith [hq 1,hq (-1),norm_nonneg (q 1),norm_nonneg (q (-1))]
  have hq₂ (k : ℝ) (hk : k = 1 ∨ k = -1) : ‖q k‖^2 ≤ 10.113 := by
    rcases hk with rfl|rfl <;> nlinarith [hq 1,hq (-1)]
  have same (k : ℝ) (hk : k = 1 ∨ k = -1) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
      (hxp : dist x p ≤ r) (hyq : dist y (q k) ≤ r) : x = y := by
    by_contra hne
    have hsum : 25.97 ≤ ‖p‖^2+‖q k‖^2 := by rcases hk with rfl|rfl <;> nlinarith [hq 1, hq (-1)]
    have hc : crossTerm p (q k) ≤ 19.094 := by
      have hs : √3 ≤ 1.733 := Real.sqrt_le_iff.mpr (by norm_num)
      unfold crossTerm dot det
      simp only [p,q,point]
      have h₀ : |(h+1)*(t+k)-t*h| ≤ 4.028 := by
        rcases hk with rfl|rfl <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
      have h₁ := mul_le_mul hs h₀ (abs_nonneg _) (by norm_num)
      rcases hk with rfl|rfl <;> nlinarith
    have hd : dist p (q k)^2 ≤ 2 := by
      rw [dist_sq_coordinates]
      rcases hk with rfl|rfl <;> norm_num [p,q,point]
    exact corner_pair hr' hr hp₂ (hq₂ k hk) hc hsum hd hp₁ (hq₁ k hk)
      (hS.outer _ hx) (hS.outer _ hy) hxp hyq (hS.sep _ hx _ hy hne)
  by_contra! hm
  rw [show point h (t-1) = q (-1) by simp [q,sub_eq_add_neg]] at hm
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ S, dist x p ≤ r := by
    by_contra! h'
    exact hm.1 ⟨hp₁,by linarith,h'⟩
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ S, dist y (q 1) ≤ r := by
    by_contra! h'
    exact hm.2.1 ⟨hq₁ 1 (Or.inl rfl),by linarith [hq₂ 1 (Or.inl rfl)],h'⟩
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ S, dist z (q (-1)) ≤ r := by
    by_contra! h'
    exact hm.2.2 ⟨hq₁ (-1) (Or.inr rfl),by linarith [hq₂ (-1) (Or.inr rfl)],h'⟩
  rw [← same 1 (Or.inl rfl) hx hy hx' hy'] at hy'
  rw [← same (-1) (Or.inr rfl) hx hz hx' hz'] at hz'
  have hd : dist (q 1) (q (-1))^2 = 4*(1:ℝ)^2 := by rw [dist_sq_coordinates]; simp [q,point]; ring
  have hmid : ‖(q 1+q (-1))/2‖^2 = h^2+t^2 := by
    rw [← dist_zero_right,dist_sq_coordinates]
    simp [q,point]
    ring
  apply end_exclusion hy' hz' hd (hS.outer _ hx) (a := 3.014^2+0.014^2)
    (by rw [hmid]; nlinarith) hr'
  · nlinarith
  · nlinarith [sq_nonneg (r^2-9)]


/-- The critical missed site, after translation and folding. Its
distance from the unrounded centre is strictly below √2 times the radius. -/
theorem Folded.miss {u v r : ℝ} (h : Folded u v) {S : Set ℂ} (ho : Owners r S)
    (hr : 17/2 ≤ r^2) (hr' : 0 < r) (hr₁ : r^2 ≤ 581/64) :
    ∃ p : Site, missed r S (grid p.1 p.2 - loc u v) := by
  have hu := h.u0
  have hv := h.v0
  have hle := h.vu
  have hu' := h.u1
  have hv' := h.v1
  by_cases hx : r^2 < (3.5-u)^2+(0.5-v)^2
  · obtain ⟨k,hk⟩ := line_miss ho hr hr' (h := 3.5-u) (t := 0.5-v)
      (by linarith) (by linarith) (by linarith) hx (Or.inl ⟨by linarith,by linarith⟩) false
    refine ⟨(4,1+k),?_⟩
    rw [show grid (4:ℤ) (1+k) - loc u v = lineSite false (3.5-u) (0.5-v) k by
      apply Complex.ext <;> simp [grid,loc,point,lineSite] <;> ring]
    exact hk
  have hq : 9 ≤ r^2 := by nlinarith
  have hV : 0.22 ≤ v := by nlinarith
  by_cases hy : r^2 < (3.5-v)^2+(0.5-u)^2
  · obtain ⟨k,hk⟩ := line_miss ho hr hr' (h := 3.5-v) (t := 0.5-u)
      (by linarith) (by linarith) (by linarith) hy (Or.inr ⟨by linarith,hq⟩) true
    refine ⟨(1+k,4),?_⟩
    rw [show grid (1+k) (4:ℤ) - loc u v = lineSite true (3.5-v) (0.5-u) k by
      apply Complex.ext <;> simp [grid,loc,point,lineSite] <;> ring]
    exact hk
  have hV' : 0.487 ≤ v := by nlinarith
  have hc := corner_miss ho hq hr' hr₁ (h := 3.5-u) (t := 0.5-v)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rcases hc with hp|hp|hp
  · refine ⟨(5,1),?_⟩
    rw [show grid 5 1 - loc u v = point (3.5-u+1) (0.5-v) by
      apply Complex.ext <;> simp [grid,loc,point] <;> ring]
    exact hp
  · refine ⟨(4,2),?_⟩
    rw [show grid 4 2 - loc u v = point (3.5-u) (0.5-v+1) by
      apply Complex.ext <;> simp [grid,loc,point] <;> ring]
    exact hp
  · refine ⟨(4,0),?_⟩
    rw [show grid 4 0 - loc u v = point (3.5-u) (0.5-v-1) by
      apply Complex.ext <;> simp [grid,loc,point] <;> ring]
    exact hp

end
end GlobalOptimality.Critical
