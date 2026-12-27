import GlobalOptimality.CriticalFrame
import GlobalOptimality.CriticalIncidences

/-! # Local capacities of the critical-shell transport -/

namespace GlobalOptimality.Critical
open Finset Real MovingArc

noncomputable section

/-- No four separated middle centres can supply a single site within
the strict travel radius. -/
theorem four_impossible {r : ℝ} (hr : 0 < r)
    (s : Finset ℂ) (h : ∀ x ∈ s, ‖x‖^2 < 2*r^2)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y) :
    s.card ≤ 3 := by
  by_contra! hcard
  obtain ⟨t,ht,htc⟩ := exists_subset_card_eq (show 4 ≤ s.card by omega)
  let f := fun z : ℂ => Classes.neighbourAngle z
  have hgap (x : ℂ) (hx : x ∈ t) (y : ℂ) (hy : y ∈ t) (hne : x ≠ y) :
      π/2 < |f x-f y| ∧ π/2 < |f x-f y+2*π| := by
    have hi := pow_le_pow_left₀ (show 0 ≤ 2*r by positivity) (hsep x (ht hx) y (ht hy) hne) 2
    rw [polar_sq,polarSq] at hi
    have hc : cos (x.arg-y.arg) < 0 := by
      by_contra! he
      nlinarith [h x (ht hx), h y (ht hy),
        mul_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)) he]
    have h' {a : ℝ} (h : cos a < 0) : π/2 < |a| := by
      by_contra! hh
      have h0 := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (by linarith [pi_pos]) hh
      rw [cos_pi_div_two,cos_abs] at h0
      exact h.not_ge h0
    exact ⟨h' (by unfold f; rw [Classes.neighbourAngle_cos]; exact hc),
      h' (by rw [cos_add_two_pi]; unfold f; rw [Classes.neighbourAngle_cos]; exact hc)⟩
  have hinj : Set.InjOn f t := by
    intro x hx y hy he
    by_contra hn
    have h' := (hgap x hx y hy hn).1
    rw [he, sub_self, abs_zero] at h'
    linarith [pi_pos]
  have hm : (t.image f).card = 4 := (card_image_iff.mpr hinj).trans htc
  let u := (t.image f).orderEmbOfFin hm
  have hue (i : Fin 4) : u i ∈ t.image f := (t.image f).orderEmbOfFin_mem hm i
  have hrange (i : Fin 4) : 0 ≤ u i ∧ u i < 2*π := by
    obtain ⟨z,_,he⟩ := mem_image.mp (hue i)
    rw [← he]
    exact Classes.neighbourAngle_range z
  have hu (i j : Fin 4) (hne : i ≠ j) : π/2 < |u i-u j| ∧ π/2 < |u i-u j+2*π| := by
    obtain ⟨x,hx,hx'⟩ := mem_image.mp (hue i)
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (hue j)
    rw [← hx',← hy']
    exact hgap x hx y hy (fun h => hne (u.injective (hx'.symm.trans ((congrArg f h).trans hy'))))
  have hl (i j : Fin 4) (hij : i < j) : π/2 < u j-u i := by
    have h1 := (hu j i hij.ne').1
    rwa [abs_of_pos (sub_pos.mpr (u.strictMono hij))] at h1
  have hwrap := (hu 0 3 (by decide)).2
  rw [abs_of_pos (by linarith [(hrange 0).1,(hrange 3).2])] at hwrap
  linarith [hl 0 1 (by decide),hl 1 2 (by decide),hl 2 3 (by decide)]

/-- Every rounded shell contact lies within the strict travel bound
measured from the actual centre. -/
theorem shell_travel {r : ℝ} (hr : 17/2 ≤ r^2) {c : ℂ} {d p : Site}
    (h : dist c (centre d) ≤ 0.36) (hp : p-d ∈ shell) :
    dist (grid p.1 p.2) c ^ 2 < 2*r^2 := by
  have hs : (halfSq (p-d):ℝ) = 50 := by exact_mod_cast (shell_mem _).mp hp
  rw [← site_sq] at hs
  have ht := dist_triangle (grid p.1 p.2) (centre d) c
  have h₁ : dist (grid p.1 p.2) (centre d) ≤ 3.536 := by nlinarith
  have h₂ : dist (grid p.1 p.2) c ≤ 3.896 := by linarith [dist_comm c (centre d)]
  nlinarith [dist_nonneg (x := grid p.1 p.2) (y := c)]

/-- Antipodal shell offsets. -/
def opposite (z : Site) : Site := (1-z.1,1-z.2)

theorem opposite_inj : Function.Injective opposite := by
  intro p q he
  ext
  · have h := congrArg Prod.fst he
    simp [opposite] at h
    exact h
  · have h := congrArg Prod.snd he
    simp [opposite] at h
    exact h

theorem opposite_mem {z : Site} (hz : z ∈ shell) : opposite z ∈ shell := by
  rw [shell_mem] at hz ⊢
  unfold halfSq opposite at *
  dsimp
  linear_combination hz

theorem opposite_site (a z : Site) :
    grid (a+z).1 (a+z).2 + grid (a+opposite z).1 (a+opposite z).2 = 2*centre a := by
  apply Complex.ext <;> simp [grid,opposite,centre,point] <;> ring

/-- At most one point in each antipodal pair can be within an
expanded large disc, since the shell centre lies outside it. -/
theorem shell_near_cap {R : ℝ} {b : ℂ} {d : Site}
    (hR : 0 ≤ R) (hd : R+0.97 < dist (centre d) b)
    (s : Finset Site) (hs : ∀ z ∈ s, z ∈ shell ∧ dist (grid (d+z).1 (d+z).2) b ≤ R+0.97) :
    s.card ≤ 6 := by
  have hsub : s ∪ s.image opposite ⊆ shell := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (hs z hz).1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact opposite_mem (hs p hp).1
  have hdis : Disjoint s (s.image opposite) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz'
    have h1 := (hs p hp).2
    have h2 := (hs _ hz).2
    have h3 := norm_add_le (grid (d+p).1 (d+p).2-b) (grid (d+opposite p).1 (d+opposite p).2-b)
    rw [show grid (d+p).1 (d+p).2-b+ (grid (d+opposite p).1 (d+opposite p).2-b) =
      2*(centre d-b) by linear_combination opposite_site d p, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at h3
    linarith
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_image_of_injective _ opposite_inj,shell_card] at h
  omega

end
end GlobalOptimality.Critical
