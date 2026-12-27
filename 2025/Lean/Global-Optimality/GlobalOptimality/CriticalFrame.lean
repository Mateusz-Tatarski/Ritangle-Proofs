import GlobalOptimality.CriticalMiss
import GlobalOptimality.CriticalCharge

/-! # Translating the critical local proofs to actual lattice coordinates -/

namespace GlobalOptimality.Critical
open MovingArc Complex Finset
open scoped ComplexConjugate

noncomputable section

def nearest (z : ℂ) : Site := (⌊z.re⌋,⌊z.im⌋)

theorem nearest_bounds (z : ℂ) :
    |(z-centre (nearest z)).re| ≤ 1/2 ∧ |(z-centre (nearest z)).im| ≤ 1/2 := by
  simp only [nearest,centre,point,Complex.sub_re,Complex.sub_im]
  exact ⟨abs_le.mpr ⟨by linarith [Int.floor_le z.re],by linarith [Int.lt_floor_add_one z.re]⟩,
    abs_le.mpr ⟨by linarith [Int.floor_le z.im],by linarith [Int.lt_floor_add_one z.im]⟩⟩

theorem fold_frame (z : ℂ) :
    ∃ (F : Frame) (u v : ℝ), 0 ≤ v ∧ v ≤ u ∧
      u ≤ max |z.re| |z.im| ∧ F.send z = point u v := by
  rcases le_total 0 z.re with hx|hx <;> rcases le_total 0 z.im with hy|hy
  · rcases le_total z.im z.re with h|h
    · exact ⟨⟨1,1,by simp,by simp⟩,z.re,z.im,hy,h,
        (le_abs_self _).trans (le_max_left _ _),by apply Complex.ext <;> simp [Frame.send,Frame.orient,point]⟩
    · exact ⟨⟨I,-1,by simp,by simp⟩,z.im,z.re,hx,h,
        (le_abs_self _).trans (le_max_right _ _),by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,point]⟩
  · rcases le_total (-z.im) z.re with h|h
    · exact ⟨⟨1,-1,by simp,by simp⟩,z.re,-z.im,by linarith,h,
        (le_abs_self _).trans (le_max_left _ _),by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,point]⟩
    · exact ⟨⟨I,1,by simp,by simp⟩,-z.im,z.re,hx,h,
        (neg_le_abs _).trans (le_max_right _ _),by apply Complex.ext <;> simp [Frame.send,Frame.orient,point]⟩
  · rcases le_total z.im (-z.re) with h|h
    · exact ⟨⟨-1,-1,by simp,by simp⟩,-z.re,z.im,hy,h,
        (neg_le_abs _).trans (le_max_left _ _),by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,point]⟩
    · exact ⟨⟨-I,1,by simp,by simp⟩,z.im,-z.re,by linarith,h,
        (le_abs_self _).trans (le_max_right _ _),by apply Complex.ext <;> simp [Frame.send,Frame.orient,point]⟩
  · rcases le_total (-z.im) (-z.re) with h|h
    · exact ⟨⟨-1,1,by simp,by simp⟩,-z.re,-z.im,by linarith,h,
        (neg_le_abs _).trans (le_max_left _ _),by apply Complex.ext <;> simp [Frame.send,Frame.orient,point]⟩
    · exact ⟨⟨-I,-1,by simp,by simp⟩,-z.im,-z.re,by linarith,h,
        (neg_le_abs _).trans (le_max_right _ _),by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,point]⟩

def transformed (F : Frame) (a : Site) (z : ℂ) : ℂ := centre 0 + F.send (z-centre a)

theorem transformed_dist (F : Frame) (a : Site) (z w : ℂ) :
    dist (transformed F a z) (transformed F a w) = dist z w := by
  rw [transformed,transformed,dist_add_left,dist_eq_norm, ← F.send_sub,F.send_norm,
    sub_sub_sub_cancel_right,dist_eq_norm]

theorem folded_frame (c : ℂ) (hc : 0.36 < dist c (centre (nearest c))) :
    ∃ (F : Frame) (u v : ℝ), Folded u v ∧ transformed F (nearest c) c = loc u v := by
  let z := c-centre (nearest c)
  obtain ⟨F,u,v,hv,hle,hu,he⟩ := fold_frame z
  have hu' : u ≤ 1/2 := hu.trans (max_le (nearest_bounds c).1 (nearest_bounds c).2)
  have h0 : 0.36^2 < u^2+v^2 := by
    have h := pow_lt_pow_left₀ hc (by norm_num) (by decide : 2 ≠ 0)
    rw [dist_eq_norm,← F.send_norm,he,← dist_zero_right,dist_sq_coordinates] at h
    simpa [point] using h
  refine ⟨F,u,v,⟨hv,hle,hu',h0⟩,?_⟩
  unfold transformed
  rw [show c-centre (nearest c) = z from rfl,he]
  apply Complex.ext <;> simp [loc,centre,point]

theorem to_grid (F : Frame) (a p : Site) :
    ∃ q : Site, transformed F a (grid p.1 p.2) = grid q.1 q.2 := by
  let x := p.1-a.1
  let y := p.2-a.2
  have he : grid p.1 p.2-centre a = point (x-1/2) (y-1/2) := by
    apply Complex.ext <;> simp [grid,centre,point,x,y] <;> ring
  rw [transformed,he]
  rcases F.he with he|he|he|he <;> rcases F.hs with hs|hs
  · exact ⟨(x,y), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]⟩
  · exact ⟨(x,1-y), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(1-y,x), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(y,x), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]⟩
  · exact ⟨(1-x,1-y), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]; all_goals ring⟩
  · exact ⟨(1-x,y), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(y,1-x), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(1-y,1-x), by apply Complex.ext <;> norm_num [Frame.send,Frame.orient,he,hs,grid,point,centre]; all_goals ring⟩

theorem from_grid (F : Frame) (a q : Site) :
    ∃ p : Site, transformed F a (grid p.1 p.2) = grid q.1 q.2 := by
  let x := q.1
  let y := q.2
  rcases F.he with he|he|he|he <;> rcases F.hs with hs|hs
  · exact ⟨(a.1+x,a.2+y), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]⟩
  · exact ⟨(a.1+x,a.2+1-y), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(a.1+y,a.2+1-x), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(a.1+y,a.2+x), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]⟩
  · exact ⟨(a.1+1-x,a.2+1-y), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]; all_goals ring⟩
  · exact ⟨(a.1+1-x,a.2+y), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(a.1+1-y,a.2+x), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]; ring⟩
  · exact ⟨(a.1+1-y,a.2+1-x), by apply Complex.ext <;> norm_num [x,y,transformed,Frame.send,Frame.orient,he,hs,grid,point,centre]; all_goals ring⟩


theorem unrounded_miss {r : ℝ} (hr : 17/2 ≤ r^2) (hr' : 0 < r) (hr₁ : r^2 ≤ 581/64)
    {c : ℂ} (hc : 0.36 < dist c (centre (nearest c))) {S : Set ℂ} (ho : Owners r S) :
    ∃ p : Site, missed r S (grid p.1 p.2 - c) := by
  obtain ⟨F,u,v,hfold,he⟩ := folded_frame c hc
  let T := F.send '' S
  have hT : Owners r T := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      rw [F.send_norm]
      exact ho.outer x hx
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
      rw [dist_eq_norm,← F.send_sub,F.send_norm,← dist_eq_norm]
      exact ho.sep x hx y hy (ne_of_apply_ne F.send hne)
  obtain ⟨q,hq⟩ := hfold.miss hT hr hr' hr₁
  obtain ⟨p,hp⟩ := from_grid F (nearest c) q
  have hq' : grid q.1 q.2-loc u v = F.send (grid p.1 p.2-c) := by
    rw [← hp,← he,transformed,transformed,add_sub_add_left_eq_sub,← F.send_sub,sub_sub_sub_cancel_right]
  rw [hq'] at hq
  refine ⟨p,?_,?_,?_⟩
  · simpa only [F.send_norm] using hq.1
  · simpa only [F.send_norm] using hq.2.1
  · intro x hx
    have h := hq.2.2 (F.send x) ⟨x,hx,rfl⟩
    rwa [dist_eq_norm,← F.send_sub,F.send_norm,← dist_eq_norm] at h

theorem to_centre (F : Frame) (a d : Site) :
    ∃ e : Site, transformed F a (centre d) = centre e := by
  have he : centre d-centre a = grid (d.1-a.1) (d.2-a.2) := by
    apply Complex.ext <;> simp [centre,grid,point]
  obtain ⟨x,y,h⟩ := F.send_grid (d.1-a.1) (d.2-a.2)
  refine ⟨(x,y),?_⟩
  rw [transformed,he,h]
  apply Complex.ext <;> simp [centre,grid,point,add_comm]

theorem grid_map_inj (F : Frame) (a : Site) (f : Site → Site)
    (hf : ∀ p, transformed F a (grid p.1 p.2) = grid (f p).1 (f p).2) :
    Function.Injective f := by
  intro p q he
  have h := transformed_dist F a (grid p.1 p.2) (grid q.1 q.2)
  rw [hf,hf,he,dist_self] at h
  have he' := dist_eq_zero.mp h.symm
  have hx := congrArg Complex.re he'
  have hy := congrArg Complex.im he'
  simp [grid,point] at hx hy
  exact Prod.ext hx hy

theorem centre_map_inj (F : Frame) (a : Site) (f : Site → Site)
    (hf : ∀ p, transformed F a (centre p) = centre (f p)) :
    Function.Injective f := by
  intro p q he
  have h := transformed_dist F a (centre p) (centre q)
  rw [hf,hf,he,dist_self] at h
  have he' := dist_eq_zero.mp h.symm
  have hx := congrArg Complex.re he'
  have hy := congrArg Complex.im he'
  simp [centre,point] at hx hy
  exact Prod.ext hx hy

theorem relative_sq (F : Frame) (a p d : Site) (q e : Site)
    (hp : transformed F a (grid p.1 p.2) = grid q.1 q.2)
    (hd : transformed F a (centre d) = centre e) : halfSq (q-e) = halfSq (p-d) := by
  have h := transformed_dist F a (grid p.1 p.2) (centre d)
  rw [hp,hd] at h
  have he : (halfSq (q-e):ℝ) = (halfSq (p-d):ℝ) := by rw [← site_sq, ← site_sq,h]
  exact_mod_cast he


theorem unrounded_charge {r : ℝ} (hr : 17/2 ≤ r^2) (hr' : 0 < r) (hr₁ : r^2 ≤ 581/64)
    {c : ℂ} (hc : 0.36 < dist c (centre (nearest c))) (sites s : Finset Site)
    (owner : Site → ℂ)
    (hF : ∀ p ∈ sites, dist (grid p.1 p.2) c ≤ r)
    (hout : ∀ p ∈ sites, ∀ d ∈ s, p-d ∉ grant)
    (hround : ∀ d ∈ s, dist (owner d) (centre d) ≤ 0.36)
    (hsep : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → 2*r ≤ dist (owner d) (owner e))
    (hsep' : ∀ d ∈ s, 2*r ≤ dist c (owner d)) :
    2*sites.card + ∑ d ∈ s, shellHits sites d ≤ 69 := by
  obtain ⟨F,u,v,hfold,he⟩ := folded_frame c hc
  let a := nearest c
  choose f hf using to_grid F a
  choose g hg using to_centre F a
  have hf' := grid_map_inj F a f hf
  have hg' := centre_map_inj F a g hg
  let t := fun d => transformed F a (owner (Function.invFun g d))
  have ht (d : Site) : t (g d) = transformed F a (owner d) := by
    unfold t
    rw [Function.leftInverse_invFun hg']
  have h : 2*(sites.image f).card + ∑ e ∈ s.image g, shellHits (sites.image f) e ≤ 69 := by
    apply hfold.charge hr' hr hr₁ _ _ t
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      rw [← hf, ← he, transformed_dist]
      exact hF q hq
    · intro p hp d hd
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨e,he',rfl⟩ := mem_image.mp hd
      rw [grant_mem, relative_sq F a q e _ _ (hf q) (hg e), ← grant_mem]
      exact hout q hq e he'
    · intro d hd
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
      rw [ht,← hg,transformed_dist]
      exact hround q hq
    · intro d hd e he' hne
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      obtain ⟨q,hq,rfl⟩ := mem_image.mp he'
      rw [ht,ht,transformed_dist]
      exact hsep p hp q hq (ne_of_apply_ne g hne)
    · intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      rw [ht, ← he, transformed_dist]
      exact hsep' p hp
  rw [card_image_of_injective _ hf',sum_image hg'.injOn] at h
  have hcount (d : Site) : shellHits (sites.image f) (g d) = shellHits sites d := by
    have h0 : (sites.image f).filter (fun p => p-g d ∈ shell) =
        (sites.filter fun p => p-d ∈ shell).image f := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp,hshell⟩ := mem_filter.mp hp
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        rw [shell_mem,relative_sq F a q d _ _ (hf q) (hg d),← shell_mem] at hshell
        exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hshell⟩,rfl⟩
      · intro hp
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        obtain ⟨hq,hshell⟩ := mem_filter.mp hq
        rw [shell_mem,← relative_sq F a q d _ _ (hf q) (hg d),← shell_mem] at hshell
        exact mem_filter.mpr ⟨mem_image_of_mem f hq,hshell⟩
    rw [shellHits,h0,card_image_of_injective _ hf']
    rfl
  simp only [hcount] at h
  exact h

end
end GlobalOptimality.Critical
