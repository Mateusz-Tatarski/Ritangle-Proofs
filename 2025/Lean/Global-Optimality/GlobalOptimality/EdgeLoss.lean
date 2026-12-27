import GlobalOptimality.Grants

/-! # Charging a directed edge to its unused grants -/

namespace GlobalOptimality.FinalDensity
open Finset
open scoped Classical
noncomputable section

variable {A : Arrangement} {r : ℝ} {E : Type*} [Fintype E]

/-- The two offsets are measured relative to the same source face.
Each ordered pair of adjacent middle centres occurs at most twice. -/
structure GrantEdges (A : Arrangement) (r : ℝ) (E : Type*) [Fintype E] where
  src : E → Fin A.orbitCount
  dst : E → Fin A.orbitCount
  start : E → Period
  stop : E → Period
  radius : ∀ e, A.radius (src e) = r
  distinct : ∀ e, (src e, start e) ≠ (dst e, stop e)
  multiplicity : ∀ i j d,
    (univ.filter (fun e => src e = i ∧ dst e = j ∧ stop e - start e = d)).card ≤ 2

namespace GrantEdges

variable (H : GrantEdges A r E)

def source (e : E) (g : Period) : DiscAddress A :=
  ⟨H.src e, (g+H.start e).1, (g+H.start e).2⟩

def target (e : E) (g : Period) : DiscAddress A :=
  ⟨H.dst e, (g+H.stop e).1, (g+H.stop e).2⟩

def neighbor (e : E) (g : Period) : DiscAddress A :=
  ⟨H.dst e, (g+(H.stop e-H.start e)).1, (g+(H.stop e-H.start e)).2⟩

theorem source_eq (e : E) (g : Period) :
    H.source e (g-H.start e) = ⟨H.src e,g.1,g.2⟩ := by
  rw [source, sub_add_cancel]

theorem target_eq (e : E) (g : Period) :
    H.target e (g-H.start e) = H.neighbor e g := by
  rw [target, neighbor, show g-H.start e+H.stop e = g+(H.stop e-H.start e) by abel]

theorem different (e : E) (g : Period) : H.source e g ≠ H.target e g := by
  intro h
  apply H.distinct e
  have h₁ : g+H.start e = g+H.stop e :=
    Prod.ext (congrArg DiscAddress.i h) (congrArg DiscAddress.j h)
  exact Prod.ext (congrArg DiscAddress.index h) (add_left_cancel h₁)

def cost (G : Grants A r) (μ : ℝ) (e : E) (g : Period) :=
  ((G.lossSites (H.source e g) (H.target e g)).card : ℝ) / (2*μ)

theorem cost_bounded (G : Grants A r) (μ : ℝ) (e : E) :
    ∃ M, ∀ g, |H.cost G μ e g| ≤ M := by
  refine ⟨Real.pi*(1.02*r+Real.sqrt (1/2))^2 / |2*μ|, fun g => ?_⟩
  rw [cost, abs_div, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have hsub : G.lossSites (H.source e g) (H.target e g) ⊆
      discSiteFinset (H.source e g).position (1.02*r) := by
    intro z hz
    rw [mem_discSiteFinset, dist_comm]
    exact G.outer _ _ (G.loss_mem.mp hz).1
  have hr := G.pos
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (discSiteFinset_card_le_tile_area _ (by positivity))

theorem cost_fiber (G : Grants A r) (μ : ℝ) (hμ : 0 < μ) (i : Fin A.orbitCount)
    (g : Period) (d : DiscAddress A) :
    (∑ e ∈ (univ.filter fun e => H.src e = i).filter (fun e => H.neighbor e g = d),
      H.cost G μ e (g-H.start e)) ≤
    ((G.lossSites ⟨i,g.1,g.2⟩ d).card : ℝ)/μ := by
  let t := (univ.filter fun e => H.src e = i).filter (fun e => H.neighbor e g = d)
  have h₁ : t.card ≤ 2 := by
    apply le_trans (card_le_card _) (H.multiplicity i d.index ((d.i,d.j)-g))
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    have h : g+(H.stop e-H.start e) = (d.i,d.j) :=
      Prod.ext (congrArg DiscAddress.i hd) (congrArg DiscAddress.j hd)
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2,congrArg DiscAddress.index hd,
      by rw [← h, add_sub_cancel_left]⟩
  let v := ((G.lossSites ⟨i,g.1,g.2⟩ d).card : ℝ)/(2*μ)
  calc
    _ = ∑ _e ∈ t, v := by
      apply sum_congr rfl
      intro e he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      rw [cost, H.source_eq, H.target_eq, (mem_filter.mp he).2, hd]
    _ = (t.card:ℝ)*v := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2*v := mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (by unfold v; positivity)
    _ = _ := by unfold v; field_simp

theorem cost_vertex (G : Grants A r) (μ : ℝ) (hμ : 0 < μ)
    (i : Fin A.orbitCount) (g : Period) :
    (∑ e, if H.src e = i then H.cost G μ e (g-H.start e) else 0) ≤
      ((G.sites ⟨i,g.1,g.2⟩).card - (G.reserved ⟨i,g.1,g.2⟩).card : ℝ)/μ := by
  let s := univ.filter (fun e => H.src e = i)
  let adj := s.image (fun e => H.neighbor e g)
  have hn : ∀ d ∈ adj, DiscAddress.mk i g.1 g.2 ≠ d := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    have h := H.different e (g-H.start e)
    rw [H.source_eq, H.target_eq, (mem_filter.mp he).2] at h
    exact h
  rw [← sum_filter, ← sum_fiberwise_of_maps_to
    (g := fun e => H.neighbor e g) (t := adj) (fun e he => mem_image_of_mem _ he)]
  apply (sum_le_sum fun d _ => H.cost_fiber G μ hμ i g d).trans
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ hμ.le
  rw [← Nat.cast_sum, le_sub_iff_add_le']
  exact_mod_cast G.owner_loss_bound i g adj hn

end GrantEdges
end
end GlobalOptimality.FinalDensity
