module

public import Ritangle2020.FaceBoundary

@[expose] public section

/-! A finite union of simple loops has no edges outside its cycles. -/
namespace Ritangle2020.Excursions
open Set

/-- Each edge is contained in a simple closed Lipschitz curve in the graph. -/
def CyclicGraph (G : Set Plane) : Prop :=
  ∃ E : Set Arc, E.Finite ∧ G = ⋃ A ∈ E, A.trace ∧
    E.Pairwise (fun A B => Disjoint A.core B.trace) ∧
    ∀ A ∈ E, ∃ B : Arc, B.γ B.l = B.γ B.r ∧ A.trace ⊆ B.trace ∧ B.trace ⊆ G

theorem CyclicGraph.embedded {G : Set Plane} (hg : CyclicGraph G) : EmbeddedGraph G := by
  obtain ⟨E,hE,he,hd,_⟩ := hg
  exact ⟨E,hE,he,hd⟩

/-- Deleting one point from a simple loop leaves a path-connected set. -/
theorem Arc.loop_delete_path (B : Arc) (he : B.γ B.l = B.γ B.r) (x : Plane) :
    IsPathConnected (B.trace \ {x}) := by
  by_cases hx : x ∈ B.trace
  · obtain ⟨u,hu,rfl⟩ := hx
    by_cases h : B.γ u = B.γ B.l
    · have eq : B.trace \ {B.γ u} = B.core := by
        rw [h,B.trace_eq]
        ext y
        constructor
        · rintro ⟨hy,hy'⟩
          exact hy.resolve_right (by rintro (rfl|rfl); exact hy' rfl; exact hy' he.symm)
        · rintro ⟨t,ht,rfl⟩
          exact ⟨Or.inl ⟨t,ht,rfl⟩,fun e => ht.1.ne' (B.inj (Ioo_subset_Ico_self ht)
            (left_mem_Ico.mpr B.lt) e)⟩
      rw [eq]
      exact ((convex_Ioo B.l B.r).isPathConnected (nonempty_Ioo.mpr B.lt)).image' (B.cont.mono Ioo_subset_Icc_self)
    have hu' : u ∈ Ioo B.l B.r := ⟨hu.1.lt_of_ne (fun e => h (congrArg B.γ e.symm)),
      hu.2.lt_of_ne (fun e => h ((congrArg B.γ e).trans he.symm))⟩
    have eq : B.trace \ {B.γ u} = B.γ '' Ico B.l u ∪ B.γ '' Ioc u B.r := by
      ext y
      constructor
      · rintro ⟨⟨t,ht,rfl⟩,ht'⟩
        rcases lt_or_gt_of_ne (show t ≠ u from fun e => ht' (congrArg B.γ e)) with hlt|hlt
        · exact Or.inl ⟨t,⟨ht.1,hlt⟩,rfl⟩
        · exact Or.inr ⟨t,⟨hlt,ht.2⟩,rfl⟩
      · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
        · exact ⟨⟨t,⟨ht.1,ht.2.le.trans hu.2⟩,rfl⟩,fun e => ht.2.ne
            (B.inj ⟨ht.1,ht.2.trans hu'.2⟩ (Ioo_subset_Ico_self hu') e)⟩
        · refine ⟨⟨t,⟨hu.1.trans ht.1.le,ht.2⟩,rfl⟩,fun e => ?_⟩
          rcases ht.2.eq_or_lt with h'|h'
          · exact h (e.symm.trans ((congrArg B.γ h').trans he.symm))
          · exact ht.1.ne' (B.inj ⟨hu.1.trans ht.1.le,h'⟩ (Ioo_subset_Ico_self hu') e)
    rw [eq]
    have h₁ := ((convex_Ico B.l u).isPathConnected ⟨_,left_mem_Ico.mpr hu'.1⟩).image'
      (B.cont.mono fun _ ht => ⟨ht.1,ht.2.le.trans hu.2⟩)
    have h₂ := ((convex_Ioc u B.r).isPathConnected ⟨_,right_mem_Ioc.mpr hu'.2⟩).image'
      (B.cont.mono fun _ ht => ⟨hu.1.trans ht.1.le,ht.2⟩)
    exact h₁.union h₂ ⟨B.γ B.l,⟨_,left_mem_Ico.mpr hu'.1,rfl⟩,⟨_,right_mem_Ioc.mpr hu'.2,he.symm⟩⟩
  · rw [sdiff_singleton_eq_self hx]
    exact B.pathConnected

theorem Arc.loop_delete (B : Arc) (he : B.γ B.l = B.γ B.r) (x : Plane) :
    IsPreconnected (B.trace \ {x}) :=
  (B.loop_delete_path he x).isConnected.isPreconnected

private theorem triple {G : Set Plane} {A B : Arc} {u v : ℝ}
    (ho : IsOpen (G \ A.γ '' Ioo u v)ᶜ)
    (hB : B.trace ⊆ G) (hb : B.γ B.l = B.γ B.r)
    (hm : (A.γ '' Ioo u v ∩ B.trace).Nonempty) :
    ∃ s t r : ℝ, u < s ∧ s < t ∧ t < r ∧ r < v ∧
      A.γ s ∈ B.trace ∧ A.γ t ∈ B.trace ∧ A.γ r ∈ B.trace := by
  obtain ⟨_,hx,b,hb',rfl⟩ := hm
  have h : ∃ b ∈ Ico B.l B.r, B.γ b ∈ A.γ '' Ioo u v := by
    rcases hb'.2.eq_or_lt with e|e
    · rw [e,← hb] at hx
      exact ⟨_,left_mem_Ico.mpr B.lt,hx⟩
    · exact ⟨_,⟨hb'.1,e⟩,hx⟩
  obtain ⟨b,hb',hx⟩ := h
  have hn := B.cont b (Ico_subset_Icc_self hb')
    (ho.mem_nhds (show B.γ b ∈ (G \ A.γ '' Ioo u v)ᶜ from fun h => h.2 hx))
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let δ := min ε (B.r-b) / 3
  have hδ : 0 < δ := div_pos (lt_min hε (sub_pos.mpr hb'.2)) (by norm_num)
  have hδ' : 3 * δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (B.r-b)]
  have hδ'' : 3 * δ ≤ B.r-b := by dsimp [δ]; linarith [min_le_right ε (B.r-b)]
  have h (t : ℝ) (ht : b ≤ t) (ht' : t ≤ b+2*δ) :
      t ∈ Ico B.l B.r ∧ B.γ t ∈ A.γ '' Ioo u v := by
    have ht'' : t ∈ Ico B.l B.r := ⟨hb'.1.trans ht,by linarith⟩
    refine ⟨ht'',?_⟩
    have h := hε' ⟨by rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht)]; linarith,
      Ico_subset_Icc_self ht''⟩
    by_contra hy
    exact h ⟨hB ⟨t,Ico_subset_Icc_self ht'',rfl⟩,hy⟩
  obtain ⟨h₁,s,hs,es⟩ := h b le_rfl (by linarith)
  obtain ⟨h₂,t,ht,et⟩ := h (b+δ) (by linarith) (by linarith)
  obtain ⟨h₃,r,hr,er⟩ := h (b+2*δ) (by linarith) le_rfl
  have hs' : A.γ s ∈ B.trace := ⟨b,Ico_subset_Icc_self h₁,es.symm⟩
  have ht' : A.γ t ∈ B.trace := ⟨_,Ico_subset_Icc_self h₂,et.symm⟩
  have hr' : A.γ r ∈ B.trace := ⟨_,Ico_subset_Icc_self h₃,er.symm⟩
  have n₁ : s ≠ t := fun e => (show b ≠ b+δ by linarith)
    (B.inj h₁ h₂ (es.symm.trans ((congrArg A.γ e).trans et)))
  have n₂ : s ≠ r := fun e => (show b ≠ b+2*δ by linarith)
    (B.inj h₁ h₃ (es.symm.trans ((congrArg A.γ e).trans er)))
  have n₃ : t ≠ r := fun e => (show b+δ ≠ b+2*δ by linarith)
    (B.inj h₂ h₃ (et.symm.trans ((congrArg A.γ e).trans er)))
  grind

/-- A simple cycle in a graph that meets the interior of an edge
contains the entire edge. -/
private theorem edge_in_cycle {G : Set Plane} {E : Set Arc} (hE : E.Finite)
    (he : G = ⋃ A ∈ E, A.trace) (hd : E.Pairwise (fun A B => Disjoint A.core B.trace))
    {A B : Arc} (hA : A ∈ E) (hB : B.trace ⊆ G) (hb : B.γ B.l = B.γ B.r)
    (hm : (A.core ∩ B.trace).Nonempty) : A.trace ⊆ B.trace := by
  have hi : A.core ⊆ B.trace := by
    rintro _ ⟨y,hy,rfl⟩
    by_contra hn
    obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := hm
    have h : ∃ u v : ℝ, A.l ≤ u ∧ v ≤ A.r ∧ u < v ∧
        (A.γ '' Ioo u v ∩ B.trace).Nonempty ∧ (u = y ∨ v = y) := by
      rcases lt_trichotomy x y with h|h|h
      · exact ⟨A.l,y,le_rfl,hy.2.le,hy.1,⟨_,⟨x,⟨hx.1,h⟩,rfl⟩,hx'⟩,Or.inr rfl⟩
      · exact (hn (h ▸ hx')).elim
      · exact ⟨y,A.r,hy.1.le,le_rfl,hy.2,⟨_,⟨x,⟨h,hx.2⟩,rfl⟩,hx'⟩,Or.inl rfl⟩
    obtain ⟨u,v,hu,hv,huv,hm,hy'⟩ := h
    obtain ⟨s,t,r,hs,ht,hr,hr',hs',ht',hr''⟩ :=
      triple (open_subarc hE he hd hA hu hv huv) hB hb hm
    have inj (p q : ℝ) (hp : p ∈ Ioo A.l A.r) (hq : q ∈ Ioo A.l A.r)
        (e : A.γ p = A.γ q) : p = q :=
      A.inj (Ioo_subset_Ico_self hp) (Ioo_subset_Ico_self hq) e
    have hs₁ : s ∈ Ioo A.l A.r := ⟨hu.trans_lt hs,ht.trans (hr.trans (hr'.trans_le hv))⟩
    have ht₁ : t ∈ Ioo A.l A.r := ⟨hs₁.1.trans ht,hr.trans (hr'.trans_le hv)⟩
    have hr₁ : r ∈ Ioo A.l A.r := ⟨ht₁.1.trans hr,hr'.trans_le hv⟩
    have hs₂ : A.γ s ∈ B.trace \ {A.γ t} :=
      ⟨hs',fun e => ht.ne (inj _ _ hs₁ ht₁ e)⟩
    have hr₂ : A.γ r ∈ B.trace \ {A.γ t} :=
      ⟨hr'',fun e => hr.ne' (inj _ _ hr₁ ht₁ e)⟩
    have hsep (l w : ℝ) (hl : A.l ≤ l) (hw : w ≤ A.r) (hlw : l < w)
        (hl' : A.γ l ∉ B.trace \ {A.γ t}) (hw' : A.γ w ∉ B.trace \ {A.γ t})
        (hpt : (B.trace \ {A.γ t} ∩ A.γ '' Ioo l w).Nonempty) :
        B.trace \ {A.γ t} ⊆ A.γ '' Ioo l w := by
      let U := (G \ A.γ '' Ioo l w)ᶜ
      let V := (A.γ '' Icc l w)ᶜ
      have ho : IsOpen U := open_subarc hE he hd hA hl hw hlw
      have hc : IsOpen V :=
        (isCompact_Icc.image_of_continuousOn (A.cont.mono (Icc_subset_Icc hl hw))).isClosed.isOpen_compl
      have hmid {z : Plane} (hz : z ∈ B.trace \ {A.γ t}) (h : z ∈ A.γ '' Icc l w) :
          z ∈ A.γ '' Ioo l w := by
        obtain ⟨q,hq,rfl⟩ := h
        exact ⟨q,⟨hq.1.lt_of_ne (fun e => hl' (e ▸ hz)),
          hq.2.lt_of_ne (fun e => hw' (e ▸ hz))⟩,rfl⟩
      have hcover : B.trace \ {A.γ t} ⊆ U ∪ V := by
        rintro z hz
        by_cases h : z ∈ A.γ '' Icc l w
        · exact Or.inl (fun h' => h'.2 (hmid hz h))
        · exact Or.inr h
      have hpt' : (B.trace \ {A.γ t} ∩ U).Nonempty := by
        obtain ⟨z,hz,hz'⟩ := hpt
        exact ⟨z,hz,fun h => h.2 hz'⟩
      intro z hz
      by_contra hz'
      obtain ⟨p,hp,hpu,hpv⟩ := B.loop_delete hb _ U V ho hc hcover hpt'
        ⟨z,hz,fun h => hz' (hmid hz h)⟩
      have h : p ∈ A.γ '' Ioo l w := by_contra fun h => hpu ⟨hB hp.1,h⟩
      exact hpv (image_mono Ioo_subset_Icc_self h)
    rcases hy' with rfl|rfl
    · obtain ⟨q,hq,eq⟩ := hsep u t hu ht₁.2.le (hs.trans ht) (fun h => hn h.1)
        (fun h => h.2 rfl) ⟨_,hs₂,s,⟨hs,ht⟩,rfl⟩ hr₂
      exact (hq.2.trans hr).ne' (inj _ _ hr₁ (Ioo_subset_Ioo hu ht₁.2.le hq) eq.symm)
    · obtain ⟨q,hq,eq⟩ := hsep t v ht₁.1.le hv (hr.trans hr') (fun h => h.2 rfl)
        (fun h => hn h.1) ⟨_,hr₂,r,⟨hr,hr'⟩,rfl⟩ hs₂
      exact (ht.trans hq.1).ne (inj _ _ hs₁ (Ioo_subset_Ioo ht₁.1.le hv hq) eq.symm)
  have hc := B.compact.isClosed
  rw [Arc.trace,← closure_Ioo A.lt.ne]
  exact (ContinuousOn.image_closure (s := Ioo A.l A.r)
    (show ContinuousOn A.γ (closure (Ioo A.l A.r)) by rw [closure_Ioo A.lt.ne]; exact A.cont)).trans
    (closure_minimal hi hc)

/-- A simple loop in an embedded graph is a union of whole edges.
Any points missed by those edges would lie among the finitely many
vertices, yet their preimage would contain a nonempty open interval. -/
theorem loop_edges {G : Set Plane} {E : Set Arc} (hE : E.Finite)
    (he : G = ⋃ A ∈ E, A.trace) (hd : E.Pairwise (fun A B => Disjoint A.core B.trace))
    {B : Arc} (hB : B.trace ⊆ G) (hb : B.γ B.l = B.γ B.r) :
    B.trace = ⋃ A ∈ E, ⋃ _ : A.trace ⊆ B.trace, A.trace := by
  let H := ⋃ A ∈ E, ⋃ _ : A.trace ⊆ B.trace, A.trace
  let V := ⋃ A ∈ E, A.ends
  have hv : V.Finite := hE.biUnion fun _ _ => (finite_singleton _).insert _
  have hc : IsClosed H :=
    hE.isClosed_biUnion fun A _ => isClosed_iUnion_of_finite fun _ => A.compact.isClosed
  have hsub : B.trace \ H ⊆ V := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨A,hA,hx''⟩ := mem_iUnion₂.mp (he ▸ hB hx)
    rw [Arc.trace_eq] at hx''
    rcases hx'' with hm|hm
    · have hs := edge_in_cycle hE he hd hA hB hb ⟨x,hm,hx⟩
      exact (hx' (mem_iUnion₂.mpr ⟨A,hA,mem_iUnion.mpr ⟨hs,by
        rw [Arc.trace_eq]
        exact Or.inl hm⟩⟩)).elim
    · exact mem_iUnion₂.mpr ⟨A,hA,hm⟩
  apply Subset.antisymm
  · rintro _ ⟨b,hb',rfl⟩
    by_contra hn
    have h : ∃ b ∈ Ico B.l B.r, B.γ b ∉ H := by
      rcases hb'.2.eq_or_lt with e|e
      · rw [e,← hb] at hn
        exact ⟨_,left_mem_Ico.mpr B.lt,hn⟩
      · exact ⟨_,⟨hb'.1,e⟩,hn⟩
    obtain ⟨b,hb',hn⟩ := h
    obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhdsWithin_iff.mp
      (B.cont b (Ico_subset_Icc_self hb') (hc.isOpen_compl.mem_nhds hn))
    apply (B.marks_finite hv).not_infinite
    apply (Ioo_infinite (show b < b + min ε (B.r-b) by
      linarith [lt_min hε (sub_pos.mpr hb'.2)])).mono
    intro t ht
    have ht' : t ∈ Icc B.l B.r := ⟨hb'.1.trans ht.1.le,by linarith [ht.2,min_le_right ε (B.r-b)]⟩
    exact ⟨ht',hsub ⟨⟨t,ht',rfl⟩,hε' ⟨by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2,min_le_left ε (B.r-b)],ht'⟩⟩⟩
  · intro x hx
    obtain ⟨A,_,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hs,hx⟩ := mem_iUnion.mp hx
    exact hs hx

theorem EmbeddedGraph.cyclic {G : Set Plane} (hg : EmbeddedGraph G)
    (h : ∀ x ∈ G, ∃ B : Arc, B.γ B.l = B.γ B.r ∧ x ∈ B.trace ∧ B.trace ⊆ G) :
    CyclicGraph G := by
  obtain ⟨E,hE,he,hd⟩ := hg
  refine ⟨E,hE,he,hd,?_⟩
  intro A hA
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr A.lt
  have hx : A.γ t ∈ G := he.symm ▸ mem_iUnion₂.mpr ⟨A,hA,t,Ioo_subset_Icc_self ht,rfl⟩
  obtain ⟨B,hb,hx',hB⟩ := h _ hx
  exact ⟨B,hb,edge_in_cycle hE he hd hA hB hb ⟨_,⟨t,ht,rfl⟩,hx'⟩,hB⟩

/-- A trapezoidal coordinate wave. The second coordinate of the
rectangular loop is shifted by one quarter of the period. -/
noncomputable def wave (t : ℝ) := max 0 (min 1 (min t (3-t)))

private theorem wave_lip : LipschitzWith 1 wave := by
  have h : LipschitzWith 1 (fun t : ℝ => 3-t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,Real.dist_eq,show 3-u-(3-v) = v-u by ring, NNReal.coe_one,one_mul,abs_sub_comm v u]
  simpa only [wave,max_self,id_eq] using! ((LipschitzWith.id.min h).const_min 1).const_max 0

private theorem wave_values (t : ℝ) :
    (0 ≤ t → t ≤ 1 → wave t = t) ∧
    (1 ≤ t → t ≤ 2 → wave t = 1) ∧
    (2 ≤ t → t ≤ 3 → wave t = 3-t) ∧
    (t ≤ 0 ∨ 3 ≤ t → wave t = 0) := by
  unfold wave
  grind

noncomputable def wall (a t : ℝ) : Plane :=
  WithLp.toLp 2 ![a * wave t, wave (t-1)]

theorem wall_values (a t : ℝ) :
    (0 ≤ t → t ≤ 1 → wall a t 0 = a*t ∧ wall a t 1 = 0) ∧
    (1 ≤ t → t ≤ 2 → wall a t 0 = a ∧ wall a t 1 = t-1) ∧
    (2 ≤ t → t ≤ 3 → wall a t 0 = a*(3-t) ∧ wall a t 1 = 1) ∧
    (3 ≤ t → t ≤ 4 → wall a t 0 = 0 ∧ wall a t 1 = 4-t) := by
  simp only [wall,Matrix.cons_val_zero,Matrix.cons_val_one]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := wave_values t
  obtain ⟨h₁',h₂',h₃',h₄'⟩ := wave_values (t-1)
  refine ⟨fun h h' => ?_,fun h h' => ?_,fun h h' => ?_,fun h h' => ?_⟩
  · rw [h₁ h h',h₄' (Or.inl (by linarith))]
    exact ⟨rfl,rfl⟩
  · rw [h₂ h h',h₁' (by linarith) (by linarith),mul_one]
    exact ⟨rfl,rfl⟩
  · rw [h₃ h h',h₂' (by linarith) (by linarith)]
    exact ⟨rfl,rfl⟩
  · rw [h₄ (Or.inr h),h₃' (by linarith) (by linarith),mul_zero]
    exact ⟨rfl,by ring⟩

theorem wall_lip {a : ℝ} (ha : 1 ≤ a) :
    LipschitzWith ⟨a+1,by linarith⟩ (wall a) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
  have h : 0 ≤ a := by linarith
  have h₁ := wave_lip.dist_le_mul u v
  have h₂ := wave_lip.dist_le_mul (u-1) (v-1)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,sub_sub_sub_cancel_right] at h₁ h₂
  simp only [wall,PiLp.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Real.norm_eq_abs,Real.dist_eq]
  change 0 ≤ (a+1)*|u-v| ∧ _ ≤ ((a+1)*|u-v|)^2
  refine ⟨mul_nonneg (by linarith) (abs_nonneg _),?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg h, mul_pow, mul_pow]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  nlinarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg a),mul_nonneg h (sq_nonneg |u-v|)]

theorem wall_inj {a : ℝ} (ha : 1 ≤ a) : InjOn (wall a) (Ico 0 4) := by
  intro u hu v hv e
  have h₁ : wall 1 u 0 = wall 1 v 0 := by
    have h := congrArg (fun p : Plane => p 0) e
    change a * wave u = a * wave v at h
    simp [wall,mul_left_cancel₀ (show a ≠ 0 by linarith) h]
  have h₂ : wall 1 u 1 = wall 1 v 1 := by
    change wave (u-1) = wave (v-1)
    exact congrArg (fun p : Plane => p 1) e
  have h₃ := wall_values 1 u
  have h₄ := wall_values 1 v
  simp only [one_mul] at h₃ h₄
  grind

theorem wall_image {a : ℝ} (ha : 1 ≤ a) :
    wall a '' Icc 0 4 = frontier (rectangle a) := by
  have h : 0 < a := by linarith
  ext p
  rw [frontier_coords]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ⟨h₁,h₂,h₃,h₄⟩ := wall_values a t
    have h₀ : 0 ≤ t := ht.1
    have h₅ : t ≤ 4 := ht.2
    unfold rectangle
    simp only [mem_ofPred_eq]
    rcases le_total t 1 with e|e
    · rw [(h₁ h₀ e).1,(h₁ h₀ e).2]
      exact ⟨⟨mul_nonneg h.le h₀,by nlinarith,le_rfl,zero_le_one⟩,Or.inr (Or.inr (Or.inl rfl))⟩
    rcases le_total t 2 with f|f
    · rw [(h₂ e f).1,(h₂ e f).2]
      exact ⟨⟨h.le,le_rfl,by linarith,by linarith⟩,Or.inr (Or.inl rfl)⟩
    rcases le_total t 3 with g|g
    · rw [(h₃ f g).1,(h₃ f g).2]
      exact ⟨⟨by nlinarith,by nlinarith,zero_le_one,le_rfl⟩,Or.inr (Or.inr (Or.inr rfl))⟩
    · rw [(h₄ g h₅).1,(h₄ g h₅).2]
      exact ⟨⟨le_rfl,h.le,by linarith,by linarith⟩,Or.inl rfl⟩
  · rintro ⟨hp,hp'⟩
    have h₁ : 0 ≤ p 0 / a := div_nonneg hp.1 h.le
    have h₂ : p 0 / a ≤ 1 := (div_le_one h).mpr hp.2.1
    have h₃ : 0 ≤ p 1 := hp.2.2.1
    have h₄ : p 1 ≤ 1 := hp.2.2.2
    rcases hp' with e|e|e|e
    · refine ⟨4-p 1,⟨by linarith,by linarith⟩,?_⟩
      obtain ⟨hx,hy⟩ := (wall_values a (4-p 1)).2.2.2 (by linarith) (by linarith)
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hx.trans e.symm
      · exact hy.trans (sub_sub_cancel _ _)
    · refine ⟨p 1+1,⟨by linarith,by linarith⟩,?_⟩
      obtain ⟨hx,hy⟩ := (wall_values a (p 1+1)).2.1 (by linarith) (by linarith)
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hx.trans e.symm
      · exact hy.trans (add_sub_cancel_right _ _)
    · refine ⟨p 0 / a,⟨h₁,by linarith⟩,?_⟩
      obtain ⟨hx,hy⟩ := (wall_values a (p 0 / a)).1 h₁ h₂
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hx.trans (mul_div_cancel₀ _ h.ne')
      · exact hy.trans e.symm
    · refine ⟨3-p 0 / a,⟨by linarith,by linarith⟩,?_⟩
      obtain ⟨hx,hy⟩ := (wall_values a (3-p 0 / a)).2.2.1 (by linarith) (by linarith)
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hx.trans (by rw [sub_sub_cancel,mul_div_cancel₀ _ h.ne']; rfl)
      · exact hy.trans e.symm

/-- The four walls themselves form one simple Lipschitz cycle. -/
theorem wall_cycle {a : ℝ} (ha : 1 ≤ a) :
    ∃ B : Arc, B.γ B.l = B.γ B.r ∧ B.trace = frontier (rectangle a) := by
  have he : wall a 0 = wall a 4 := by
    obtain ⟨hx,hy⟩ := (wall_values a 0).1 le_rfl zero_le_one
    obtain ⟨hx',hy'⟩ := (wall_values a 4).2.2.2 (by norm_num) le_rfl
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx.trans (by rw [mul_zero,← hx']; rfl)
    · exact hy.trans (hy'.trans (sub_self _)).symm
  have hl := wall_lip ha
  let B : Arc := ⟨wall a,0,4,by norm_num,hl.continuous.continuousOn,
    ⟨_,hl.lipschitzOnWith⟩,wall_inj ha,fun _ ht e => ht.1.ne'
      (wall_inj ha (Ioo_subset_Ico_self ht) (by norm_num) (e.trans he.symm))⟩
  exact ⟨B,he,wall_image ha⟩

end Ritangle2020.Excursions
