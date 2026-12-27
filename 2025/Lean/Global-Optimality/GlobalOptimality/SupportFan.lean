import GlobalOptimality.SupportedTriangles

/-! # Supported triangle fans

At a support circle with several tangencies, the oriented sides form
a cycle. Triangulate it by joining one pivot to the nonincident sides.
The internal diagonals are paired in that fan, and its outer edges
are paired by the opposite support circle.
-/

namespace GlobalOptimality.SupportedPacking
open Set
noncomputable section

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

theorem vertex_other {z : ℂ} (hz : P.vertex z) {a : Address ι} :
    ∃ d ∈ P.active z, a ≠ d := by
  obtain ⟨i,j,k,hij,_,_,hi,hj,_⟩ := hz
  by_cases h : a = i
  · exact ⟨j,hj,h ▸ hij⟩
  · exact ⟨i,hi,h⟩

theorem vertex_third {z : ℂ} (hz : P.vertex z) {a d : Address ι} :
    ∃ e ∈ P.active z, a ≠ e ∧ d ≠ e := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ := hz
  by_cases h : a = i
  · by_cases h' : d = j
    · exact ⟨k,hk,h ▸ hik,h' ▸ hjk⟩
    · exact ⟨j,hj,h ▸ hij,h'⟩
  by_cases h' : d = i
  · by_cases h'' : a = j
    · exact ⟨k,hk,h'' ▸ hjk,h' ▸ hik⟩
    · exact ⟨j,hj,h'',h' ▸ hij⟩
  exact ⟨i,hi,h,h'⟩

theorem directed_vertex {z : ℂ} {a d : Address ι} (h : P.DirectedSide z a d) :
    P.vertex z := by
  obtain ⟨e,he,hae,hde⟩ := h.third
  exact ⟨a,d,e,h.distinct,hae,hde,h.left,h.right,he⟩

variable [Fintype ι]

theorem directed_next {z : ℂ} (hz : P.vertex z) {a : Address ι} (ha : a ∈ P.active z) :
    ∃! d, P.DirectedSide z a d := by
  classical
  let F := (P.finite_active z).toFinset.erase a
  have hF (d : Address ι) : d ∈ F ↔ a ≠ d ∧ d ∈ P.active z := by
    simp [F,ne_comm]
  obtain ⟨e,he,hae⟩ := P.vertex_other (a := a) hz
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image F (fun d => P.slope a d (P.direction a z))
    ⟨e,(hF e).mpr ⟨hae,he⟩⟩
  obtain ⟨had,hd'⟩ := (hF d).mp hd
  obtain ⟨hs,htan⟩ := P.support_active had ha hd'
  refine ⟨d,⟨had,ha,hd',P.vertex_third hz,?_⟩,?_⟩
  · intro f hf haf hdf
    apply (P.slope_order hs.toLocalSupport had haf hdf ((htan _).mpr ha)
      ((htan _).mpr hd') ((htan _).mpr hf)).mp
    exact lt_of_le_of_ne (hmin f ((hF f).mpr ⟨haf,hf⟩)) (fun h =>
      hdf (P.slope_injective hs.toLocalSupport had haf ((htan _).mpr ha)
        ((htan _).mpr hd') ((htan _).mpr hf) h))
  · intro f hf
    by_contra hne
    have h := hf.positive d hd' had hne
    exact (P.slope_order hs.toLocalSupport hf.distinct had hne
      ((htan _).mpr ha) ((htan _).mpr hf.right) ((htan _).mpr hd')).mpr h |>.not_ge
      (hmin f ((hF f).mpr ⟨hf.distinct,hf.right⟩))

theorem directed_prev {z : ℂ} (hz : P.vertex z) {a : Address ι} (ha : a ∈ P.active z) :
    ∃! d, P.DirectedSide z d a := by
  classical
  let F := (P.finite_active z).toFinset.erase a
  have hF (d : Address ι) : d ∈ F ↔ a ≠ d ∧ d ∈ P.active z := by
    simp [F,ne_comm]
  obtain ⟨e,he,hae⟩ := P.vertex_other (a := a) hz
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image F (fun d => P.slope a d (P.direction a z))
    ⟨e,(hF e).mpr ⟨hae,he⟩⟩
  obtain ⟨had,hd'⟩ := (hF d).mp hd
  obtain ⟨hs,htan⟩ := P.support_active had ha hd'
  refine ⟨d,⟨had.symm,hd',ha,P.vertex_third hz,?_⟩,?_⟩
  · intro f hf hdf haf
    rw [turn_cyclic]
    apply (P.slope_order hs.toLocalSupport haf had hdf.symm ((htan _).mpr ha)
      ((htan _).mpr hf) ((htan _).mpr hd')).mp
    exact lt_of_le_of_ne (hmax f ((hF f).mpr ⟨haf,hf⟩)) (fun h =>
      hdf (P.slope_injective hs.toLocalSupport haf had ((htan _).mpr ha)
        ((htan _).mpr hf) ((htan _).mpr hd') h).symm)
  · intro f hf
    by_contra hne
    have h := hf.positive d hd' hne had
    rw [turn_cyclic] at h
    exact (P.slope_order hs.toLocalSupport had hf.distinct.symm (Ne.symm hne)
      ((htan _).mpr ha) ((htan _).mpr hd') ((htan _).mpr hf.left)).mpr h |>.not_ge
      (hmax f ((hF f).mpr ⟨hf.distinct.symm,hf.left⟩))

omit [Fintype ι] in
theorem directed_asymm {z : ℂ} {a d : Address ι}
    (h : P.DirectedSide z a d) : ¬ P.DirectedSide z d a := by
  intro h'
  obtain ⟨e,he,hae,hde⟩ := h.third
  have h₁ := h.positive e he hae hde
  have h₂ := h'.positive e he hde hae
  rw [turn_cyclic,turn_swap] at h₂
  linarith

/-- A triangular face, starting at the pivot and oriented positively. -/
structure FanTriangle (z : ℂ) (p a d : Address ι) : Prop where
  pivot : p ∈ P.active z
  side : P.DirectedSide z a d
  first : a ≠ p
  second : d ≠ p

omit [Fintype ι] in
theorem triangle_positive {z : ℂ} {p a d : Address ι} (h : P.FanTriangle z p a d) :
    0 < turn (P.position p) (P.position a) (P.position d) := by
  rw [turn_cyclic]
  exact h.side.positive p h.pivot h.first h.second

omit [Fintype ι] in
theorem triangle_support {z : ℂ} {p a d : Address ι} (h : P.FanTriangle z p a d) :
    P.Support z (P.clearance p z) ∧ P.tangent z (P.clearance p z) p ∧
      P.tangent z (P.clearance p z) a ∧ P.tangent z (P.clearance p z) d := by
  obtain ⟨hs,ht⟩ := P.support_active h.first.symm h.pivot h.side.left
  exact ⟨hs,(ht p).mpr h.pivot,(ht a).mpr h.side.left,(ht d).mpr h.side.right⟩

/-- The same face viewed from any of its three oriented edges. -/
def FanCorner (z : ℂ) (p x y w : Address ι) : Prop :=
  (p = x ∧ P.FanTriangle z p y w) ∨
  (p = y ∧ P.FanTriangle z p w x) ∨
  (p = w ∧ P.FanTriangle z p x y)

omit [Fintype ι] in
theorem corner_cyclic {z : ℂ} {p x y w : Address ι} :
    P.FanCorner z p x y w ↔ P.FanCorner z p y w x := by
  unfold FanCorner
  tauto

omit [Fintype ι] in
theorem corner_positive {z : ℂ} {p x y w : Address ι} (h : P.FanCorner z p x y w) :
    0 < turn (P.position x) (P.position y) (P.position w) := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact P.triangle_positive h
  · rw [turn_cyclic]
    exact P.triangle_positive h
  · rw [turn_cyclic,turn_cyclic]
    exact P.triangle_positive h

omit [Fintype ι] in
theorem corner_active {z : ℂ} {p x y w : Address ι} (h : P.FanCorner z p x y w) :
    x ∈ P.active z ∧ y ∈ P.active z ∧ w ∈ P.active z ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨h.pivot,h.side.left,h.side.right,h.first.symm,h.second.symm,h.side.distinct⟩
  · exact ⟨h.side.right,h.pivot,h.side.left,h.second,h.side.distinct.symm,h.first.symm⟩
  · exact ⟨h.side.left,h.side.right,h.pivot,h.side.distinct,h.first,h.second⟩

theorem corner_unique {z : ℂ} {p x y w u : Address ι}
    (h : P.FanCorner z p x y w) (h' : P.FanCorner z p x y u) : w = u := by
  obtain ⟨hx,hy,hw,hxy,hxw,hyw⟩ := P.corner_active h
  obtain ⟨_,_,hu,_,hxu,hyu⟩ := P.corner_active h'
  by_cases hp : p = x
  · have h₁ := h.resolve_right (fun h => h.elim (fun h => hxy (hp.symm.trans h.1))
      (fun h => hxw (hp.symm.trans h.1)))
    have h₂ := h'.resolve_right (fun h => h.elim (fun h => hxy (hp.symm.trans h.1))
      (fun h => hxu (hp.symm.trans h.1)))
    exact (P.directed_next (P.directed_vertex h₁.2.side) hy).unique h₁.2.side h₂.2.side
  by_cases hp' : p = y
  · have h₁ := (h.resolve_left (fun h => hp h.1)).resolve_right
      (fun h => hyw (hp'.symm.trans h.1))
    have h₂ := (h'.resolve_left (fun h => hp h.1)).resolve_right
      (fun h => hyu (hp'.symm.trans h.1))
    exact (P.directed_prev (P.directed_vertex h₁.2.side) hx).unique h₁.2.side h₂.2.side
  · exact ((h.resolve_left (fun h => hp h.1)).resolve_left (fun h => hp' h.1)).1.symm.trans
      ((h'.resolve_left (fun h => hp h.1)).resolve_left (fun h => hp' h.1)).1

theorem boundary_corner {z : ℂ} {p a d : Address ι}
    (hp : p ∈ P.active z) (h : P.DirectedSide z a d) : ∃ w, P.FanCorner z p a d w := by
  by_cases h₁ : a = p
  · subst a
    obtain ⟨w,hw,_⟩ := P.directed_next (P.directed_vertex h) h.right
    exact ⟨w,Or.inl ⟨rfl,hp,hw,h.distinct.symm,fun he => P.directed_asymm h (he ▸ hw)⟩⟩
  by_cases h₂ : d = p
  · subst d
    obtain ⟨w,hw,_⟩ := P.directed_prev (P.directed_vertex h) h.left
    exact ⟨w,Or.inr (Or.inl ⟨rfl,hp,hw,fun he => P.directed_asymm h (he ▸ hw),h.distinct⟩)⟩
  exact ⟨p,Or.inr (Or.inr ⟨rfl,hp,h,h₁,h₂⟩)⟩

theorem internal_corner {z : ℂ} {p x y w : Address ι}
    (h : P.FanCorner z p x y w) (hn : ¬ P.DirectedSide z x y) :
    ∃ u, P.FanCorner z p y x u ∧ ¬ P.DirectedSide z y x := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨u,hu,_⟩ := P.directed_prev (P.directed_vertex h.side) h.side.left
    have h₁ : u ≠ p := fun he => hn (he ▸ hu)
    exact ⟨u,Or.inr (Or.inl ⟨rfl,h.pivot,hu,h₁,h.first⟩),
      fun hk => h.second ((P.directed_next (P.directed_vertex h.side) h.side.left).unique h.side hk)⟩
  · obtain ⟨u,hu,_⟩ := P.directed_next (P.directed_vertex h.side) h.side.right
    have h₁ : u ≠ p := fun he => hn (he ▸ hu)
    exact ⟨u,Or.inl ⟨rfl,h.pivot,hu,h.second,h₁⟩,
      fun hk => h.first ((P.directed_prev (P.directed_vertex h.side) h.side.right).unique h.side hk)⟩
  · exact (hn h.side).elim

/-- Pick a pivot on every support circle in the fundamental cell,
and transport the choice periodically. -/
abbrev Period := ℤ × ℤ

def shift (g : Period) (a : Address ι) : Address ι := (a.1, g+a.2)

omit [Fintype ι] in
theorem shift_zero (a : Address ι) : shift 0 a = a := by simp [shift]

omit [Fintype ι] in
theorem shift_shift (g h : Period) (a : Address ι) :
    shift g (shift h a) = shift (g+h) a := by simp [shift,add_assoc]

omit [Fintype ι] in
theorem shift_cancel (g : Period) (a : Address ι) :
    shift (-g) (shift g a) = a := by rw [shift_shift,neg_add_cancel,shift_zero]

omit [Fintype ι] in
theorem shift_inj (g : Period) : Function.Injective (shift (ι := ι) g) := by
  intro a d h
  rw [← shift_cancel g a,← shift_cancel g d,h]

omit [Fintype ι] in
theorem position_shift (g : Period) (a : Address ι) :
    P.position (shift g a) = A.periodTranslation g + P.position a := by
  simp [position,shift,add_assoc]

omit [Fintype ι] in
theorem clearance_shift (g : Period) (a : Address ι) (z : ℂ) :
    P.clearance (shift g a) (A.periodTranslation g + z) = P.clearance a z := by
  unfold clearance
  rw [P.position_shift,dist_add_left]
  rfl

omit [Fintype ι] in
theorem active_shift (g : Period) (a : Address ι) (z : ℂ) :
    shift g a ∈ P.active (A.periodTranslation g + z) ↔ a ∈ P.active z := by
  constructor
  · intro h d
    simpa only [P.clearance_shift] using h (shift g d)
  · intro h d
    have he := h (shift (-g) d)
    have h₁ := P.clearance_shift g (shift (-g) d) z
    rw [shift_shift,add_neg_cancel,shift_zero] at h₁
    rw [P.clearance_shift,h₁]
    exact he

omit [Fintype ι] in
theorem directed_shift {z : ℂ} {a d : Address ι} (h : P.DirectedSide z a d) (g : Period) :
    P.DirectedSide (A.periodTranslation g+z) (shift g a) (shift g d) := by
  have hinj := shift_inj (ι := ι) g
  obtain ⟨e,he,hae,hde⟩ := h.third
  refine ⟨hinj.ne h.distinct,(P.active_shift g a z).mpr h.left,(P.active_shift g d z).mpr h.right,
    ⟨shift g e,(P.active_shift g e z).mpr he,hinj.ne hae,hinj.ne hde⟩,?_⟩
  intro f hf haf hdf
  obtain ⟨u,rfl⟩ : ∃ u, shift g u = f := ⟨shift (-g) f,by simp [shift_shift,shift_zero]⟩
  rw [P.position_shift,P.position_shift,P.position_shift,turn_translate]
  exact h.positive u ((P.active_shift g u z).mp hf)
    (fun he => haf (congrArg _ he)) (fun he => hdf (congrArg _ he))

omit [Fintype ι] in
theorem corner_shift {z : ℂ} {p x y w : Address ι} (h : P.FanCorner z p x y w) (g : Period) :
    P.FanCorner (A.periodTranslation g+z) (shift g p) (shift g x) (shift g y) (shift g w) := by
  have hinj := shift_inj (ι := ι) g
  have htri {a d : Address ι} (h : P.FanTriangle z p a d) :
      P.FanTriangle (A.periodTranslation g+z) (shift g p) (shift g a) (shift g d) :=
    ⟨(P.active_shift _ _ _).mpr h.pivot,P.directed_shift h.side g,hinj.ne h.first,hinj.ne h.second⟩
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inl ⟨rfl,htri h⟩
  · exact Or.inr (Or.inl ⟨rfl,htri h⟩)
  · exact Or.inr (Or.inr ⟨rfl,htri h⟩)

omit [Fintype ι] in
theorem cell_rep (z : ℂ) : ∃! g : Period, A.periodTranslation g + z ∈ A.periodCell := by
  have hcoord (g : Period) :
      A.periodTranslation g + z ∈ A.periodCell ↔
        (g.1:ℝ)+A.firstCoord z ∈ Ico 0 1 ∧ (g.2:ℝ)+A.secondCoord z ∈ Ico 0 1 := by
    change A.firstCoord (A.periodPoint g.1 g.2+z) ∈ Ico 0 1 ∧
      A.secondCoord (A.periodPoint g.1 g.2+z) ∈ Ico 0 1 ↔ _
    rw [A.firstCoord_add,A.secondCoord_add,A.firstCoord_periodPoint,A.secondCoord_periodPoint]
  let m := ⌊A.firstCoord z⌋
  let n := ⌊A.secondCoord z⌋
  have hm : (m:ℝ) ≤ A.firstCoord z := Int.floor_le _
  have hm' : A.firstCoord z < (m:ℝ)+1 := Int.lt_floor_add_one _
  have hn : (n:ℝ) ≤ A.secondCoord z := Int.floor_le _
  have hn' : A.secondCoord z < (n:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨(-m,-n),(hcoord _).2 ?_,?_⟩
  · simp only [mem_Ico,Int.cast_neg]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro g hg
    obtain ⟨⟨hg₁,hg₁'⟩,⟨hg₂,hg₂'⟩⟩ := (hcoord g).1 hg
    have hi : (-(1:ℝ)) < (g.1:ℝ)+m ∧ (g.1:ℝ)+m < 1 := by constructor <;> linarith
    have hj : (-(1:ℝ)) < (g.2:ℝ)+n ∧ (g.2:ℝ)+n < 1 := by constructor <;> linarith
    have hi' : (-1:ℤ) < g.1+m ∧ g.1+m < 1 := by exact_mod_cast hi
    have hj' : (-1:ℤ) < g.2+n ∧ g.2+n < 1 := by exact_mod_cast hj
    exact Prod.ext (by change g.1 = -m; omega) (by change g.2 = -n; omega)

omit [Fintype ι] in
theorem cell_rep_unique {z w : ℂ} (hz : z ∈ A.periodCell) (hw : w ∈ A.periodCell)
    {g : Period} (h : A.periodTranslation g+z = w) : g = 0 ∧ z = w := by
  have hg := (cell_rep (A := A) z).unique (h.symm ▸ hw)
    (show A.periodTranslation 0 + z ∈ A.periodCell by simpa using hz)
  exact ⟨hg,by simpa [hg] using h⟩

def pivot (z : ℂ) : Address ι := by
  classical
  exact if h : P.vertex z then (P.vertex_other (a := ((P.saturated z).choose,
    (P.saturated z).choose_spec.choose)) h).choose
    else ((P.saturated z).choose, (P.saturated z).choose_spec.choose)

omit [Fintype ι] in
theorem pivot_active {z : ℂ} (hz : P.vertex z) : P.pivot z ∈ P.active z := by
  classical
  rw [pivot,dite_eq_left hz]
  exact (P.vertex_other hz).choose_spec.1

/-- Face representatives have their support centre in the half-open
fundamental cell and use that centre's chosen pivot. -/
def Face :=
  {f : ℂ × Address ι × Address ι // f.1 ∈ A.periodCell ∧ P.FanTriangle f.1 (P.pivot f.1) f.2.1 f.2.2}

namespace Face

variable {P}

def centre (f : P.Face) : ℂ := f.val.1

def corner (f : P.Face) : Fin 3 → Address ι := ![P.pivot f.centre,f.val.2.1,f.val.2.2]

omit [Fintype ι] in
theorem valid (f : P.Face) : P.FanTriangle f.centre (P.pivot f.centre) (f.corner 1) (f.corner 2) :=
  f.property.2

omit [Fintype ι] in
theorem in_cell (f : P.Face) : f.centre ∈ A.periodCell := f.property.1

omit [Fintype ι] in
theorem vertex (f : P.Face) : P.vertex f.centre := P.directed_vertex f.valid.side

omit [Fintype ι] in
theorem incident (f : P.Face) (i : Fin 3) :
    P.FanCorner f.centre (P.pivot f.centre) (f.corner i) (f.corner (i+1)) (f.corner (i+2)) := by
  fin_cases i
  · exact Or.inl ⟨rfl,f.valid⟩
  · exact Or.inr (Or.inr ⟨rfl,f.valid⟩)
  · exact Or.inr (Or.inl ⟨rfl,f.valid⟩)

omit [Fintype ι] in
theorem active (f : P.Face) (i : Fin 3) : f.corner i ∈ P.active f.centre :=
  (P.corner_active (f.incident i)).1

omit [Fintype ι] in
theorem edge_distinct (f : P.Face) (i : Fin 3) : f.corner i ≠ f.corner (i+1) :=
  (P.corner_active (f.incident i)).2.2.2.1

omit [Fintype ι] in
theorem positive (f : P.Face) (i : Fin 3) :
    0 < turn (P.position (f.corner i)) (P.position (f.corner (i+1))) (P.position (f.corner (i+2))) :=
  P.corner_positive (f.incident i)

omit [Fintype ι] in
theorem support (f : P.Face) :
    P.Support f.centre (P.clearance (f.corner 0) f.centre) ∧
      ∀ i, P.tangent f.centre (P.clearance (f.corner 0) f.centre) (f.corner i) := by
  obtain ⟨hs,ht⟩ := P.support_active (f.edge_distinct 0) (f.active 0) (f.active 1)
  exact ⟨hs,fun i => (ht _).mpr (f.active i)⟩

end Face

theorem finite_centres : {z ∈ A.periodCell | P.vertex z}.Finite := by
  obtain ⟨R,_,hR⟩ := P.radius_bounded
  let D := ‖A.u‖+‖A.v‖
  let S := {a : Address ι | dist 0 (P.position a) ≤ D+P.b+R}
  have hS : S.Finite := P.finite_near _ _
  apply (hS.biUnion (t := fun a => {z ∈ P.cell a | P.vertex z}) (fun a _ => P.finite_vertices a)).subset
  rintro z ⟨hz,hv⟩
  obtain ⟨a,ha⟩ := P.cell_cover z
  have h₁ : dist 0 z ≤ D := by
    rw [dist_comm,dist_zero_right, ← A.periodPoint_coords z, A.periodPoint_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hz.1.1,abs_of_nonneg hz.2.1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hz.1.2.le)
      (mul_le_of_le_one_left (norm_nonneg _) hz.2.2.le)
  have h₂ := P.cell_clearance ha
  unfold clearance at h₂
  exact mem_iUnion₂.mpr ⟨a,show dist 0 (P.position a) ≤ D+P.b+R by
    linarith [dist_triangle 0 z (P.position a),hR a], ha,hv⟩

theorem finite_face : Finite P.Face := by
  let S := {z ∈ A.periodCell | P.vertex z}
  let T := fun z => P.active z ×ˢ P.active z
  have hT : (⋃ z ∈ S, {z} ×ˢ T z).Finite :=
    P.finite_centres.biUnion (fun z _ => (Set.finite_singleton z).prod
      ((P.finite_active z).prod (P.finite_active z)))
  let f : P.Face → ↥(⋃ z ∈ S, {z} ×ˢ T z) := fun x =>
    ⟨x.val,mem_iUnion₂.mpr ⟨x.centre,⟨x.in_cell,x.vertex⟩,rfl,x.active 1,x.active 2⟩⟩
  let _ := hT.fintype
  refine Finite.of_injective f ?_
  intro x y h
  have h₁ := congrArg (fun x : ↥(⋃ z ∈ S, {z} ×ˢ T z) => x.val) h
  exact Subtype.ext h₁

instance faceFintype : Fintype P.Face :=
  let _ := P.finite_face
  Fintype.ofFinite _

omit [Fintype ι] in
theorem corner_to_face {z : ℂ} {x y w : Address ι} (hz : z ∈ A.periodCell)
    (h : P.FanCorner z (P.pivot z) x y w) :
    ∃ f : P.Face, ∃ i : Fin 3, f.centre = z ∧ f.corner i = x ∧
      f.corner (i+1) = y ∧ f.corner (i+2) = w := by
  rcases h with ⟨h₀,h⟩|⟨h₀,h⟩|⟨h₀,h⟩
  · exact ⟨⟨(z,y,w),hz,h⟩,0,rfl,h₀,rfl,rfl⟩
  · exact ⟨⟨(z,w,x),hz,h⟩,2,rfl,rfl,h₀,rfl⟩
  · exact ⟨⟨(z,x,y),hz,h⟩,1,rfl,rfl,rfl,h₀⟩

abbrev Incidence := P.Face × Fin 3

namespace Incidence

variable {P}

def first (j : P.Incidence) := j.1.corner j.2

def second (j : P.Incidence) := j.1.corner (j.2+1)

def third (j : P.Incidence) := j.1.corner (j.2+2)

def centre (j : P.Incidence) := j.1.centre

omit [Fintype ι] in
theorem corner (j : P.Incidence) :
    P.FanCorner j.centre (P.pivot j.centre) j.first j.second j.third :=
  j.1.incident j.2

omit [Fintype ι] in
theorem centre_mem (j : P.Incidence) : j.centre ∈ A.periodCell := j.1.in_cell

omit [Fintype ι] in
theorem ext {j k : P.Incidence} (hc : j.centre = k.centre)
    (h₁ : j.first = k.first) (h₂ : j.second = k.second) (h₃ : j.third = k.third) : j = k := by
  obtain ⟨f,i⟩ := j
  obtain ⟨g,l⟩ := k
  change f.centre = g.centre at hc
  change f.corner i = g.corner l at h₁
  change f.corner (i+1) = g.corner (l+1) at h₂
  change f.corner (i+2) = g.corner (l+2) at h₃
  have hp : f.corner 0 = g.corner 0 := congrArg P.pivot hc
  have hn (k : Fin 3) : g.corner k ≠ g.corner (k+1) := g.edge_distinct k
  have he : i = l := by
    fin_cases i <;> fin_cases l <;> try rfl
    all_goals
      have h₀ := hn 0
      have h₄ := hn 2
      simp only [Fin.reduceAdd,Fin.reduceFinMk] at h₁ h₂ h₃ h₀ h₄
      grind
  subst l
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  refine Prod.ext hc (Prod.ext ?_ ?_)
  · change f.corner 1 = g.corner 1
    fin_cases i <;> assumption
  · change f.corner 2 = g.corner 2
    fin_cases i <;> assumption

end Incidence

/-- The reverse edge is in a translated face. For a boundary edge
the two support circles are opposite, and for a diagonal the two
triangles have the same support circle. -/
def Paired (j k : P.Incidence) (g : Period) : Prop :=
  shift g k.first = j.second ∧ shift g k.second = j.first ∧
    ((P.DirectedSide j.centre j.first j.second ∧ P.DirectedSide k.centre k.first k.second) ∨
      (g = 0 ∧ k.centre = j.centre ∧ ¬ P.DirectedSide j.centre j.first j.second ∧
        ¬ P.DirectedSide k.centre k.first k.second))

omit [Fintype ι] in
theorem paired_symm {j k : P.Incidence} {g : Period} (h : P.Paired j k g) :
    P.Paired k j (-g) := by
  refine ⟨by rw [← h.2.1,shift_cancel],by rw [← h.1,shift_cancel],?_⟩
  rcases h.2.2 with h|h
  · exact Or.inl h.symm
  · exact Or.inr ⟨by rw [h.1,neg_zero],h.2.1.symm,h.2.2.2,h.2.2.1⟩

theorem has_pair (j : P.Incidence) : ∃ k : P.Incidence, ∃ g : Period, P.Paired j k g := by
  by_cases h : P.DirectedSide j.centre j.first j.second
  · obtain ⟨w,_,hw⟩ := P.opposite_support h
    obtain ⟨g,hg,_⟩ := cell_rep (A := A) w
    have hside := P.directed_shift hw g
    obtain ⟨a,ha⟩ := P.boundary_corner (P.pivot_active (P.directed_vertex hside)) hside
    obtain ⟨f,i,hf,h₁,h₂,_⟩ := P.corner_to_face hg ha
    let k : P.Incidence := (f,i)
    have hk : P.DirectedSide k.centre k.first k.second := by
      unfold k Incidence.centre Incidence.first Incidence.second
      rw [hf,h₁,h₂]
      exact hside
    exact ⟨k,-g,by simp [k,Incidence.first,h₁,shift_cancel],
      by simp [k,Incidence.second,h₂,shift_cancel],Or.inl ⟨h,hk⟩⟩
  · obtain ⟨a,ha,hn⟩ := P.internal_corner j.corner h
    obtain ⟨f,i,hf,h₁,h₂,_⟩ := P.corner_to_face j.centre_mem ha
    let k : P.Incidence := (f,i)
    have hk : ¬ P.DirectedSide k.centre k.first k.second := by
      unfold k Incidence.centre Incidence.first Incidence.second
      rw [hf,h₁,h₂]
      exact hn
    exact ⟨k,0,by rw [shift_zero];exact h₁,by rw [shift_zero];exact h₂,Or.inr ⟨rfl,hf,h,hk⟩⟩

theorem pair_unique {j k l : P.Incidence} {g h : Period}
    (hk : P.Paired j k g) (hl : P.Paired j l h) : k = l ∧ g = h := by
  have hz : A.periodTranslation g + k.centre = A.periodTranslation h + l.centre := by
    rcases hk.2.2 with h₁ | h₁
    · rcases hl.2.2 with h₂ | h₂
      · have hx := P.directed_shift h₁.2 g
        have hy := P.directed_shift h₂.2 h
        rw [hk.1,hk.2.1] at hx
        rw [hl.1,hl.2.1] at hy
        exact P.directed_unique hx hy
      · exact (h₂.2.2.1 h₁.1).elim
    · rcases hl.2.2 with h₂ | h₂
      · exact (h₁.2.2.1 h₂.1).elim
      · rw [h₁.1,h₂.1,h₁.2.1,h₂.2.1]
  have hz' : A.periodTranslation (g-h) + k.centre = l.centre := by
    rw [map_sub]
    linear_combination hz
  obtain ⟨h₁,h₂⟩ := cell_rep_unique k.centre_mem l.centre_mem hz'
  have hh := sub_eq_zero.mp h₁
  subst h
  have he := shift_inj g (hk.1.trans hl.1.symm)
  have he' := shift_inj g (hk.2.1.trans hl.2.1.symm)
  refine ⟨Incidence.ext h₂ he he' ?_,rfl⟩
  have hv := k.corner
  rw [h₂,he,he'] at hv
  exact P.corner_unique hv l.corner

/-- A permutation of the oriented face edges with the required
translation of the neighbouring face. -/
def pair (j : P.Incidence) : P.Incidence := (P.has_pair j).choose

def edgeShift (j : P.Incidence) : Period := (P.has_pair j).choose_spec.choose

theorem pair_spec (j : P.Incidence) : P.Paired j (P.pair j) (P.edgeShift j) :=
  (P.has_pair j).choose_spec.choose_spec

theorem pair_involutive : Function.Involutive P.pair :=
  fun j => (P.pair_unique (P.pair_spec (P.pair j)) (P.paired_symm (P.pair_spec j))).1

theorem pair_shift (j : P.Incidence) : P.edgeShift (P.pair j) = -P.edgeShift j :=
  (P.pair_unique (P.pair_spec (P.pair j)) (P.paired_symm (P.pair_spec j))).2

def pairing : P.Incidence ≃ P.Incidence :=
  ⟨P.pair,P.pair,P.pair_involutive,P.pair_involutive⟩

theorem pairing_first (j : P.Incidence) :
    shift (P.edgeShift j) (P.pairing j).first = j.second := (P.pair_spec j).1

theorem pairing_second (j : P.Incidence) :
    shift (P.edgeShift j) (P.pairing j).second = j.first := (P.pair_spec j).2.1

theorem pair_ne (j : P.Incidence) : P.pairing j ≠ j := by
  intro h
  have h₁ := P.pairing_first j
  have h₂ := P.pairing_second j
  rw [h] at h₁ h₂
  have hh := congrArg (shift (P.edgeShift j)) h₁
  rw [h₂,shift_shift] at hh
  have hg : P.edgeShift j = 0 := by
    have h₃ := congrArg Prod.snd hh
    change P.edgeShift j + P.edgeShift j + j.first.2 = j.first.2 at h₃
    have h₄ := add_right_cancel (h₃.trans (zero_add _).symm)
    exact Prod.ext (by have h₅ := congrArg Prod.fst h₄; change (P.edgeShift j).1 + (P.edgeShift j).1 = (0:ℤ) at h₅; change (P.edgeShift j).1 = (0:ℤ); omega)
      (by have h₅ := congrArg Prod.snd h₄; change (P.edgeShift j).2 + (P.edgeShift j).2 = (0:ℤ) at h₅; change (P.edgeShift j).2 = (0:ℤ); omega)
  rw [hg,shift_zero] at h₁
  exact j.1.edge_distinct j.2 h₁

end
end GlobalOptimality.SupportedPacking

