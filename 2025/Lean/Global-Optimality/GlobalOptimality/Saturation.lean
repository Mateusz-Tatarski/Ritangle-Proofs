import GlobalOptimality.SupportedPacking

/-! # Saturating a periodic subpacking

The period lattice admits a disc of radius b if the selected
subpacking contains a disc of at least that size. Extra centres can
be chosen in the half-open fundamental cell, so only a finite number
of fillers is needed even when the periods are real.
-/

namespace GlobalOptimality.Arrangement
open Set Metric
noncomputable section
variable (A : Arrangement)

structure Fill (I : Finset (Fin A.orbitCount)) (b : ℝ) (X : Finset ℂ) (ρ : Fin A.orbitCount → ℝ := A.radius) : Prop where
  cell : ∀ x ∈ X, x ∈ A.periodCell
  separate : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ g : ℤ × ℤ,
    2*b ≤ dist x (A.periodTranslation g + y)
  avoid : ∀ x ∈ X, ∀ d : DiscAddress A, d.index ∈ I → b+ρ d.index ≤ dist x d.position

theorem cell_point (x : ℂ) : ∃ g : ℤ × ℤ, A.periodTranslation g+x ∈ A.periodCell := by
  let m := ⌊A.firstCoord x⌋
  let n := ⌊A.secondCoord x⌋
  refine ⟨(-m,-n), ?_⟩
  change A.firstCoord (A.periodPoint (-m:ℤ) (-n:ℤ) + x) ∈ Ico 0 1 ∧
    A.secondCoord (A.periodPoint (-m:ℤ) (-n:ℤ) + x) ∈ Ico 0 1
  rw [A.firstCoord_add,A.secondCoord_add,A.firstCoord_periodPoint,A.secondCoord_periodPoint]
  simp only [mem_Ico,Int.cast_neg]
  exact ⟨⟨by linarith [Int.floor_le (A.firstCoord x)], by linarith [Int.lt_floor_add_one (A.firstCoord x)]⟩,
    ⟨by linarith [Int.floor_le (A.secondCoord x)], by linarith [Int.lt_floor_add_one (A.secondCoord x)]⟩⟩

theorem cell_bounded : A.periodCell ⊆ closedBall (0:ℂ) (‖A.u‖+‖A.v‖) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right, ← A.periodPoint_coords x, A.periodPoint_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hx.1.1,abs_of_nonneg hx.2.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hx.1.2.le)
    (mul_le_of_le_one_left (norm_nonneg _) hx.2.2.le)

theorem fill_bound {I : Finset (Fin A.orbitCount)} {ρ : Fin A.orbitCount → ℝ} {b : ℝ} (hb : 0 < b) :
    ∃ N, ∀ X, A.Fill I b X ρ → X.card ≤ N := by
  classical
  obtain ⟨t,_,ht,hcov⟩ := (isCompact_closedBall (0:ℂ) (‖A.u‖+‖A.v‖)).finite_cover_balls hb
  refine ⟨ht.toFinset.card, fun X hX => ?_⟩
  have h : ∀ x ∈ X, ∃ y ∈ t, dist x y < b := by
    intro x hx
    have h' := hcov (A.cell_bounded (hX.cell x hx))
    simpa [mem_iUnion, mem_ball] using h'
  let f := fun x : X => (h x x.property).choose
  have he : ∀ x : X, f x ∈ t ∧ dist (x:ℂ) (f x) < b :=
    fun x => (h x x.property).choose_spec
  have hinj : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    by_contra hne
    have hs := hX.separate x x.property y y.property hne 0
    rw [map_zero, zero_add] at hs
    have hx := (he x).2
    have hy := (he y).2
    rw [heq] at hx
    linarith [dist_triangle (x:ℂ) (f y) y, dist_comm (f y) y]
  have hsub : Finset.univ.image f ⊆ ht.toFinset := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact ht.mem_toFinset.mpr (he x).1
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hc

theorem fill_maximal {I : Finset (Fin A.orbitCount)} {ρ : Fin A.orbitCount → ℝ} {b : ℝ} (hb : 0 < b) :
    ∃ X, A.Fill I b X ρ ∧ ∀ Y, A.Fill I b Y ρ → Y.card ≤ X.card := by
  classical
  obtain ⟨N,hN⟩ := A.fill_bound (I := I) (ρ := ρ) hb
  let P := fun n => ∃ X, A.Fill I b X ρ ∧ X.card = n
  have h₀ : P 0 := ⟨∅, ⟨by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨X,hX,hc⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) h₀
  exact ⟨X, hX, fun Y hY => hc ▸ Nat.le_findGreatest (P := P) (hN Y hY) ⟨Y,hY,rfl⟩⟩

theorem fill_insert {I : Finset (Fin A.orbitCount)} {ρ : Fin A.orbitCount → ℝ} {b : ℝ} {X : Finset ℂ}
    (hX : A.Fill I b X ρ) {x : ℂ} (hx : x ∈ A.periodCell)
    (hs : ∀ y ∈ X, ∀ g, 2*b ≤ dist x (A.periodTranslation g+y))
    (ha : ∀ d : DiscAddress A, d.index ∈ I → b+ρ d.index ≤ dist x d.position) :
    A.Fill I b (insert x X) ρ := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hX.cell _ hy
  · intro y hy z hz hne g
    rcases Finset.mem_insert.mp hy with rfl | hy' <;> rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (hne rfl).elim
    · exact hs _ hz' _
    · have h := hs _ hy' (-g)
      rw [map_neg,dist_eq_norm] at h
      rw [dist_comm,dist_eq_norm]
      convert h using 2
      abel
    · exact hX.separate _ hy' _ hz' hne _
  · intro y hy d hd
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ha _ hd
    · exact hX.avoid _ hy _ hd

/-- In the saturated extension every possible centre either lies
too close to an original disc or too close to a filler. -/
theorem saturated_extension {I : Finset (Fin A.orbitCount)} {ρ : Fin A.orbitCount → ℝ} {b : ℝ} (hb : 0 < b) :
    ∃ X, A.Fill I b X ρ ∧ ∀ x : ℂ,
      (∃ d : DiscAddress A, d.index ∈ I ∧ dist x d.position < b+ρ d.index) ∨
      (∃ y ∈ X, ∃ g, dist x (A.periodTranslation g+y) < 2*b) := by
  classical
  obtain ⟨X,hX,hmax⟩ := A.fill_maximal (I := I) (ρ := ρ) hb
  refine ⟨X,hX,fun x => ?_⟩
  by_contra! h
  obtain ⟨k,hk⟩ := A.cell_point x
  let z := A.periodTranslation k+x
  have hs : ∀ y ∈ X, ∀ g, 2*b ≤ dist z (A.periodTranslation g+y) := by
    intro y hy g
    have h₁ := h.2 y hy (g-k)
    rw [map_sub,dist_eq_norm] at h₁
    rw [dist_eq_norm]
    convert h₁ using 2
    dsimp [z]
    abel
  have ha : ∀ d : DiscAddress A, d.index ∈ I → b+ρ d.index ≤ dist z d.position := by
    intro d hd
    have h₁ := h.1 (d.translate (-k)) hd
    change b+ρ d.index ≤ _ at h₁
    rw [DiscAddress.translate_position, map_neg, dist_eq_norm] at h₁
    rw [dist_eq_norm]
    convert h₁ using 2
    unfold z
    abel
  have hn : z ∉ X := by
    intro hz
    have h₁ := hs z hz 0
    rw [map_zero, zero_add, dist_self] at h₁
    linarith
  have hc := hmax _ (A.fill_insert hX hk hs ha)
  rw [Finset.card_insert_of_notMem hn] at hc
  omega

theorem period_spacing {b : ℝ} (i : Fin A.orbitCount) (hb : b ≤ A.radius i)
    {g : ℤ × ℤ} (hg : g ≠ 0) : 2*b ≤ ‖A.periodTranslation g‖ := by
  have hne : (DiscAddress.mk i g.1 g.2 : DiscAddress A) ≠ ⟨i,0,0⟩ := by
    intro h
    apply hg
    exact Prod.ext (congrArg DiscAddress.i h) (congrArg DiscAddress.j h)
  have h := DiscAddress.separation hne
  rw [← A.orbitPosition_address i g, ← A.orbitPosition_address i (0,0),
    orbitPosition, orbitPosition, show ((0,0):ℤ × ℤ) = 0 from rfl, map_zero, zero_add,
    dist_eq_norm, add_sub_cancel_right] at h
  change A.radius i + A.radius i ≤ _ at h
  linarith

theorem Fill.all_separated {I : Finset (Fin A.orbitCount)} {ρ : Fin A.orbitCount → ℝ} {b : ℝ} {X : Finset ℂ}
    (hX : A.Fill I b X ρ) (hb : ∀ g : ℤ × ℤ, g ≠ 0 → 2*b ≤ ‖A.periodTranslation g‖)
    {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) {g h : ℤ × ℤ} (hne : x ≠ y ∨ g ≠ h) :
    2*b ≤ dist (A.periodTranslation g+x) (A.periodTranslation h+y) := by
  rw [dist_eq_norm, show A.periodTranslation g+x-(A.periodTranslation h+y) =
    x-(A.periodTranslation (h-g)+y) by rw [map_sub]; abel, ← dist_eq_norm]
  by_cases hxy : x = y
  · subst y
    rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
    exact hb _ (sub_ne_zero.mpr (hne.resolve_left (not_not.mpr rfl)).symm)
  · exact hX.separate _ hx _ hy hxy _

theorem Fill.avoid_translates {I : Finset (Fin A.orbitCount)} {ρ : Fin A.orbitCount → ℝ} {b : ℝ} {X : Finset ℂ}
    (hX : A.Fill I b X ρ) {x : ℂ} (hx : x ∈ X) (g : ℤ × ℤ)
    (d : DiscAddress A) (hd : d.index ∈ I) :
    b+ρ d.index ≤ dist (A.periodTranslation g+x) d.position := by
  have h := hX.avoid _ hx (d.translate (-g)) hd
  change b+ρ d.index ≤ _ at h
  rw [DiscAddress.translate_position, map_neg, dist_eq_norm] at h
  rw [dist_eq_norm]
  convert h using 2
  abel

/-- Extend the selected original discs by finitely many new orbits.
The two summands of the index type distinguish original and added discs. -/
theorem separated_saturated_packing {I : Finset (Fin A.orbitCount)} (hI : I.Nonempty)
    {b : ℝ} (hb : 0 < b) (ρ : Fin A.orbitCount → ℝ)
    (hmin : ∀ i ∈ I, b ≤ ρ i)
    (hsep : ∀ d e : DiscAddress A, d.index ∈ I → e.index ∈ I → d ≠ e →
      ρ d.index + ρ e.index ≤ dist d.position e.position) :
    ∃ X : Finset ℂ, ∃ P : SupportedPacking A (I ⊕ X),
      P.b = b ∧ (∀ i : I, P.centre (.inl i) = A.centre i ∧ P.radius (.inl i) = ρ i) ∧
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = b) := by
  obtain ⟨X,hX,hs⟩ := A.saturated_extension (I := I) (ρ := ρ) hb
  obtain ⟨i,hi⟩ := hI
  have hperiod (g : ℤ × ℤ) (hg : g ≠ 0) : 2*b ≤ ‖A.periodTranslation g‖ := by
    have hne : (DiscAddress.mk i g.1 g.2 : DiscAddress A) ≠ ⟨i,0,0⟩ := by
      intro h
      exact hg (Prod.ext (congrArg DiscAddress.i h) (congrArg DiscAddress.j h))
    have hd := hsep _ _ hi hi hne
    rw [← A.orbitPosition_address i g, ← A.orbitPosition_address i (0,0),
      orbitPosition, orbitPosition, show ((0,0):ℤ × ℤ) = 0 from rfl, map_zero, zero_add,
      dist_eq_norm, add_sub_cancel_right] at hd
    change ρ i + ρ i ≤ _ at hd
    linarith [hmin i hi]
  let P : SupportedPacking A (I ⊕ X) := {
    centre := Sum.elim (fun j => A.centre j) Subtype.val
    radius := Sum.elim (fun j => ρ j) (fun _ => b)
    b := b
    b_pos := hb
    radius_ge := by
      rintro (j | x)
      · exact hmin j j.property
      · exact le_rfl
    separation := by
      rintro (j | x) (k | y) g h hne
      · have hd : (DiscAddress.mk j g.1 g.2 : DiscAddress A) ≠ ⟨k,h.1,h.2⟩ := by
          intro e
          exact hne.elim
            (fun hl => hl (congrArg Sum.inl (Subtype.ext (congrArg DiscAddress.index e))))
            (fun hl => hl (Prod.ext (congrArg DiscAddress.i e) (congrArg DiscAddress.j e)))
        change ρ j + ρ k ≤ dist (A.orbitPosition j g) (A.orbitPosition k h)
        rw [A.orbitPosition_address, A.orbitPosition_address]
        exact hsep _ _ j.property k.property hd
      · change ρ j + b ≤ dist (A.orbitPosition j g) _
        rw [dist_comm, add_comm (ρ j), A.orbitPosition_address]
        exact Fill.avoid_translates A hX y.property h ⟨j,g.1,g.2⟩ j.property
      · change b + ρ k ≤ dist _ (A.orbitPosition k h)
        rw [A.orbitPosition_address]
        exact Fill.avoid_translates A hX x.property g ⟨k,h.1,h.2⟩ k.property
      · have hxy : (x:ℂ) ≠ y ∨ g ≠ h := hne.imp
          (fun he hf => he (congrArg Sum.inr (Subtype.ext hf))) id
        change b+b ≤ _
        rw [← two_mul]
        exact Fill.all_separated A hX hperiod x.property y.property hxy
    saturated := by
      intro z
      rcases hs z with ⟨d,hd,hd'⟩ | ⟨x,hx,g,hg⟩
      · exact ⟨.inl ⟨d.index,hd⟩, (d.i,d.j), by
          change dist z (A.orbitPosition d.index (d.i,d.j)) < _
          rw [A.orbitPosition_address]
          exact hd'⟩
      · exact ⟨.inr ⟨x,hx⟩, g, by
          change dist z (A.periodTranslation g+x) < b+b
          rw [← two_mul]
          exact hg⟩
  }
  exact ⟨X,P,rfl,fun _ => ⟨rfl,rfl⟩, fun _ => ⟨rfl,rfl⟩⟩

theorem reduced_saturated_packing {I : Finset (Fin A.orbitCount)} (hI : I.Nonempty)
    {b : ℝ} (hb : 0 < b) (ρ : Fin A.orbitCount → ℝ)
    (hmin : ∀ i ∈ I, b ≤ ρ i) (hmax : ∀ i ∈ I, ρ i ≤ A.radius i) :
    ∃ X : Finset ℂ, ∃ P : SupportedPacking A (I ⊕ X),
      P.b = b ∧ (∀ i : I, P.centre (.inl i) = A.centre i ∧ P.radius (.inl i) = ρ i) ∧
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = b) :=
  A.separated_saturated_packing hI hb ρ hmin fun d e hd he hne =>
    (add_le_add (hmax d.index hd) (hmax e.index he)).trans (DiscAddress.separation hne)

theorem saturated_packing {I : Finset (Fin A.orbitCount)} (hI : I.Nonempty)
    {b : ℝ} (hb : 0 < b) (hmin : ∀ i ∈ I, b ≤ A.radius i) :
    ∃ X : Finset ℂ, ∃ P : SupportedPacking A (I ⊕ X),
      P.b = b ∧ (∀ i : I, P.centre (.inl i) = A.centre i ∧ P.radius (.inl i) = A.radius i) ∧
      (∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = b) :=
  A.reduced_saturated_packing hI hb A.radius hmin (fun _ _ => le_rfl)


end
end GlobalOptimality.Arrangement
