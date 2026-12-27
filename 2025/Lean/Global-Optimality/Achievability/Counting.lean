module

public import Achievability.Family
public import Achievability.Areas

/-! # Counting
Exact orbit counts and the unified geometric estimate.
-/

open Filter
open scoped Topology

@[expose] public section

namespace Achievability

noncomputable section

private def shift (W H S : ℤ) (z : ℤ × ℤ) (i j : ℤ) : ℤ × ℤ :=
  (z.1+W*i+S*j, z.2+H*j)

private def box (W H : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 W) ×ˢ (Finset.Ico 0 H)

private theorem mem_box {W H : ℤ} {z : ℤ × ℤ} :
    z ∈ box W H ↔ (0 ≤ z.1 ∧ z.1 < W) ∧ (0 ≤ z.2 ∧ z.2 < H) := by
  simp [box, Finset.mem_product]

private theorem box_rep (W H S : ℤ) (hW : 0 < W) (hH : 0 < H) (z : ℤ × ℤ) :
    ∃ q ∈ box W H, ∃ i j, z = shift W H S q i j := by
  obtain ⟨x,y,i,j,hx,hx',hy,hy',ex,ey⟩ := representative_exists W H S z.1 z.2 hW hH
  exact ⟨(x,y), mem_box.mpr ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩, i,j, Prod.ext ex ey⟩

private theorem box_shift_inj {W H S : ℤ} {q q' : ℤ × ℤ}
    (hq : q ∈ box W H) (hq' : q' ∈ box W H) {i j i' j' : ℤ}
    (he : shift W H S q i j = shift W H S q' i' j') : q = q' := by
  obtain ⟨hx,hy⟩ := mem_box.mp hq
  obtain ⟨hx',hy'⟩ := mem_box.mp hq'
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  dsimp [shift] at ex ey
  obtain ⟨h₁,h₂⟩ := representative_unique W H S _ _ _ _ (i'-i) (j'-j)
    hx hx' hy hy' (by linarith) (by linarith)
  exact Prod.ext h₁ h₂

/-- Select one translate satisfying a geometric predicate for each element
of a finite subset of the representative box. -/
private theorem select_translates {W H S : ℤ} {s : Finset (ℤ × ℤ)} {P : ℤ × ℤ → Prop}
    (hbox : s ⊆ box W H) (hex : ∀ q ∈ s, ∃ i j, P (shift W H S q i j)) :
    ∃ t : Finset (ℤ × ℤ), t.card = s.card ∧ (∀ z ∈ t, P z) ∧
      (∀ q ∈ s, ∃ i j, shift W H S q i j ∈ t) := by
  classical
  let f (q : ℤ × ℤ) := if h : q ∈ s then
    shift W H S q (hex q h).choose ((hex q h).choose_spec.choose)
    else q
  have hf (q : ℤ × ℤ) (hq : q ∈ s) :
      f q = shift W H S q (hex q hq).choose ((hex q hq).choose_spec.choose) := by
    simp [f,hq]
  refine ⟨s.image f, Finset.card_image_of_injOn ?_, ?_, ?_⟩
  · intro q hq q' hq' he
    rw [hf q hq, hf q' hq'] at he
    exact box_shift_inj (hbox hq) (hbox hq') he
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    rw [hf q hq]
    exact (hex q hq).choose_spec.choose_spec
  · intro q hq
    exact ⟨_, _, Finset.mem_image.mpr ⟨q,hq,hf q hq⟩⟩

def gridAt (z : ℤ × ℤ) := grid z.1 z.2
def microAt (z : ℤ × ℤ) := micro z.1 z.2
def period (m : ℕ) (i j : ℤ) := large (coarseRadius m) (coarseHeight m) i j

private theorem grid_shift (m : ℕ) (q : ℤ × ℤ) (i j : ℤ) :
    gridAt (shift (2*coarseRadius m) (coarseHeight m) (coarseRadius m) q i j) =
      gridAt q + period m i j := by
  unfold gridAt period
  rw [grid_add_period]
  congr 1
  dsimp [shift]
  ring

private def fineShift (m : ℕ) (q : ℤ × ℤ) (i j : ℤ) :=
  shift (10*scale m) (6*rows m) (5*scale m-3*rows m) q i j

private theorem micro_shift (m : ℕ) (q : ℤ × ℤ) (i j : ℤ) :
    microAt (fineShift m q i j) = microAt q + period m i j := by
  unfold microAt period coarseRadius coarseHeight
  rw [micro_add_period]
  congr 1
  dsimp [fineShift, shift]
  ring

private theorem period_neg (m : ℕ) (i j : ℤ) :
    period m (-i) (-j) = -period m i j := large_neg _ _ _ _

private theorem retained_shift (m : ℕ) (q : ℤ × ℤ) (i j : ℤ)
    (h : retained (coarseRadius m) (coarseHeight m) q.1 q.2) :
    retained (coarseRadius m) (coarseHeight m) (fineShift m q i j).1 (fineShift m q i j).2 := by
  convert retained_add_period (scale m) (rows m) q.1 q.2 i j h using 1 <;>
    simp [fineShift, shift, coarseRadius, coarseHeight]; ring

private theorem dist_sub_zero (x y : ℂ) : dist (x-y) 0 = dist x y := by
  simp [dist_eq_norm]

private def removed (m : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (microBox m).filter (fun q => ¬ retained (coarseRadius m) (coarseHeight m) q.1 q.2)

private theorem fine_count_split (m : ℕ) :
    (fineOrbits m).card + (removed m).card = (microBox m).card := by
  classical
  exact Finset.card_filter_add_card_filter_not _

private theorem microBox_area (m : ℕ) : ((microBox m).card : ℝ)*30 = area m := by
  have hr : 0 ≤ scale m := by unfold scale; omega
  have hh : 0 ≤ rows m := by have := coarseHeight_pos m; unfold coarseHeight at this; omega
  rw [microBox, Finset.card_product, Int.card_Ico, Int.card_Ico, sub_zero, sub_zero]
  have h1 : ((10*scale m).toNat : ℝ) = ((10*scale m : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 10*scale m by omega)
  have h2 : ((6*rows m).toNat : ℝ) = ((6*rows m : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 6*rows m by omega)
  rw [Nat.cast_mul, h1,h2]
  unfold area
  rw [← cast_coarseRadius, ← cast_coarseHeight]
  simp only [coarseRadius, coarseHeight, Int.cast_mul, Int.cast_ofNat]
  ring


private def gridShift (m : ℕ) (z : ℤ × ℤ) (i j : ℤ) : ℤ × ℤ :=
  shift (2*coarseRadius m) (coarseHeight m) (coarseRadius m) z i j

private theorem gridShift_add (m : ℕ) (z : ℤ × ℤ) (i j a b : ℤ) :
    gridShift m (gridShift m z i j) a b = gridShift m z (i+a) (j+b) := by
  apply Prod.ext <;> dsimp [gridShift,shift] <;> ring

private theorem gridShift_zero (m : ℕ) (z : ℤ × ℤ) : gridShift m z 0 0 = z := by
  apply Prod.ext <;> simp [gridShift,shift]

private theorem grid_rep (m : ℕ) (z : ℤ × ℤ) :
    ∃ q ∈ gridBox m, ∃ i j, z = gridShift m q i j :=
  box_rep _ _ _ (by linarith [coarseRadius_ge m]) (coarseHeight_pos m) z

private def gridRep (m : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := (grid_rep m z).choose

private theorem gridRep_spec (m : ℕ) (z : ℤ × ℤ) :
    gridRep m z ∈ gridBox m ∧ ∃ i j, z = gridShift m (gridRep m z) i j :=
  (grid_rep m z).choose_spec

private theorem gridRep_self (m : ℕ) {z : ℤ × ℤ} (hz : z ∈ gridBox m) :
    gridRep m z = z := by
  obtain ⟨hq,i,j,he⟩ := gridRep_spec m z
  apply box_shift_inj (W := 2*coarseRadius m) (H := coarseHeight m) (S := coarseRadius m)
    hq hz (i := i) (j := j) (i' := 0) (j' := 0)
  change gridShift m (gridRep m z) i j = gridShift m z 0 0
  rw [gridShift_zero, ← he]

private theorem gridRep_eq_iff (m : ℕ) (x y : ℤ × ℤ) :
    gridRep m x = gridRep m y ↔ ∃ i j, x = gridShift m y i j := by
  obtain ⟨hx,i,j,ex⟩ := gridRep_spec m x
  obtain ⟨hy,a,b,ey⟩ := gridRep_spec m y
  constructor
  · intro h
    refine ⟨i-a,j-b,?_⟩
    calc
      x = gridShift m (gridRep m x) i j := ex
      _ = gridShift m (gridRep m y) i j := by rw [h]
      _ = gridShift m (gridShift m (gridRep m y) a b) (i-a) (j-b) := by
        rw [gridShift_add]
        congr 1 <;> omega
      _ = gridShift m y (i-a) (j-b) := congrArg (fun z => gridShift m z (i-a) (j-b)) ey.symm
  · rintro ⟨c,d,h⟩
    have he : gridShift m (gridRep m x) i j = gridShift m (gridRep m y) (a+c) (b+d) := by
      calc
        _ = x := ex.symm
        _ = gridShift m y c d := h
        _ = gridShift m (gridShift m (gridRep m y) a b) c d :=
          congrArg (fun z => gridShift m z c d) ey
        _ = _ := gridShift_add _ _ _ _ _ _
    exact box_shift_inj hx hy he

private theorem gridRep_shift (m : ℕ) (z : ℤ × ℤ) (i j : ℤ) :
    gridRep m (gridShift m z i j) = gridRep m z :=
  (gridRep_eq_iff _ _ _).mpr ⟨i,j,rfl⟩

private theorem blockSite_shift (m : ℕ) (q f : ℤ × ℤ) (i j : ℤ) :
    blockSite (fineShift m q i j) f = gridShift m (blockSite q f) i j := by
  apply Prod.ext
  all_goals dsimp [blockSite, fineShift, gridShift, shift, coarseRadius, coarseHeight]
  all_goals ring

/-- Grid-site classes assigned to deleted microscopic discs. -/
private def deletedSites (m : ℕ) : Finset (ℤ × ℤ) :=
  ((removed m) ×ˢ block).image (fun p => gridRep m (blockSite p.1 p.2))

private theorem deletedSites_box (m : ℕ) : deletedSites m ⊆ gridBox m := by
  intro z hz
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
  exact (gridRep_spec m _).1

private theorem deletedSites_card (m : ℕ) :
    (deletedSites m).card = (removed m).card * 30 := by
  classical
  unfold deletedSites
  rw [Finset.card_image_of_injOn, Finset.card_product, block_card]
  intro p hp p' hp' he
  obtain ⟨hq,hf⟩ := Finset.mem_product.mp hp
  obtain ⟨hq',hf'⟩ := Finset.mem_product.mp hp'
  obtain ⟨i,j,h⟩ := (gridRep_eq_iff m _ _).mp he
  rw [← blockSite_shift] at h
  obtain ⟨h₁,h₂⟩ := block_unique hf hf' h
  have hqeq : p.1 = p'.1 := by
    apply box_shift_inj (W := 10*scale m) (H := 6*rows m) (S := 5*scale m-3*rows m)
      (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq').1
      (i := 0) (j := 0) (i' := i) (j' := j)
    simpa [shift, fineShift] using h₁
  exact Prod.ext hqeq h₂

private theorem deletedSites_area (m : ℕ) :
    ((deletedSites m).card : ℝ) = area m - 30*(fineOrbits m).card := by
  rw [deletedSites_card, Nat.cast_mul, Nat.cast_ofNat]
  have h := microBox_area m
  have hs : ((fineOrbits m).card : ℝ) + ((removed m).card : ℝ) = (microBox m).card := by
    exact_mod_cast fine_count_split m
  linarith

/-- A site whose assigned disc was deleted belongs to the deleted classes. -/
private theorem deleted_mem (m : ℕ) (q f : ℤ × ℤ) (hf : f ∈ block)
    (hn : ¬ retained (coarseRadius m) (coarseHeight m) q.1 q.2) :
    gridRep m (blockSite q f) ∈ deletedSites m := by
  classical
  have hW : 0 < 10*scale m := by unfold scale; omega
  have hH : 0 < 6*rows m := by have := coarseHeight_pos m; unfold coarseHeight at this; omega
  obtain ⟨q',hq',i,j,he⟩ := box_rep _ _ (5*scale m-3*rows m) hW hH q
  change q = fineShift m q' i j at he
  have hdel : ¬ retained (coarseRadius m) (coarseHeight m) q'.1 q'.2 := by
    intro hh
    apply hn
    rw [he]
    exact retained_shift m q' i j hh
  refine Finset.mem_image.mpr ⟨(q', f),
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq', hdel⟩, hf⟩, ?_⟩
  rw [he, blockSite_shift, gridRep_shift]

private theorem inner_deleted (m : ℕ) (z : ℤ × ℤ) (hz : dist (gridAt z) 0 < radius m) :
    gridRep m z ∈ deletedSites m := by
  obtain ⟨q,f,hf,he⟩ := block_exists z
  have hd := block_site_dist q f hf
  have hn : ¬ retained (coarseRadius m) (coarseHeight m) q.1 q.2 := by
    intro h
    have h0 := h 0 0
    rw [large_zero,cast_coarseRadius] at h0
    change radius m + smallRadius ≤ dist (microAt q) 0 at h0
    have ht := dist_triangle (microAt q) (gridAt z) 0
    rw [dist_comm (microAt q) (gridAt z)] at ht
    rw [he] at hz ht
    change dist (gridAt (blockSite q f)) (microAt q) ≤ smallRadius at hd
    linarith
  rw [he]
  exact deleted_mem m q f hf hn

private theorem repair_deleted (m : ℕ) {z : ℤ × ℤ} (hz : z ∈ repairOrbits m) :
    z ∈ deletedSites m := by
  classical
  obtain ⟨hq,hr⟩ := Finset.mem_filter.mp hz
  obtain ⟨q,f,hf,he⟩ := block_exists z
  have hd := block_site_dist q f hf
  have hn : ¬ retained (coarseRadius m) (coarseHeight m) q.1 q.2 := by
    intro h
    have hh := hr.2 q.1 q.2 h
    rw [he] at hh
    linarith
  have h := deleted_mem m q f hf hn
  rw [← he,gridRep_self m hq] at h
  exact h

private theorem deleted_outer (m : ℕ) {z : ℤ × ℤ} (hz : z ∈ deletedSites m) :
    ∃ i j, dist (gridAt (gridShift m z i j)) 0 < radius m+6 := by
  classical
  obtain ⟨p,hp,hz'⟩ := Finset.mem_image.mp hz
  obtain ⟨hq,hf⟩ := Finset.mem_product.mp hp
  have hn := (Finset.mem_filter.mp hq).2
  unfold retained at hn
  push Not at hn
  obtain ⟨i,j,h⟩ := hn
  have hdist := block_site_dist p.1 p.2 hf
  let x := blockSite p.1 p.2
  let y := gridShift m x (-i) (-j)
  have hnear : dist (gridAt y) 0 < radius m+6 := by
    change dist (gridAt (shift (2 * coarseRadius m) (coarseHeight m)
      (coarseRadius m) x (-i) (-j))) 0 < _
    rw [grid_shift,period_neg,← sub_eq_add_neg,dist_sub_zero]
    have ht := dist_triangle (gridAt x) (microAt p.1) (period m i j)
    change dist (gridAt x) (microAt p.1) ≤ smallRadius at hdist
    change dist (microAt p.1) (period m i j) < (coarseRadius m:ℝ)+smallRadius at h
    rw [cast_coarseRadius] at h
    linarith [smallRadius_lt_three]
  have hbox := deletedSites_box m hz
  have hsame : gridRep m y = gridRep m z := by
    rw [gridRep_shift, gridRep_self m hbox]
    exact hz'
  obtain ⟨a,b,he⟩ := (gridRep_eq_iff m _ _).mp hsame
  exact ⟨a,b,he ▸ hnear⟩

private theorem grid_unique_in_disk (m : ℕ) (q : ℤ × ℤ) (i j a b : ℤ)
    (hz : dist (gridAt (gridShift m q i j)) 0 < radius m)
    (ht : dist (gridAt (gridShift m q a b)) 0 < radius m) :
    gridShift m q i j = gridShift m q a b := by
  by_cases hh : i ≠ a ∨ j ≠ b
  · have hsep := large_separation (coarseRadius m) (coarseHeight m) i j a b
      (by linarith [coarseRadius_ge m]) (coarseHeight_sq m) hh
    rw [cast_coarseRadius] at hsep
    have hdist : dist (gridAt (gridShift m q i j)) (gridAt (gridShift m q a b)) =
        dist (period m i j) (period m a b) := by
      unfold gridShift
      rw [grid_shift,grid_shift,dist_add_left]
    have htriangle := dist_triangle (gridAt (gridShift m q i j)) 0 (gridAt (gridShift m q a b))
    rw [hdist,dist_comm 0 (gridAt (gridShift m q a b))] at htriangle
    change 2*radius m ≤ dist (period m i j) (period m a b) at hsep
    linarith
  · push Not at hh
    rw [hh.1,hh.2]

/-- Choose representatives in the outer disc, prioritising sites in the
open large disc. This realises the torus comparison by distinct lifts. -/
private theorem deleted_lifts (m : ℕ) :
    ∃ u : Finset (ℤ × ℤ), u.card = (deletedSites m).card ∧
      (∀ z ∈ u, dist (gridAt z) 0 < radius m+6) ∧
      (∀ z : ℤ × ℤ, dist (gridAt z) 0 < radius m → z ∈ u) ∧
      (∀ z ∈ deletedSites m, ∃ i j, gridShift m z i j ∈ u) := by
  classical
  let P := fun z => dist (gridAt z) 0 < radius m+6 ∧
    ((∃ i j, dist (gridAt (gridShift m z i j)) 0 < radius m) →
      dist (gridAt z) 0 < radius m)
  obtain ⟨u,hu,hP,hrep⟩ :=
    select_translates (W := 2*coarseRadius m) (H := coarseHeight m) (S := coarseRadius m)
      (s := deletedSites m) (P := P) (deletedSites_box m) (by
        intro z hz
        by_cases hi : ∃ i j, dist (gridAt (gridShift m z i j)) 0 < radius m
        · obtain ⟨i,j,hij⟩ := hi
          refine ⟨i,j,?_⟩
          change P (gridShift m z i j)
          exact ⟨by linarith,fun _ => hij⟩
        · obtain ⟨i,j,hij⟩ := deleted_outer m hz
          refine ⟨i,j,⟨hij,?_⟩⟩
          rintro ⟨a,b,hab⟩
          change dist (gridAt (gridShift m (gridShift m z i j) a b)) 0 < _ at hab
          rw [gridShift_add] at hab
          exact (hi ⟨i+a,j+b,hab⟩).elim)
  refine ⟨u,hu,fun z hz => (hP z hz).1,?_,hrep⟩
  intro z hz
  have hdel := inner_deleted m z hz
  obtain ⟨_,i,j,he⟩ := gridRep_spec m z
  obtain ⟨a,b,hab⟩ := hrep _ hdel
  change gridShift m (gridRep m z) a b ∈ u at hab
  have hi : dist (gridAt (gridShift m (gridRep m z) a b)) 0 < radius m := by
    apply (hP _ hab).2
    refine ⟨i-a,j-b,?_⟩
    rw [gridShift_add,show a+(i-a)=i by omega,show b+(j-b)=j by omega,← he]
    exact hz
  have hEq := grid_unique_in_disk m (gridRep m z) i j a b (he ▸ hz) hi
  rwa [he,hEq]

/-- The single area comparison of Lemma 4.1 of the paper. -/
theorem familyCountingEstimates : FamilyCountingEstimates := by
  classical
  have h (m : ℕ) :
      Real.pi*(radius m-1)^2 + ((repairOrbits m).card : ℝ) ≤
        area m - 30*(fineOrbits m).card ∧
      area m - 30*(fineOrbits m).card ≤ Real.pi*(radius m+7)^2 := by
    obtain ⟨u,hu,houter,hinner,hrep⟩ := deleted_lifts m
    obtain ⟨s,hs,hP,_⟩ :=
      select_translates (W := 2*coarseRadius m) (H := coarseHeight m) (S := coarseRadius m)
        (s := repairOrbits m)
        (P := fun z => z ∈ u ∧ needsRepair (coarseRadius m) (coarseHeight m) z.1 z.2)
        (fun q hq => (Finset.mem_filter.mp hq).1) (by
          intro z hz
          obtain ⟨i,j,hij⟩ := hrep z (repair_deleted m hz)
          refine ⟨i,j,hij,?_⟩
          have h := needsRepair_add_period (scale m) (rows m) z.1 z.2 i j
            (Finset.mem_filter.mp hz).2
          convert h using 1 <;> dsimp [shift, coarseRadius, coarseHeight]; ring)
    have hb := square_sandwich u s (R := radius m)
      (by
        rw [← cast_coarseRadius]
        exact_mod_cast (show 1 ≤ coarseRadius m by linarith [coarseRadius_ge m]))
      (fun z hz => (hP z hz).1) hinner houter (by
        intro z hz
        have hh := (hP z hz).2.1 0 0
        rw [large_zero,cast_coarseRadius] at hh
        exact hh)
    rw [hu,hs,deletedSites_area] at hb
    exact hb
  exact ⟨fun m => (h m).1,fun m => (h m).2⟩


/-- One coarse orbit, followed by the retained fine and repair orbits. -/
abbrev DiscIndex (m : ℕ) :=
  Option ({q // q ∈ fineOrbits m} ⊕ {q // q ∈ repairOrbits m})
def referenceDisc (m : ℕ) : DiscIndex m → ℂ × ℝ
  | none => (0, coarseRadius m)
  | some (.inl q) => (microAt q, smallRadius)
  | some (.inr q) => (gridAt q, repairRadius (coarseRadius m))

theorem card_discIndex (m : ℕ) :
    Fintype.card (DiscIndex m) = 1 + (fineOrbits m).card + (repairOrbits m).card := by
  simp only [DiscIndex, Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
  omega

private theorem gridAt_injective : Function.Injective gridAt := by
  intro x y h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  change (x.1:ℝ) = (y.1:ℝ) at h1
  change (x.2:ℝ) = (y.2:ℝ) at h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

private theorem microAt_injective : Function.Injective microAt := by
  intro x y h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  change 6*(x.1:ℝ)+3*x.2+1/2 = 6*(y.1:ℝ)+3*y.2+1/2 at h1
  change 5*(x.2:ℝ)+1/2 = 5*(y.2:ℝ)+1/2 at h2
  have h2' : (x.2:ℝ) = (y.2:ℝ) := by linarith
  have h1' : (x.1:ℝ) = (y.1:ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')

private theorem repair_shift (m : ℕ) (q : ℤ × ℤ) (i j : ℤ)
    (h : needsRepair (coarseRadius m) (coarseHeight m) q.1 q.2) :
    needsRepair (coarseRadius m) (coarseHeight m)
      (shift (2*coarseRadius m) (coarseHeight m) (coarseRadius m) q i j).1
      (shift (2*coarseRadius m) (coarseHeight m) (coarseRadius m) q i j).2 := by
  convert needsRepair_add_period (scale m) (rows m) q.1 q.2 i j h using 1 <;>
    simp [shift, coarseRadius, coarseHeight]; ring

private theorem shift_undo (W H S : ℤ) (q : ℤ × ℤ) (i j : ℤ) :
    shift W H S (shift W H S q i j) (-i) (-j) = q := by
  apply Prod.ext <;> dsimp [shift] <;> ring

theorem referenceDisc_mem (m : ℕ) (k : DiscIndex m) :
    Disc (coarseRadius m) (coarseHeight m) (referenceDisc m k).1 (referenceDisc m k).2 := by
  classical
  rcases k with - | (q | q)
  · simpa [referenceDisc, large_zero] using
      Disc.coarse (R := coarseRadius m) (H := coarseHeight m) 0 0
  · exact Disc.fine _ _ (Finset.mem_filter.mp q.property).2
  · exact Disc.repair _ _ (Finset.mem_filter.mp q.property).2

/-- Every disc is a period translate of one of the finite representatives. -/
theorem referenceDisc_complete (m : ℕ) {c : ℂ} {r : ℝ}
    (h : Disc (coarseRadius m) (coarseHeight m) c r) :
    ∃ (k : DiscIndex m) (i j : ℤ),
      c = (referenceDisc m k).1 + period m i j ∧ r = (referenceDisc m k).2 := by
  classical
  cases h with
  | coarse a b => exact ⟨none,a,b,by simp [referenceDisc,period],rfl⟩
  | fine a b h =>
    have hW : 0 < 10*scale m := by unfold scale; omega
    have hH : 0 < 6*rows m := by have := coarseHeight_pos m; unfold coarseHeight at this; omega
    obtain ⟨q,hq,i,j,he⟩ := box_rep _ _ (5*scale m-3*rows m) hW hH (a,b)
    change (a,b) = fineShift m q i j at he
    have hq' : retained (coarseRadius m) (coarseHeight m) q.1 q.2 := by
      have hr := retained_shift m (a,b) (-i) (-j) h
      rw [he] at hr
      unfold fineShift at hr
      rw [shift_undo] at hr
      exact hr
    refine ⟨some (.inl ⟨q,Finset.mem_filter.mpr ⟨hq,hq'⟩⟩),i,j,?_,rfl⟩
    change microAt (a,b) = microAt q + period m i j
    rw [he,micro_shift]
  | repair a b h =>
    have hW : 0 < 2*coarseRadius m := by linarith [coarseRadius_ge m]
    obtain ⟨q,hq,i,j,he⟩ := box_rep _ _ (coarseRadius m) hW (coarseHeight_pos m) (a,b)
    have hq' : needsRepair (coarseRadius m) (coarseHeight m) q.1 q.2 := by
      have hr := repair_shift m (a,b) (-i) (-j) h
      rw [he, shift_undo] at hr
      exact hr
    refine ⟨some (.inr ⟨q,Finset.mem_filter.mpr ⟨hq,hq'⟩⟩),i,j,?_,rfl⟩
    change gridAt (a,b) = gridAt q + period m i j
    rw [he,grid_shift]

/-- Representatives of the same disc orbit have equal indices. -/
theorem referenceDisc_unique (m : ℕ) (k l : DiscIndex m) (i j a b : ℤ)
    (hc : (referenceDisc m k).1 + period m i j = (referenceDisc m l).1 + period m a b)
    (hr : (referenceDisc m k).2 = (referenceDisc m l).2) : k = l := by
  classical
  have hR : (30:ℝ) ≤ coarseRadius m := by exact_mod_cast coarseRadius_ge m
  have hs : smallRadius < 3 := smallRadius_lt_three
  have hs' : 1 < smallRadius := by nlinarith [smallRadius_sq, smallRadius_pos]
  have he : repairRadius (coarseRadius m) ≤ 1/4 := by
    unfold repairRadius
    apply (div_le_iff₀ (by linarith : 0 < 4*(coarseRadius m:ℝ)+4)).2
    linarith
  rcases k with - | (x | x) <;> rcases l with - | (y | y)
  all_goals try rfl
  all_goals simp only [referenceDisc] at hc hr
  all_goals try linarith
  · rw [← micro_shift, ← micro_shift] at hc
    have hh := box_shift_inj
      (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp y.property).1
      (microAt_injective hc)
    have he : x = y := Subtype.ext hh
    rw [he]
  · rw [← grid_shift, ← grid_shift] at hc
    have hh := box_shift_inj
      (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp y.property).1
      (gridAt_injective hc)
    have he : x = y := Subtype.ext hh
    rw [he]

/-- The grid numerator comes from one representative per period orbit. -/
theorem grid_reference_exists (m : ℕ) (z : ℤ × ℤ) :
    ∃ q ∈ gridBox m, ∃ i j, gridAt z = gridAt q + period m i j := by
  have hw : 0 < 2*coarseRadius m := by linarith [coarseRadius_ge m]
  obtain ⟨q,hq,i,j,he⟩ := box_rep _ _ (coarseRadius m) hw (coarseHeight_pos m) z
  exact ⟨q,hq,i,j,by rw [he,grid_shift]⟩

theorem grid_reference_unique (m : ℕ) {q q' : ℤ × ℤ}
    (hq : q ∈ gridBox m) (hq' : q' ∈ gridBox m) {i j a b : ℤ}
    (he : gridAt q + period m i j = gridAt q' + period m a b) : q = q' := by
  rw [← grid_shift, ← grid_shift] at he
  exact box_shift_inj hq hq' (gridAt_injective he)

/-- The period generators are independent over the integers. -/
theorem period_injective (m : ℕ) {i j a b : ℤ}
    (he : period m i j = period m a b) : i = a ∧ j = b := by
  by_contra hn
  have hh : i ≠ a ∨ j ≠ b := by tauto
  have hs := large_separation (coarseRadius m) (coarseHeight m) i j a b
    (by linarith [coarseRadius_ge m]) (coarseHeight_sq m) hh
  change 2*(coarseRadius m:ℝ) ≤ dist (period m i j) (period m a b) at hs
  rw [he, dist_self, cast_coarseRadius] at hs
  linarith [radius_pos m]

theorem family_radius_pos (m : ℕ) {c : ℂ} {r : ℝ}
    (h : Disc (coarseRadius m) (coarseHeight m) c r) : 0 < r := by
  rcases disc_radius_options h with rfl | rfl | rfl
  · rw [cast_coarseRadius]
    exact radius_pos m
  · exact smallRadius_pos
  · exact repairRadius_pos (by linarith [coarseRadius_ge m])

theorem familyScore_orbit_ratio (m : ℕ) :
    familyScore m = (gridBox m).card / (Fintype.card (DiscIndex m) : ℝ) := by
  rw [gridBox_area, card_discIndex]
  simp [familyScore, score]


end

end Achievability

end
