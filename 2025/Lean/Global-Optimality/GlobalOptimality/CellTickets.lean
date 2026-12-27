import GlobalOptimality.CellVacant

/-! # Charging exhibited losses to the actual occupants

A ticket uses the owner selected in the original periodic covering.
Only coordinates of that owner and its sites change under the local
symmetry of the square lattice. No period is assumed to be integral.
-/
namespace GlobalOptimality.Cells
open Mixed Real FinalDensity SupportedPacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {A : Arrangement} {C : Candidate A} {X : Finset ℂ}
    {P : SupportedPacking A (C.relevant ⊕ X)} {d : Fee} {w : Line}
open Finset

def residents (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (f : P.Face) (z : FinalDensity.Period) :=
  (P.inside C.classes.s f).image (fun a => a.translate z)

def loss {s : ℝ} (G : Grants A s) (a : DiscAddress A) : ℝ :=
  4-((unused G a).card:ℝ)

theorem loss_nonnegative {f : P.Face} {z : FinalDensity.Period} (hs : C.classes.s < 1)
    (G : Grants A C.classes.r) (a : DiscAddress A) (ha : a ∈ residents C P f z) :
    0 ≤ loss G a := by
  have he := ((P.translated_inside _ _ _ _).mp ha).1
  have hc := small_disc_capacity (he.trans_lt hs) (unused G a)
    (fun _ hy => (assigned_mem.mp (mem_filter.mp hy).1).2)
  exact sub_nonneg.mpr (by exact_mod_cast hc)

theorem deduction_nonnegative (hs : C.classes.s < 1)
    (G : Grants A C.classes.r) (f : P.Face) (z : FinalDensity.Period) :
    0 ≤ FaceDeduction P G f z :=
  sum_nonneg (loss_nonnegative (P := P) (f := f) (z := z) hs G)

namespace Chart

variable {r : MeshWords.Raster} (Q : Chart r)

def imagePoint (c : ℂ) := asComplex (Q.move (xy c))

theorem preserved (a b : ℂ) : dist (Q.imagePoint a) (Q.imagePoint b) = dist a b := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [imagePoint,imagePoint,complex_distance,Q.distance,xy_dist]

theorem grid_dist (a : ℂ) (y : Lattice) :
    dist (grid (Q.site y).1 (Q.site y).2) (Q.imagePoint a) = dist (grid y.1 y.2) a := by
  have he : Q.imagePoint (grid y.1 y.2) = grid (Q.site y).1 (Q.site y).2 := by
    rw [imagePoint,xy_grid,Q.map_site]; rfl
  rw [← he,Q.preserved]

end Chart

namespace Cut
variable {E : Run C P d w} {f : P.Face} {z : FinalDensity.Period} (H : Cut E f z)
variable (Q : Chart w.j.mesh)

theorem ungranted (a : DiscAddress A) (y : Lattice) (hy : y ∈ Q.grant (unused E.grants a)) :
    ¬(Q.plot H.plot).granted y := by
  obtain ⟨x,rfl⟩ := Q.site.surjective y
  rw [Q.mem] at hy
  rw [Q.granted,H.granted]
  rintro ⟨l,hl⟩
  rw [← H.grants] at hl
  exact (mem_filter.mp hy).2 ⟨_,hl⟩

variable {b : Frame} {k : ℕ}

theorem issued (h : H.seen) (he : H.Short C.classes.s)
    (fit : (Q.plot H.plot).Fits b w.j.mesh) (hl : 707/1000 ≤ C.classes.s)
    (hs : C.classes.s < 1) (hp : ticket w.j b (Q.plot H.plot).p w.R k ≠ 0) :
    ∃ a ∈ residents C P f z, dist (grid (decode k).1 (decode k).2) (Q.imagePoint a.position) ≤ C.classes.s ∧
      ticket w.j b (Q.plot H.plot).p w.R k ≤ loss E.grants a := by
  unfold ticket at hp ⊢
  dsimp only at hp ⊢
  split_ifs at hp ⊢ with htk
  · obtain ⟨hm,hv⟩ := Bool.and_eq_true_iff.mp htk
    have hmiss := fit.missed hm
    obtain ⟨x,hx⟩ := Q.site.surjective (decode k)
    rw [← hx,Q.missed] at hmiss
    let a := A.siteOwner x
    have hr : a.size = C.classes.s := H.owner h hmiss
    have hz : dist (grid (decode k).1 (decode k).2) (Q.imagePoint a.position) ≤ C.classes.s := by
      rw [← hx,Q.grid_dist,← hr]
      exact A.siteOwner_covers x
    refine ⟨a,(P.translated_inside _ _ _ _).mpr ⟨hr,H.trapped hmiss he⟩,hz,?_⟩
    have sep : ∀ p, (Q.plot H.plot).vertex p →
        C.classes.r+C.classes.s ≤ dist (Q.imagePoint a.position) (asComplex p) := by
      intro p hp
      obtain ⟨i,rfl⟩ := (H.point_iff Q _).mp hp
      rw [← hr,← Chart.imagePoint,Q.preserved]
      exact H.owner_sep hmiss i
    have cov : ∀ y ∈ Q.grant (unused E.grants a),
        dist (grid y.1 y.2) (Q.imagePoint a.position) ≤ C.classes.s := by
      intro y hy
      obtain ⟨u,rfl⟩ := Q.site.surjective y
      rw [Q.mem] at hy
      rw [Q.grid_dist,← hr]
      exact (assigned_mem.mp (mem_filter.mp hy).1).2
    have ht := vacant_bound fit E.validLine.gauge hl hs hz sep cov (H.ungranted Q a) hv
    rw [Q.card] at ht
    unfold loss
    rw [le_sub_iff_add_le',← Nat.cast_add]
    exact_mod_cast ht
  contradiction

theorem wasted (h : H.seen) (he : H.Short C.classes.s)
    (fit : (Q.plot H.plot).Fits b w.j.mesh) (hl : 707/1000 ≤ C.classes.s)
    (hs : C.classes.s < 1) (x : ℕ) :
    (waste w.j b (Q.plot H.plot).p w.R x : ℝ) ≤ FaceDeduction P E.grants f z := by
  let y := x >>> 66
  let T := ticket w.j b (Q.plot H.plot).p w.R
  let S := residents C P f z
  have nn : ∀ a ∈ S, 0 ≤ loss E.grants a := loss_nonnegative hs _
  have one (v : ℕ) : (T v : ℝ) ≤ ∑ a ∈ S, loss E.grants a := by
    by_cases h₁ : T v = 0
    · rw [h₁,Nat.cast_zero]
      exact sum_nonneg nn
    obtain ⟨a,ha,_,hb⟩ := H.issued Q h he fit hl hs h₁
    exact hb.trans (single_le_sum nn ha)
  change (↑(T x + if separate (decode x) (decode y) then T y else 0) : ℝ) ≤
    ∑ a ∈ S, loss E.grants a
  split
  · next hsep =>
    by_cases hx : T x = 0
    · rw [hx,zero_add]; exact one _
    by_cases hy : T y = 0
    · rw [hy,add_zero]; exact one _
    obtain ⟨a,ha,h₁,h₂⟩ := H.issued Q h he fit hl hs hx
    obtain ⟨a',ha',h₁',h₂'⟩ := H.issued Q h he fit hl hs hy
    have hn : a ≠ a' := by
      rintro rfl
      exact separated_owners hs h₁ h₁' hsep
    have sub : ({a,a'} : Finset (DiscAddress A)) ⊆ S := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha ha'
    rw [Nat.cast_add]
    refine (add_le_add h₂ h₂').trans ?_
    have hb := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nn i hi)
    rwa [sum_pair hn] at hb
  rw [add_zero]; exact one _

end Cut
end
end GlobalOptimality.Cells
