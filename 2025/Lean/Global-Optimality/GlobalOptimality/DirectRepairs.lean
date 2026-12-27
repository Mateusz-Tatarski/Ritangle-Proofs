import GlobalOptimality.WeightedRepairs
import GlobalOptimality.RadiusCases

/-! # The direct intervals of Section 7

A direct row has no edge transfers, overlaps or repair deductions.
The vertex amounts are the full unit-area charge and the large-radius
collar from the mixed-face table. As in the paper, the support discs
are built after shrinking the middle radius by 0.885.
-/

namespace GlobalOptimality.Repairs
open FinalDensity Real Finset
open scoped EuclideanGeometry Classical
noncomputable section

variable {A : Arrangement} {C : Candidate A}

def directRate (C : Candidate A) : ℝ :=
  if 100 ≤ C.classes.r^2 then 0.011 else mixedRate C

def directCharge (r R c u : ℝ) : ℝ :=
  if u = R then largeCost R r c else if u = r then 2*√3*r^2 else 0

def reducedSize (r R u : ℝ) : ℝ :=
  if u = R then R else 0.885*r

/-- Local numerical comparisons for the direct rows. Here a zero
label is a filler, and the other labels are the original radii.
The first separation condition is for the support packing and the
second one records the unshrunk separation of original centres. -/
def DirectChecks : Prop :=
  ∀ (r R c : ℝ), 0 < r → 75 ≤ R → 581/64 < r^2 →
    (r^2 < 100 ∨ (R < 900 ∧ 4*r < R)) →
    c = (if 100 ≤ r^2 then 0.011 else
      if R < 900 then if r^2 < 35 then 0.035 else 0.025 else 0.045) →
    ∀ (x : Fin 3 → ℂ) (u : Fin 3 → ℝ) (o : ℂ) (s : ℝ),
      0 ≤ s → s ≤ 0.885*r →
      (∀ i, u i = 0 ∨ u i = r ∨ u i = R) →
      (∀ i, dist o (x i) = reducedSize r R (u i) + s) →
      (∀ i j, i ≠ j → reducedSize r R (u i) + reducedSize r R (u j) ≤ dist (x i) (x j)) →
      (∀ i j, i ≠ j → u i + u j ≤ dist (x i) (x j)) →
      (∀ i, ∀ z ∈ segment ℝ (x (i+1)) (x (i+2)), reducedSize r R (u i) < dist z (x i)) →
      (∑ i, ∠ (x (i+1)) (x i) (x (i+2)) / (2*π) * directCharge r R c (u i)) ≤
        dist (x 2) (x 0) * dist (x 1) (x 0) * sin (∠ (x 1) (x 0) (x 2)) / 2

theorem direct_large (hr : 100 ≤ C.classes.r^2) : Direct C := by
  refine (SiteCap.middle_rate hr).mono le_rfl ?_
  gcongr
  norm_num

theorem direct_gain (hr : 581/64 < C.classes.r^2)
    (hr' : C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) :
    exteriorRate C ≤ (14/15-0.000006)*directRate C*C.classes.r := by
  unfold directRate
  split
  · next hq =>
    have h₁ : 10 ≤ C.classes.r := by nlinarith [C.classes.hs']
    unfold exteriorRate
    rw [ite_eq_left (hr'.resolve_left (not_lt_of_ge hq)).1]
    linarith
  · let w : Rate := ⟨0,le_rfl,by norm_num⟩
    simpa [w,Rate.p,Rate.g] using w.gain C hr

def directWeight (C : Candidate A) (i : Fin A.orbitCount) (_ : Period) : ℝ :=
  directCharge C.classes.r C.classes.R (directRate C) (A.radius i)

private theorem direct_site (hs : C.classes.s < 1/√2) (hd : Direct C)
    (i : Fin A.orbitCount) (z : Period) :
    if A.radius i = C.classes.R then
      largeCost C.classes.R C.classes.r (directRate C) ≤ directWeight C i z
    else ((A.assignedSites i z).card-2)/(14/15-0.000006) ≤ directWeight C i z := by
  have h : ((A.assignedSites i z).card:ℝ) ≤
      (discSiteFinset (A.orbitPosition i z) (A.radius i)).card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  unfold directWeight directCharge
  split
  · exact le_rfl
  · next hi =>
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 14/15-0.000006)]
    rcases C.classes.all i with he|he|he
    · rw [he] at h
      rw [he,ite_eq_right C.classes.hsr.ne]
      linarith [SiteCap.two hs (A.orbitPosition i z)]
    · rw [he] at h
      rw [he,ite_eq_left rfl]
      linarith [hd (A.orbitPosition i z)]
    · exact (hi he).elim

variable {X : Finset ℂ} (P : SupportedPacking A (C.relevant ⊕ X))

def label (C : Candidate A) (X : Finset ℂ) : C.relevant ⊕ X → ℝ :=
  Sum.elim (fun i => A.radius i) (fun _ => 0)

private theorem direct_bound (h : DirectChecks) (hr : 581/64 < C.classes.r^2)
    (hr' : C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R))
    (hb : P.b = 0.885*C.classes.r)
    (hi : ∀ i : C.relevant, P.centre (.inl i) = A.centre i ∧
      P.radius (.inl i) = C.comparisonRadius (0.885*C.classes.r) i)
    (hf : ∀ x : X, P.centre (.inr x) = x ∧ P.radius (.inr x) = 0.885*C.classes.r)
    (f : P.Face) (z : Period) :
    (∑ i, P.cornerAngle (f,i) / (2*π) *
      ((C.original X (f.corner i).1).elim 0 (fun j => directWeight C j (z+(f.corner i).2)))) ≤
        P.faceArea f := by
  let u := fun i => label C X (f.corner i).1
  let x := P.facePoints f
  let s := P.clearance (f.corner 0) f.centre
  have hsize (a : C.relevant ⊕ X) :
      P.radius a = reducedSize C.classes.r C.classes.R (label C X a) := by
    cases a with
    | inl i => exact (hi i).2
    | inr i => simp [label,reducedSize,(hf i).2,C.classes.hR.ne]
  have hne (i j : Fin 3) (hij : i ≠ j) : f.corner i ≠ f.corner j :=
    fun he => hij ((P.faceTriangle f).independent.injective (congrArg P.position he))
  have hlocal := h C.classes.r C.classes.R (directRate C) C.classes.hs' C.radius_lower
    hr hr' rfl x u f.centre s f.support.1.nonneg (f.support.1.small.le.trans_eq hb)
  have hlabels (i : Fin 3) : u i = 0 ∨ u i = C.classes.r ∨ u i = C.classes.R := by
    unfold u
    cases (f.corner i).1 with
    | inl j =>
      rcases mem_union.mp j.property with hm|hl
      · exact Or.inr (Or.inl (mem_filter.mp hm).2)
      · exact Or.inr (Or.inr (mem_filter.mp hl).2)
    | inr _ => exact Or.inl rfl
  have htan (i : Fin 3) : dist f.centre (x i) =
      reducedSize C.classes.r C.classes.R (u i) + s := by
    rw [← hsize]
    exact f.support.2 i
  have hsep (i j : Fin 3) (hij : i ≠ j) :
      reducedSize C.classes.r C.classes.R (u i) + reducedSize C.classes.r C.classes.R (u j) ≤
        dist (x i) (x j) := by
    unfold u
    rw [← hsize,← hsize]
    exact P.separate (hne i j hij)
  have hreal (i j : Fin 3) (hij : i ≠ j) : u i + u j ≤ dist (x i) (x j) := by
    have hh := hsep i j hij
    unfold u x SupportedPacking.facePoints at hh ⊢
    generalize ha : f.corner i = a at hh ⊢
    generalize hd : f.corner j = d at hh ⊢
    have hne' : a ≠ d := ha ▸ hd ▸ hne i j hij
    rcases a with ⟨a,g⟩
    rcases d with ⟨d,k⟩
    rcases a with a|a <;> rcases d with d|d
    · have h₁ : (a.val : Fin A.orbitCount) ≠ d.val ∨ g.1 ≠ k.1 ∨ g.2 ≠ k.2 := by
        by_contra! he
        exact hne' (Prod.ext (congrArg Sum.inl (Subtype.ext he.1)) (Prod.ext he.2.1 he.2.2))
      have h₂ := A.separate a d g.1 g.2 k.1 k.2 h₁
      have ht (v : ℤ × ℤ) : A.periodTranslation v = (v.1:ℂ)*A.u + (v.2:ℂ)*A.v := by
        apply Complex.ext <;> simp [Arrangement.periodTranslation,Arrangement.periodPoint,point]
      simpa [label,SupportedPacking.position,ht,(hi a).1,(hi d).1,
        add_assoc,add_comm,add_left_comm] using h₂
    · simp [label, reducedSize,C.classes.hR.ne] at hh ⊢
      rcases C.classes.all a with he|he|he <;> simp only [he] at hh ⊢
      · simp [(C.classes.hsr.trans C.classes.hrR).ne] at hh
        linarith [C.classes.hs',C.classes.hsr]
      · simp [C.classes.hrR.ne] at hh
        linarith [C.classes.hs']
      · simp at hh
        linarith [C.classes.hs']
    · simp [label, reducedSize,C.classes.hR.ne] at hh ⊢
      rcases C.classes.all d with he|he|he <;> simp only [he] at hh ⊢
      · simp [(C.classes.hsr.trans C.classes.hrR).ne] at hh
        linarith [C.classes.hs',C.classes.hsr]
      · simp [C.classes.hrR.ne] at hh
        linarith [C.classes.hs']
      · simp at hh
        linarith [C.classes.hs']
    · simp [label]
  have hopp (i : Fin 3) (y : ℂ) (hy : y ∈ segment ℝ (x (i+1)) (x (i+2))) :
      reducedSize C.classes.r C.classes.R (u i) < dist y (x i) := by
    unfold u
    rw [← hsize]
    exact P.opposite_segment f.support.1
      (hne i (i+1) (by fin_cases i <;> decide)) (hne i (i+2) (by fin_cases i <;> decide))
      (f.support.2 i) (f.support.2 (i+1)) (f.support.2 (i+2)) hy
  have hh := hlocal hlabels htan hsep hreal hopp
  have ha : dist (x 2) (x 0) * dist (x 1) (x 0) * sin (∠ (x 1) (x 0) (x 2)) =
      2 * P.faceArea f := (P.faceArea_at f 0).symm
  rw [ha] at hh
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hh
  unfold u
  cases (f.corner i).1
  · rfl
  · simp [Candidate.original, label,directCharge,C.classes.hR.ne,C.classes.hs'.ne]

theorem Direct.existsPlan (hd : Direct C) (h : DirectChecks)
    (hs : C.classes.s < 1/√2) (hr : 581/64 < C.classes.r^2)
    (hr' : C.classes.r^2 < 100 ∨ (C.classes.R < 900 ∧ 4*C.classes.r < C.classes.R)) :
    ExistsPlan C := by
  have hr₀ := C.classes.hs'
  obtain ⟨X,P,hb,hi,hf⟩ := C.reduced_extension (b := 0.885*C.classes.r)
    (by positivity) (by linarith)
  let I := P.incidences (C.original X) (C.original_inj X) (fun _ _ => 0)
    (fun _ => ⟨0, by simp⟩) (fun _ _ => by simp) (fun _ => 0) (fun _ _ => 0)
  let L : Allocation A P.FaceIndex I Empty :=
    ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, fun j => j.elim, by
      rintro (f|i) z <;> simp [I,SupportedPacking.incidences,SupportedPacking.extendFace]⟩
  refine ⟨P.FaceIndex,Empty,inferInstance,inferInstance,⟨⟨1,14/15-0.000006,directRate C,
    by norm_num,by norm_num,by norm_num,by simpa using direct_gain hr hr', I,L,
    directWeight C,fun i => ⟨|directWeight C i 0|,fun _ => le_rfl⟩,?_,?_,?_⟩⟩⟩
  · unfold I
    apply P.local_bound
    · intro f z
      rw [P.real_payment]
      simpa using direct_bound P h hr hr' hb hi hf f z
    · intro i hnone z
      rw [directWeight,directCharge,C.omitted X i hnone,
        ite_eq_right (C.classes.hsr.trans C.classes.hrR).ne,ite_eq_right C.classes.hsr.ne]
  · intro i z
    simpa [Allocation.credit] using direct_site hs hd i z
  · unfold I
    rw [P.allEdgeCost_sum]
    simp

/-- Only the intervals in which the individual cap fails require
a weighted row. The high-radius cap is already proved in Lean. -/
theorem faceTests (hd : DirectChecks) (hw : WeightedChecks) : FaceTests := by
  intro A C hs hr hr'
  change ExistsPlan C
  by_cases hd' : Direct C
  · exact hd'.existsPlan hd hs hr hr'
  · exact hw.existsPlan C hs hr (lt_of_not_ge (fun hq => hd' (direct_large hq))) hd'

end
end GlobalOptimality.Repairs
