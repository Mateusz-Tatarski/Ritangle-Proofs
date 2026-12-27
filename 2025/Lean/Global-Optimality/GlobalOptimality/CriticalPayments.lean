import GlobalOptimality.CriticalRound

/-! # The transport of the residual charges -/

namespace GlobalOptimality.Critical
open Finset FinalDensity
open scoped Classical
noncomputable section

variable {A : Arrangement} (C : Classes A)

def otherOwners (a : Label A) : Set ℂ :=
  {z | ∃ d : DiscAddress A, d.size = C.r ∧ d ≠ address a ∧ z = d.position - (address a).position}

theorem ownerVectors (a : Label A) (ha : (address a).size = C.r) :
    Owners C.r (otherOwners C a) := by
  constructor
  · rintro _ ⟨d,hd,hne,rfl⟩
    have h := DiscAddress.separation hne
    rw [hd,ha,← two_mul] at h
    rw [← dist_eq_norm]
    exact h
  · rintro _ ⟨d,hd,_,rfl⟩ _ ⟨e,he,_,rfl⟩ hne
    have h := DiscAddress.separation (show d ≠ e from fun h => hne (by rw [h]))
    rw [hd,he,← two_mul] at h
    rw [dist_sub_right]
    exact h

def missedByMiddle (z : Site) : Prop :=
  ∀ d : DiscAddress A, d.size = C.r → C.r < dist (grid z.1 z.2) d.position

theorem true_miss (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (a : Label A) (ha : (address a).size = C.r)
    (hu : 0.36 < dist (address a).position (centre (anchor a))) :
    ∃ z : Site, missedByMiddle C z ∧
      dist (grid z.1 z.2) (address a).position ^ 2 < 2*C.r^2 := by
  obtain ⟨z,hz,hz',hmiss⟩ := unrounded_miss hr C.hs' hr' hu (ownerVectors C a ha)
  refine ⟨z,?_,by rwa [dist_eq_norm]⟩
  intro d he
  by_cases hpos : d = address a
  · rwa [hpos,dist_eq_norm]
  · have h' := hmiss (d.position-(address a).position) ⟨_,he,hpos,rfl⟩
    rwa [dist_sub_right,dist_comm] at h'

theorem miss_exists (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (a : Label A) (ha : (address a).size = C.r)
    (hu : 0.36 < dist (address a).position (centre (anchor a))) :
    ∃ z : Site, (A.siteOwner z).size ≠ C.r ∧
      dist (grid z.1 z.2) (address a).position ^ 2 < 2*C.r^2 := by
  obtain ⟨z,hz,hd⟩ := true_miss C hr hr' a ha hu
  refine ⟨z,fun he => ?_,hd⟩
  have h := A.siteOwner_covers z
  rw [he] at h
  exact (hz _ he).not_ge h

def token (a : Label A) : Site :=
  if h : ∃ z : Site, missedByMiddle C z ∧
      dist (grid z.1 z.2) (address a).position ^ 2 < 2*C.r^2 then h.choose else 0

def recipients (p : Finset (Label A)) (a : Label A) : Finset Site :=
  if a ∈ rounded p then tSites a \ ((rounded p).biUnion gSites ∪ p.biUnion coveredSites)
  else {token C a}

def weight (p : Finset (Label A)) (a : Label A) := if a ∈ rounded p then 1 else (9:ℕ)

variable {C} {p : Finset (Label A)}

theorem union_payment (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r) :
    2*(p.biUnion coveredSites).card ≤ 60*p.card +
      ∑ a ∈ p, weight p a * (recipients C p a).card := by
  have h := local_union_payment coveredSites gSites tSites (filter_subset _ _)
    (touched_grant hr' hp) (grant_hits hr hp) (round_payment hr hp)
    (fun a ha => unround_general hr hr' hp a ha _ (Finset.Subset.refl _))
  have he : (∑ a ∈ p, weight p a * (recipients C p a).card) =
      9*(p \ rounded p).card +
      ∑ i ∈ rounded p, (tSites i \ ((rounded p).biUnion gSites ∪ p.biUnion coveredSites)).card := by
    have hsub : rounded p ⊆ p := filter_subset _ _
    nth_rw 1 [← show (p \ rounded p) ∪ rounded p = p from sdiff_union_of_subset hsub]
    rw [sum_union sdiff_disjoint]
    have h1 : ∑ a ∈ p \ rounded p, weight p a * (recipients C p a).card =
        9*(p \ rounded p).card := by
      rw [← mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro a ha
      simp [weight,recipients,(mem_sdiff.mp ha).2]
    rw [h1]
    apply congrArg
    apply sum_congr rfl
    intro a ha
    simp [weight,recipients,ha]
  rw [he]
  change 2*(p.biUnion coveredSites).card ≤ 60*p.card + 9*(p \ rounded p).card +
    ∑ i ∈ rounded p, (tSites i \ ((rounded p).biUnion gSites ∪ p.biUnion coveredSites)).card at h
  omega

theorem assigned_subset (p : Finset (Label A)) :
    p.biUnion asg ⊆ p.biUnion coveredSites := by
  intro z hz
  obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨a,ha,asg_subset a hz⟩

theorem assigned_le (p : Finset (Label A)) :
    ∑ a ∈ p, (asg a).card ≤ (p.biUnion coveredSites).card := by
  have h : (p : Set (Label A)).PairwiseDisjoint asg :=
    fun i _ j _ hne => asg_disjoint i j hne
  rw [← card_biUnion h]
  exact card_le_card (assigned_subset p)

theorem payment (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r) :
    2*(∑ a ∈ p, (asg a).card) ≤ 60*p.card +
      ∑ a ∈ p, weight p a * (recipients C p a).card := by
  exact (Nat.mul_le_mul_left 2 (assigned_le p)).trans (union_payment hr hr' hp)

theorem union_receiver (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r)
    {a : Label A} (ha : a ∈ p) {z : Site} (hz : z ∈ recipients C p a) :
    z ∉ p.biUnion coveredSites ∧ dist (grid z.1 z.2) (address a).position^2 < 2*C.r^2 := by
  unfold recipients at hz
  split at hz
  · rename_i h
    obtain ⟨ht,hx⟩ := mem_sdiff.mp hz
    exact ⟨fun he => hx (mem_union_right _ he),
      shell_travel hr (mem_filter.mp h).2 ((translated_mem _ _ _).mp ht)⟩
  · rename_i h
    have hu : 0.36 < dist (address a).position (centre (anchor a)) :=
      lt_of_not_ge (fun he => h (mem_filter.mpr ⟨ha,he⟩))
    have h1 := true_miss C hr hr' a (hp a ha) hu
    rw [mem_singleton] at hz
    subst z
    rw [token,dite_eq_left h1]
    refine ⟨?_,h1.choose_spec.2⟩
    intro he
    obtain ⟨b,hb,hz⟩ := mem_biUnion.mp he
    have h := mem_discSiteFinset.mp hz
    rw [hp b hb] at h
    exact (h1.choose_spec.1 _ (hp b hb)).not_ge h

theorem receiver (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r)
    {a : Label A} (ha : a ∈ p) {z : Site} (hz : z ∈ recipients C p a) :
    z ∉ p.biUnion asg ∧ dist (grid z.1 z.2) (address a).position^2 < 2*C.r^2 := by
  have h := union_receiver hr hr' hp ha hz
  exact ⟨fun hh => h.1 (assigned_subset p hh), h.2⟩


def credit (C : Classes A) (p : Finset (Label A)) (z : Site) : ℕ :=
  ∑ a ∈ hits p (recipients C p) z, weight p a

theorem credit_bound (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r) (z : Site) :
    credit C p z ≤ 27 := by
  let s := hits p (recipients C p) z
  let f := fun a : Label A => (address a).position-grid z.1 z.2
  have hi : Set.InjOn f s := by
    intro a ha b hb he
    by_contra hn
    have h := mid_sep hp (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
    have he' := sub_left_inj.mp he
    rw [he',dist_self] at h
    linarith [C.hs']
  have h1 : (s.image f).card ≤ 3 := by
    apply four_impossible C.hs'
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hz⟩ := mem_filter.mp ha
      unfold f
      rw [← dist_eq_norm,dist_comm]
      exact (receiver hr hr' hp ha hz).2
    · intro x hx y hy hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [dist_sub_right]
      exact mid_sep hp (mem_filter.mp ha).1 (mem_filter.mp hb).1 (ne_of_apply_ne f hn)
  rw [card_image_iff.mpr hi] at h1
  apply le_trans (b := ∑ _ ∈ s, 9)
  · apply sum_le_sum
    intro a _
    unfold weight
    split <;> decide
  · rw [sum_const,smul_eq_mul]
    omega

theorem near_sender {a : Label A} (_ha : a ∈ p) (hsize : (address a).size = C.r)
    {d : DiscAddress A} (hd : d.size = C.R) (hr : 17/2 ≤ C.r^2) :
    weight p a * ((recipients C p a).filter fun z =>
      dist (grid z.1 z.2) d.position ≤ C.R+0.97).card ≤ 9 := by
  by_cases h : a ∈ rounded p
  · rw [weight,recipients,ite_eq_left h,ite_eq_left h,one_mul]
    let S := (tSites a \ ((rounded p).biUnion gSites ∪ p.biUnion coveredSites)).filter fun z =>
      dist (grid z.1 z.2) d.position ≤ C.R+0.97
    let f := fun z : Site => z-anchor a
    have h1 : C.R+0.97 < dist (centre (anchor a)) d.position := by
      have he : address a ≠ d := by
        intro he
        rw [he,hd] at hsize
        exact C.hrR.ne hsize.symm
      have hsep := DiscAddress.separation he
      rw [hsize,hd] at hsep
      have h' := dist_triangle (address a).position (centre (anchor a)) d.position
      have h0 := (mem_filter.mp h).2
      nlinarith [C.hs']
    have hc : (S.image f).card ≤ 6 := by
      apply shell_near_cap C.hR.le h1
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      have ht := (mem_sdiff.mp hy).1
      rw [tSites,translated_mem] at ht
      have he : anchor a + f y = y := by unfold f; abel
      rw [he]
      exact ⟨ht,hy'⟩
    rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at hc
    exact hc.trans (by decide)
  · rw [weight,recipients,ite_eq_right h,ite_eq_right h]
    have h' := card_filter_le ({token C a} : Finset Site)
      (fun z => dist (grid z.1 z.2) d.position ≤ C.R+0.97)
    rw [card_singleton] at h'
    omega

theorem credit_total (C : Classes A) (p : Finset (Label A)) (s : Finset Site)
    (hs : ∀ a ∈ p, recipients C p a ⊆ s) :
    ∑ z ∈ s, credit C p z = ∑ a ∈ p, weight p a * (recipients C p a).card := by
  unfold credit hits
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter,sum_const,smul_eq_mul, mul_comm]
  have h : s.filter (fun z => z ∈ recipients C p a) = recipients C p a := by
    ext z
    exact ⟨fun hz => (mem_filter.mp hz).2, fun hz => mem_filter.mpr ⟨hs a ha hz,hz⟩⟩
  rw [h]

theorem near_cost (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r) (d : DiscAddress A) (hd : d.size = C.R)
    (s : Finset Site) :
    ∑ z ∈ s.filter (fun z => dist (grid z.1 z.2) d.position ≤ C.R+0.97),
      credit C p z ≤ 9*(C.collarMiddle d).card := by
  let u := fun z : Site => dist (grid z.1 z.2) d.position ≤ C.R+0.97
  let f := fun a => (recipients C p a).filter u
  let q := p.filter fun a => (f a).Nonempty
  have hsub : q.image address ⊆ C.collarMiddle d := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨hj,⟨z,hz⟩⟩ := mem_filter.mp hj
    obtain ⟨ht,hnear⟩ := mem_filter.mp hz
    have h1 := (receiver hr hr' hp hj ht).2
    have h2 : dist (grid z.1 z.2) (address j).position ≤ Real.sqrt 2*C.r := by
      rw [← sq_le_sq₀ dist_nonneg (by have := C.hs'; positivity),mul_pow,Real.sq_sqrt (by norm_num)]
      exact h1.le
    apply (C.collar_middle_mem _ _).mpr
    refine ⟨?_,hp _ hj⟩
    exact (dist_triangle _ (grid z.1 z.2) _).trans (by rw [dist_comm _ (grid z.1 z.2)]; unfold u at hnear; linarith)
  have hq : q.card ≤ (C.collarMiddle d).card := by
    rw [← card_image_of_injective _ address_inj]
    exact card_le_card hsub
  have he (z : Site) : credit C p z = ∑ a ∈ p, if z ∈ recipients C p a then weight p a else 0 :=
    sum_filter _ _
  simp only [he]
  rw [sum_comm]
  have hh : (∑ a ∈ p, ∑ z ∈ s.filter u, if z ∈ recipients C p a then weight p a else 0) =
      ∑ a ∈ q, ∑ z ∈ s.filter u, if z ∈ recipients C p a then weight p a else 0 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro a ha hn
    apply sum_eq_zero
    intro z hz
    exact ite_eq_right fun he => hn (mem_filter.mpr ⟨ha, ⟨z, mem_filter.mpr ⟨he,(mem_filter.mp hz).2⟩⟩⟩)
  rw [hh]
  apply le_trans (b := ∑ _ ∈ q, 9)
  · apply sum_le_sum
    intro a ha
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    apply le_trans _ (near_sender (mem_filter.mp ha).1 (hp a (mem_filter.mp ha).1) hd hr)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨he,(mem_filter.mp hz).2⟩
  · rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ hq

end
end GlobalOptimality.Critical
