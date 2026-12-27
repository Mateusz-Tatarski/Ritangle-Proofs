import GlobalOptimality.CriticalDisplacements

/-! # Charging unrounded footprints -/

namespace GlobalOptimality.Critical

open Finset

theorem positive_box {A : Finset Site} (ha : A ∈ footprints) {d : Site}
    (h : positive A d ≠ 0) : d ∈ supportBox := by
  have h1 : shellHits A d ≠ 0 := by
    intro h'
    apply h
    unfold positive benefit
    rw [h']
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h1)
  obtain ⟨hpA,hpT⟩ := mem_filter.mp hp
  have hA : ∀ s ∈ footprints, ∀ p ∈ s,
      -2 ≤ p.1 ∧ p.1 ≤ 4 ∧ -2 ≤ p.2 ∧ p.2 ≤ 4 := by decide +kernel
  have hT : ∀ q ∈ shell, -3 ≤ q.1 ∧ q.1 ≤ 4 ∧ -3 ≤ q.2 ∧ q.2 ≤ 4 := by
    decide +kernel
  have h2 := hA A ha p hpA
  have h3 := hT (p-d) hpT
  simp only [supportBox,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub] at h3 ⊢
  omega

theorem table_upper {A : Finset Site} (ha : A ∈ footprints) {ds : List Site} {k : ℕ}
    (hc : tableChecked A ds k = true) (s : Finset Site) (hs : separated s) :
    ∑ d ∈ s, positive A d ≤ k := by
  simp only [tableChecked, Bool.and_eq_true, decide_eq_true_eq] at hc
  let t := s.filter fun d => positive A d ≠ 0
  have he : ∑ d ∈ s, positive A d = ∑ d ∈ t, positive A d := by
    symm
    exact sum_subset (filter_subset _ _) (fun d hd hn => by
      simp [t,hd] at hn
      exact hn)
  rw [he]
  apply (possible_upper _ _ _ t (fun d hd e he => hs d (mem_filter.mp hd).1 e (mem_filter.mp he).1)
    le_rfl ?_).trans hc.2
  intro d hd
  have hp := (mem_filter.mp hd).2
  exact (hc.1 d (positive_box ha hp)).resolve_left hp

theorem displacement_cap {A : Finset Site} (ha : A ∈ footprints)
    (s : Finset Site) (hs : separated s) :
    2*A.card + ∑ d ∈ s, positive A d ≤ 69 := by
  simp only [footprints,mem_insert,mem_singleton] at ha
  obtain ⟨h0,h1,h2,h3⟩ := footprint_card
  rcases ha with rfl|rfl|rfl|rfl
  · have h := table_upper (by simp [footprints]) table0 s hs
    omega
  · have h := table_upper (by simp [footprints]) table1 s hs
    omega
  · have h := table_upper (by simp [footprints]) table2 s hs
    omega
  · have h := table_upper (by simp [footprints]) table3 s hs
    omega

theorem overlap_sum (A s : Finset Site)
    (hdis : ∀ p ∈ A, ∀ d ∈ s, ∀ e ∈ s, p-d ∈ grant → p-e ∈ grant → d = e) :
    ∑ d ∈ s, overlap A d =
      (A.filter fun p => ∃ d ∈ s, p-d ∈ grant).card := by
  unfold overlap
  rw [← show (∑ p ∈ A, if ∃ d ∈ s, p-d ∈ grant then 1 else 0) =
      (A.filter fun p => ∃ d ∈ s, p-d ∈ grant).card by simp [sum_boole]]
  have h : ∀ d : Site, (A.filter fun p => p-d ∈ grant).card =
      ∑ p ∈ A, if p-d ∈ grant then 1 else 0 := by intro d; simp [sum_boole]
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  by_cases he : ∃ d ∈ s, p-d ∈ grant
  · obtain ⟨d,hd,h⟩ := he
    rw [sum_eq_single_of_mem d hd, ite_eq_left h, ite_eq_left ⟨d,hd,h⟩]
    intro e he hne
    exact ite_eq_right (fun h' => hne (hdis p hp e he d hd h' h))
  · rw [ite_eq_right he]
    exact sum_eq_zero fun d hd => ite_eq_right (fun h => he ⟨d,hd,h⟩)

/-- The charged sites are outside all rounded grants. The independent
displacement bound permits counting all shell intersections, even those
at sites that a grant has already removed. -/
theorem charge_cap {A F s : Finset Site} (ha : A ∈ footprints) (hs : separated s)
    (hsub : F ⊆ A) (hout : ∀ p ∈ F, ∀ d ∈ s, p-d ∉ grant)
    (hdis : ∀ p ∈ A, ∀ d ∈ s, ∀ e ∈ s, p-d ∈ grant → p-e ∈ grant → d = e) :
    2*F.card + ∑ d ∈ s, shellHits F d ≤ 69 := by
  have h1 : F.card + ∑ d ∈ s, overlap A d ≤ A.card := by
    rw [overlap_sum A s hdis]
    let G := A.filter fun p => ∃ d ∈ s, p-d ∈ grant
    have hG : F ⊆ A \ G := by
      intro p hp
      exact mem_sdiff.mpr ⟨hsub hp, fun he => by
        obtain ⟨d,hd,h⟩ := (mem_filter.mp he).2
        exact hout p hp d hd h⟩
    have hcard := card_le_card hG
    rw [card_sdiff_of_subset (filter_subset _ _)] at hcard
    change F.card ≤ A.card - G.card at hcard
    have hG' : G.card ≤ A.card := card_le_card (filter_subset _ _)
    change F.card + G.card ≤ A.card
    omega
  have h2 : ∑ d ∈ s, shellHits F d ≤ ∑ d ∈ s, shellHits A d :=
    sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hsub)
  have h3 : ∑ d ∈ s, shellHits A d ≤
      (∑ d ∈ s, positive A d) + 2*(∑ d ∈ s, overlap A d) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d _
    unfold positive benefit
    omega
  have h4 := displacement_cap ha s hs
  omega


theorem no_three_near {p x y z : ℂ}
    (hx : dist p x ≤ 3.36) (hy : dist p y ≤ 3.36) (hz : dist p z ≤ 3.36)
    (hxy : 34 ≤ dist x y^2) (hyz : 34 ≤ dist y z^2) (hzx : 34 ≤ dist z x^2) : False := by
  have hx' := pow_le_pow_left₀ dist_nonneg hx 2
  have hy' := pow_le_pow_left₀ dist_nonneg hy 2
  have hz' := pow_le_pow_left₀ dist_nonneg hz 2
  rw [dist_sq_coordinates] at hx' hy' hz' hxy hyz hzx
  nlinarith [sq_nonneg (3*p.re-x.re-y.re-z.re), sq_nonneg (3*p.im-x.im-y.im-z.im)]

theorem grant_distance {p d : Site} {x : ℂ} (hx : dist x (centre d) ≤ 0.36)
    (h : p-d ∈ grant) : dist (grid p.1 p.2) x ≤ 3.36 := by
  have ht := (grant_mem _).mp h
  have hs : (halfSq (p-d):ℝ) ≤ 34 := by exact_mod_cast ht
  rw [← site_sq] at hs
  have hl : dist (grid p.1 p.2) (centre d) ≤ 3 := by nlinarith
  linarith [dist_triangle (grid p.1 p.2) (centre d) x,dist_comm x (centre d)]

/-- The unrounded site bound after choosing the local octant frame.
Each displacement in s represents a rounded centre in that frame. -/
theorem Folded.charge {u v r : ℝ} (h : Folded u v)
    (hr : 0 < r) (hr0 : 17/2 ≤ r^2) (hr1 : r^2 ≤ 581/64)
    (F s : Finset Site) (owner : Site → ℂ)
    (hF : ∀ p ∈ F, dist (grid p.1 p.2) (loc u v) ≤ r)
    (hout : ∀ p ∈ F, ∀ d ∈ s, p-d ∉ grant)
    (hround : ∀ d ∈ s, dist (owner d) (centre d) ≤ 0.36)
    (hsep : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → 2*r ≤ dist (owner d) (owner e))
    (hsep' : ∀ d ∈ s, 2*r ≤ dist (loc u v) (owner d)) :
    2*F.card + ∑ d ∈ s, shellHits F d ≤ 69 := by
  obtain ⟨A,hA,hsub,hbound⟩ := h.enlarge (F := F) (fun p hp => by
    rw [siteDist_eq]
    exact (pow_le_pow_left₀ dist_nonneg (hF p hp) 2).trans hr1)
  have hs : separated s := fun d hd e he hne =>
    rounded_separation hr0 hr (hround d hd) (hround e he) (hsep d hd e he hne)
  apply charge_cap hA hs hsub hout
  intro p hp d hd e he hpd hpe
  by_contra hne
  have hp0 := hbound p hp
  rw [siteDist_eq] at hp0
  have hd' : dist (grid p.1 p.2) (loc u v) ≤ 3.36 := by nlinarith
  apply no_three_near hd' (grant_distance (hround d hd) hpd)
    (grant_distance (hround e he) hpe)
  · nlinarith [hsep' _ hd]
  · nlinarith [hsep d hd e he hne]
  · rw [dist_comm]
    nlinarith [hsep' _ he]

end GlobalOptimality.Critical
