import GlobalOptimality.CriticalPayments

/-! # Splitting the recipients of middle-disc charges -/

namespace GlobalOptimality.Critical
open Finset FinalDensity
open scoped Classical
noncomputable section

variable {A : Arrangement} {C : Classes A}

def far (C : Classes A) (q : Finset (Label A)) (z : Site) : Prop :=
  ∀ d ∈ q, C.R+0.97 < dist (grid z.1 z.2) (address d).position

/-- The critical estimate for a union of middle discs, including all
sites on their circumferences irrespective of ownership. -/
theorem union_transport {p q : Finset (Label A)} (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r)
    (hq : ∀ d ∈ q, (address d).size = C.R) :
    2*(p.biUnion coveredSites).card ≤
      60*p.card + 27*((p.biUnion (recipients C p)).filter (far C q)).card +
      9*(∑ d ∈ q, (C.collarMiddle (address d)).card) := by
  let T := p.biUnion (recipients C p)
  let G := T.filter (far C q)
  let u := fun (d : Label A) (z : Site) =>
    dist (grid z.1 z.2) (address d).position ≤ C.R+0.97
  have h1 : ∑ z ∈ T, credit C p z ≤ (∑ z ∈ G, credit C p z) +
      ∑ d ∈ q, ∑ z ∈ T.filter (u d), credit C p z := by
    unfold G
    simp only [sum_filter]
    rw [sum_comm (s := q),← sum_add_distrib]
    apply sum_le_sum
    intro z _
    split
    · omega
    · rename_i he
      unfold far at he
      push Not at he
      obtain ⟨d,hd,he⟩ := he
      have h₁ := single_le_sum
        (f := fun d => if u d z then credit C p z else 0) (fun _ _ => Nat.zero_le _) hd
      rw [ite_eq_left (show u d z from he)] at h₁
      exact h₁.trans (by omega)
  have h2 : ∑ z ∈ G, credit C p z ≤ 27*G.card := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => credit_bound hr hr' hp _
  have h3 : ∑ d ∈ q, ∑ z ∈ T.filter (u d), credit C p z ≤
        9*(∑ d ∈ q, (C.collarMiddle (address d)).card) := by
    rw [mul_sum]
    exact sum_le_sum fun d hd => near_cost hr hr' hp _ (hq d hd) T
  have h4 := union_payment hr hr' hp
  rw [← credit_total C p T (fun a ha z hz => mem_biUnion.mpr ⟨a,ha,hz⟩)] at h4
  change _ ≤ 60*p.card + 27*G.card + _
  omega

theorem transport {p q : Finset (Label A)} (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hp : ∀ a ∈ p, (address a).size = C.r)
    (hq : ∀ d ∈ q, (address d).size = C.R) :
    2*(∑ a ∈ p, (asg a).card) ≤
      60*p.card + 27*((p.biUnion (recipients C p)).filter (far C q)).card +
      9*(∑ d ∈ q, (C.collarMiddle (address d)).card) := by
  exact (Nat.mul_le_mul_left 2 (assigned_le p)).trans (union_transport hr hr' hp hq)

/-- Far recipients have a covering address in a fixed enlargement
of the source window. If the assigned middle owner was outside the
source window, this site is charged to the boundary. -/
theorem far_bound {p q p' q' v : Finset (Label A)}
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hs : C.s < 1/Real.sqrt 2)
    (hp : ∀ a ∈ p, (address a).size = C.r)
    (hp' : ∀ a ∈ p', (address a).size = C.r)
    (hq : ∀ a ∈ q, (address a).size = C.R)
    (hv : ∀ a ∈ v, (address a).size = C.s)
    (hq' : q' ⊆ q)
    (hsize : ∀ a ∈ p ∪ q', ∀ b : Label A,
      dist (address a).position (address b).position ≤ 2*C.R+10 →
      ((address b).size = C.s → b ∈ v) ∧
      ((address b).size = C.r → b ∈ p') ∧
      ((address b).size = C.R → b ∈ q)) :
    ((p.biUnion (recipients C p)).filter (far C q)).card +
       ∑ d ∈ q', (C.nearMisses.sites d).card ≤
      2*v.card + 32*(p' \ p).card := by
  let F := (p.biUnion (recipients C p)).filter (far C q)
  let N := q'.biUnion C.nearMisses.sites
  have hN : N.card = ∑ d ∈ q', (C.nearMisses.sites d).card :=
    card_biUnion fun d hd e he hne =>
      C.nearMisses.disjoint d e (mem_filter.mpr ⟨mem_univ _,hq d (hq' hd)⟩)
        (mem_filter.mpr ⟨mem_univ _,hq e (hq' he)⟩) hne
  have hdis : Disjoint F N := by
    rw [disjoint_left]
    intro z hf hn
    obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hn
    have h := (mem_filter.mp hf).2 d (hq' hd)
    have he := C.nearMisses.near _ (mem_filter.mpr ⟨mem_univ _,hq d (hq' hd)⟩) z hz
    rw [A.orbitPosition_address] at he
    exact h.not_ge he
  have hsub : F ∪ N ⊆ (v.biUnion asg) ∪ ((p' \ p).biUnion asg) := by
    intro z hz
    let d := A.siteOwner z
    let b := d.key
    have hb : address b = d := key_address _
    have hd : z ∈ asg b := (asg_mem _ _).mpr hb.symm
    have hcover := A.siteOwner_covers z
    change dist (grid z.1 z.2) d.position ≤ d.size at hcover
    have hsize' : d.size ≤ C.R := by
      rcases C.all d.index with he|he|he
      · exact he.trans_le (C.hsr.trans C.hrR).le
      · exact he.trans_le C.hrR.le
      · exact he.le
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨hz,hfar⟩ := mem_filter.mp hz
      obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
      obtain ⟨hmiss,hdist⟩ := receiver hr hr' hp ha hz
      have h1 : dist (grid z.1 z.2) (address a).position ≤ 5 := by nlinarith
      have h2 : dist (address a).position (address b).position ≤ 2*C.R+10 := by
        rw [hb]
        linarith [dist_triangle (address a).position (grid z.1 z.2) d.position,
          dist_comm (address a).position (grid z.1 z.2), C.hR]
      obtain ⟨hsv,hmv,hqv⟩ := hsize a (mem_union_left _ ha) b h2
      rcases C.all d.index with he|he|he
      · exact mem_union_left _ (mem_biUnion.mpr ⟨b,hsv (hb ▸ he),hd⟩)
      · have hn : b ∉ p := fun he => hmiss (mem_biUnion.mpr ⟨b,he,hd⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hmv (hb ▸ he),hn⟩,hd⟩)
      · have ht := hfar b (hqv (hb ▸ he))
        rw [hb] at ht
        change d.size = C.R at he
        linarith
    · obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
      have hsmall := C.nearMisses.small _ (mem_filter.mpr ⟨mem_univ _,hq a (hq' ha)⟩) z hz
      have hnear := C.nearMisses.near _ (mem_filter.mpr ⟨mem_univ _,hq a (hq' ha)⟩) z hz
      rw [A.orbitPosition_address] at hnear
      change dist (grid z.1 z.2) (address a).position ≤ C.R+0.97 at hnear
      have h2 : dist (address a).position (address b).position ≤ 2*C.R+10 := by
        rw [hb]
        linarith [dist_triangle (address a).position (grid z.1 z.2) d.position,
          dist_comm (address a).position (grid z.1 z.2), C.hR]
      exact mem_union_left _ (mem_biUnion.mpr ⟨b,(hsize a (mem_union_right _ ha) b h2).1 (hb ▸ hsmall),hd⟩)
  have hcap {a : Label A} : asg a ⊆ discSiteFinset (address a).position (address a).size := by
    intro z hz
    have h := A.siteOwner_covers z
    rw [(asg_mem _ _).mp hz] at h
    exact mem_discSiteFinset.mpr h
  have h1 : (v.biUnion asg).card ≤ 2*v.card := by
    apply card_biUnion_le.trans
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a ha
    apply (card_le_card hcap).trans
    rw [hv a ha]
    exact_mod_cast SiteCap.two hs _
  have h2 : ((p' \ p).biUnion asg).card ≤ 32*(p' \ p).card := by
    apply card_biUnion_le.trans
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a ha
    apply (card_le_card hcap).trans
    rw [hp' a (mem_sdiff.mp ha).1]
    exact MeshCount.card_le_32_critical hr'
  rw [← hN,← card_union_of_disjoint hdis]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))

end
end GlobalOptimality.Critical
