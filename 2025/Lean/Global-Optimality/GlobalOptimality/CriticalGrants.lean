import GlobalOptimality.ClassCounts

/-! # The rounded grants and their shells

The reference centre is (1/2,1/2). All the finite sets below are in
coordinates relative to this reference. The exact overlap count is
invariant under interchanging axes or reflecting either coordinate.
-/

namespace GlobalOptimality.Critical

open Finset
abbrev Site := ℤ × ℤ

def sq (p : Site) : ℤ := p.1^2 + p.2^2
def halfSq (p : Site) : ℤ := (2*p.1-1)^2+(2*p.2-1)^2

def grant : Finset Site := (Icc (-2:ℤ) 3 ×ˢ Icc (-2:ℤ) 3).filter fun p => halfSq p ≤ 34
def shell : Finset Site := (Icc (-3:ℤ) 4 ×ˢ Icc (-3:ℤ) 4).filter fun p => halfSq p = 50

theorem grant_card : grant.card = 32 := by decide +kernel
theorem shell_card : shell.card = 12 := by decide +kernel

theorem grant_mem (p : Site) : p ∈ grant ↔ halfSq p ≤ 34 := by
  rw [grant, mem_filter, mem_product, mem_Icc, mem_Icc]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  unfold halfSq at h
  constructor <;> constructor <;> nlinarith [sq_nonneg (2*p.1-1),sq_nonneg (2*p.2-1)]

theorem shell_mem (p : Site) : p ∈ shell ↔ halfSq p = 50 := by
  rw [shell, mem_filter, mem_product, mem_Icc, mem_Icc]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  unfold halfSq at h
  constructor <;> constructor <;> nlinarith [sq_nonneg (2*p.1-1),sq_nonneg (2*p.2-1)]

def overlap (T : Finset Site) (d : Site) : ℕ :=
  (T.filter fun p => p-d ∈ grant).card

def gain (d : Site) : ℤ := overlap shell d - (overlap grant d:ℤ)

theorem overlap_zero {d : Site} (h : 42 ≤ sq d) :
    overlap shell d = 0 ∧ overlap grant d = 0 := by
  have hsep : ∀ p : Site, halfSq p ≤ 50 → p-d ∉ grant := by
    intro p hp h'
    have hb := (grant_mem _).mp h'
    unfold halfSq at hp hb
    unfold sq at h
    simp only [Prod.fst_sub, Prod.snd_sub] at hb
    nlinarith [sq_nonneg (5*(2*p.1-1)+6*(2*(p.1-d.1)-1)),
      sq_nonneg (5*(2*p.2-1)+6*(2*(p.2-d.2)-1))]
  constructor <;> apply card_eq_zero.mpr <;> apply eq_empty_iff_forall_notMem.mpr
  · exact fun p hp => hsep p ((shell_mem _).mp (mem_filter.mp hp).1).le (mem_filter.mp hp).2
  · exact fun p hp => hsep p (((grant_mem _).mp (mem_filter.mp hp).1).trans (by decide))
      (mem_filter.mp hp).2

def east (d : Site) : Prop := (d.1 = 5 ∨ d.1 = 6) ∧ -4 ≤ d.2 ∧ d.2 ≤ 4
def west (d : Site) : Prop := east (-d)
def north (d : Site) : Prop := east (d.2,d.1)
def south (d : Site) : Prop := east (-d.2,-d.1)

def simple (d : Site) : Prop := d.1 = 6 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1

instance (d : Site) : Decidable (east d) := by unfold east; infer_instance
instance (d : Site) : Decidable (west d) := by unfold west; infer_instance
instance (d : Site) : Decidable (north d) := by unfold north; infer_instance
instance (d : Site) : Decidable (south d) := by unfold south; infer_instance
instance (d : Site) : Decidable (simple d) := by unfold simple; infer_instance

def score (d : Site) := if simple d then (2:ℤ) else if east d then 1 else 0

def localCheck : Bool :=
  decide (∀ d ∈ Icc (-6:ℤ) 6 ×ˢ Icc (-6:ℤ) 6, 29 ≤ sq d → sq d < 42 →
      gain d ≤ score d + score (-d) + score (d.2,d.1) + score (-d.2,-d.1))

theorem localCheck_true : localCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem gain_le (d : Site) (h : 29 ≤ sq d) :
    gain d ≤ score d + score (-d) + score (d.2,d.1) + score (-d.2,-d.1) := by
  by_cases h₁ : 42 ≤ sq d
  · obtain ⟨ha,hb⟩ := overlap_zero h₁
    rw [gain, ha, hb]
    unfold score
    split_ifs <;> norm_num
  have hc : ∀ d ∈ Icc (-6:ℤ) 6 ×ˢ Icc (-6:ℤ) 6, 29 ≤ sq d → sq d < 42 →
      gain d ≤ score d + score (-d) + score (d.2,d.1) + score (-d.2,-d.1) :=
    of_decide_eq_true localCheck_true
  have hmem : d ∈ Icc (-6:ℤ) 6 ×ˢ Icc (-6:ℤ) 6 := by
    rw [mem_product, mem_Icc, mem_Icc]
    unfold sq at h₁
    constructor <;> constructor <;> nlinarith [sq_nonneg d.1,sq_nonneg d.2]
  exact hc d hmem h (lt_of_not_ge h₁)

theorem east_separation {p q : Site} (hp : east p) (hq : east q)
    (h : 29 ≤ sq (p-q)) : 6 ≤ |p.2-q.2| := by
  unfold sq at h
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  have h₁ : (p.1-q.1)^2 ≤ 1 := by
    rcases hp.1 with e | e <;> rcases hq.1 with f | f <;> norm_num [e,f]
  by_contra! hn
  have h₂ : (p.2-q.2)^2 ≤ 25 := by
    have h₃ : |p.2-q.2| ≤ 5 := by omega
    rw [← sq_abs]
    nlinarith [abs_nonneg (p.2-q.2)]
  linarith

theorem east_count (s : Finset Site) (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 29 ≤ sq (p-q)) :
    ∑ p ∈ s, score p ≤ 2 := by
  let t := s.filter east
  have ht (p : Site) (hp : p ∈ t) : east p := (mem_filter.mp hp).2
  have hgap (p : Site) (hp : p ∈ t) (q : Site) (hq : q ∈ t) (hne : p ≠ q) :
      6 ≤ |p.2-q.2| := east_separation (ht _ hp) (ht _ hq)
    (h _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1 hne)
  have hcard : t.card ≤ 2 := by
    by_contra! hb
    obtain ⟨a,ha,b,hb',c,hc,hab,hac,hbc⟩ := two_lt_card.mp hb
    have h₁ := hgap a ha b hb' hab
    have h₂ := hgap a ha c hc hac
    have h₃ := hgap b hb' c hc hbc
    have hx := (ht a ha).2
    have hy := (ht b hb').2
    have hz := (ht c hc).2
    simp only [abs_eq_max_neg, le_max_iff] at h₁ h₂ h₃
    omega
  have hsum : (∑ p ∈ s, score p) = ∑ p ∈ t, score p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hnot
    have hne : ¬ east p := fun he => hnot (mem_filter.mpr ⟨hp,he⟩)
    have hs : ¬ simple p := by
      intro he
      unfold simple at he
      exact hne ⟨Or.inr he.1,by omega,by omega⟩
    simp [score, hs, hne]
  rw [hsum]
  by_cases hbig : ∃ p ∈ t, simple p
  · obtain ⟨p,hp,hp'⟩ := hbig
    have he : t = {p} := by
      ext q
      rw [mem_singleton]
      refine ⟨fun hq => ?_,fun e => e.symm ▸ hp⟩
      by_contra hne
      have h₁ := hgap q hq p hp hne
      have h₂ := (ht q hq).2
      unfold simple at hp'
      rw [abs_eq_max_neg, le_max_iff] at h₁
      omega
    rw [he, sum_singleton]
    simp [score,hp']
  · calc
      _ ≤ ∑ _p ∈ t, (1:ℤ) := by
        apply sum_le_sum
        intro p hp
        have h₁ : ¬ simple p := fun hs => hbig ⟨p,hp,hs⟩
        simp [score,h₁,ht p hp]
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hcard

theorem direction_count (s : Finset Site) (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 29 ≤ sq (p-q))
    (f : Site → Site) (hf : Function.Injective f) (hs : ∀ p q, sq (f p-f q) = sq (p-q)) :
    ∑ p ∈ s, score (f p) ≤ 2 := by
  rw [← sum_image hf.injOn]
  apply east_count
  intro a ha b hb hne
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  rw [hs]
  exact h p hp q hq (ne_of_apply_ne f hne)

theorem gain_sum (s : Finset Site)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 29 ≤ sq (p-q))
    (h₀ : ∀ p ∈ s, 29 ≤ sq p) : ∑ p ∈ s, gain p ≤ 8 := by
  have h₁ := direction_count s h (fun p => -p) (fun _ _ h => neg_injective h)
    (by intro p q; simp [sq]; ring)
  have h₂ := direction_count s h (fun p => (p.2,p.1))
    (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (by intro p q; simp [sq]; ring)
  have h₃ := direction_count s h (fun p => (-p.2,-p.1))
    (fun _ _ h => Prod.ext (neg_injective (congrArg Prod.snd h)) (neg_injective (congrArg Prod.fst h)))
    (by intro p q; simp [sq]; ring)
  have h₄ := sum_le_sum (s := s) fun p hp => gain_le p (h₀ p hp)
  simp only [sum_add_distrib] at h₄
  linarith [east_count s h]

/-- The uncovered part of the twelve-site shell and the shared part of
the grant pay for at least four sites together. -/
theorem rounded_charge (s : Finset Site)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 29 ≤ sq (p-q))
    (h₀ : ∀ p ∈ s, 29 ≤ sq p)
    (W t : ℕ) (hw : 12 ≤ W + ∑ p ∈ s, overlap shell p)
    (ht : ∑ p ∈ s, overlap grant p ≤ t) : 4 ≤ t+W := by
  have h₁ := gain_sum s h h₀
  unfold gain at h₁
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at h₁
  omega

/-- No site has half-integer squared distance strictly between
17/2 and 25/2 from a half-integer centre. -/
theorem half_gap (p : Site) (h : halfSq p < 50) : halfSq p ≤ 34 := by
  have hx : -3 ≤ p.1 ∧ p.1 ≤ 4 := by
    unfold halfSq at h
    constructor <;> nlinarith [sq_nonneg (2*p.2-1)]
  have hy : -3 ≤ p.2 ∧ p.2 ≤ 4 := by
    unfold halfSq at h
    constructor <;> nlinarith [sq_nonneg (2*p.1-1)]
  have hc : ∀ q ∈ Icc (-3:ℤ) 4 ×ˢ Icc (-3:ℤ) 4,
      halfSq q < 50 → halfSq q ≤ 34 := by decide +kernel
  exact hc p (mem_product.mpr ⟨mem_Icc.mpr hx,mem_Icc.mpr hy⟩) h

theorem integer_gap (p : Site) (h : 26 < sq p) : 29 ≤ sq p := by
  by_contra! hn
  have hx : -5 ≤ p.1 ∧ p.1 ≤ 5 := by
    unfold sq at hn
    constructor <;> nlinarith [sq_nonneg p.2]
  have hy : -5 ≤ p.2 ∧ p.2 ≤ 5 := by
    unfold sq at hn
    constructor <;> nlinarith [sq_nonneg p.1]
  have hc : ∀ q ∈ Icc (-5:ℤ) 5 ×ˢ Icc (-5:ℤ) 5, 26 < sq q → 29 ≤ sq q :=
    by decide +kernel
  exact hn.not_ge (hc p (mem_product.mpr ⟨mem_Icc.mpr hx,mem_Icc.mpr hy⟩) h)

noncomputable def centre (a : Site) := point (a.1+1/2) (a.2+1/2)

theorem centre_sq (a b : Site) : dist (centre a) (centre b)^2 = (sq (a-b):ℝ) := by
  rw [centre, centre, dist_point_sq]
  simp [sq]

theorem site_sq (a z : Site) :
    4*dist (grid z.1 z.2) (centre a)^2 = (halfSq (z-a):ℝ) := by
  rw [centre, grid, dist_point_sq]
  simp [halfSq]
  ring

theorem grant_covers {r : ℝ} (hr : r^2 ≤ 581/64) {c : ℂ} {a z : Site}
    (hc : dist c (centre a) ≤ 0.36) (hz : dist (grid z.1 z.2) c ≤ r) :
    z-a ∈ grant := by
  rw [grant_mem]
  apply half_gap
  have h : r ≤ 3.015 := by nlinarith
  have hs : dist (grid z.1 z.2) (centre a) ≤ 3.375 :=
    (dist_triangle _ c _).trans (by linarith)
  have hsq : (halfSq (z-a):ℝ) < 50 := by
    rw [← site_sq a z]
    nlinarith [dist_nonneg (x := grid z.1 z.2) (y := centre a)]
  exact_mod_cast hsq

theorem rounded_separation {r : ℝ} (hr : 17/2 ≤ r^2) (hr' : 0 < r)
    {a b : Site} {c d : ℂ} (ha : dist c (centre a) ≤ 0.36)
    (hb : dist d (centre b) ≤ 0.36) (h : 2*r ≤ dist c d) :
    29 ≤ sq (a-b) := by
  apply integer_gap
  have h₁ : 5.83 ≤ 2*r := by nlinarith
  have h₂ : 5.11 ≤ dist (centre a) (centre b) := by
    linarith [dist_triangle c (centre a) d, dist_triangle (centre a) (centre b) d,
      dist_comm (centre b) d]
  have h₃ : (26:ℝ) < sq (a-b) := by rw [← centre_sq]; nlinarith
  exact_mod_cast h₃

end GlobalOptimality.Critical
