import GlobalOptimality.ColumnRuns

/-! # Boundary contributions to the small-disc density -/

namespace GlobalOptimality.Columns
open Real Finset
open scoped Classical
noncomputable section
variable {A : Arrangement} (C : Classes A)

private theorem density (oct : Bool) {B c p : ℝ} (hc : 0 < c)
    (hD : C.R+C.s+1 ≤ 1.154*C.R)
    (hp : 2*c*p ≤ ((dirs oct).card:ℝ)*B)
    (h : ∀ (d : DiscAddress A), d.size = C.R → ∀ v, B ≤ c*((sm C d oct v).card:ℝ)) :
    p*C.K ≤ C.S := by
  have hm (d : DiscAddress A) (hd : d.size = C.R) : 2*p ≤ (smallSet C d).card := by
    have h₁ := sum_le_sum (s := dirs oct) (fun v _ => h d hd v)
    rw [sum_const,nsmul_eq_mul,← mul_sum] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (part_sum oct (offset d) (smallSet C d)) hc.le
    unfold sm at h₁
    apply le_of_mul_le_mul_left _ hc
    linarith only [h₁,h₂,hp]
  linarith only [C.owner_density hD hm]

/-- An interval with a change in the direction of propagation has at
most one middle owner. All remaining columns have small owners. -/
theorem directed (hc : Clear C) (hr : C.R ≤ 75)
    {L a b lo t hi : ℝ} {c m : ℕ} (hL : 49 ≤ L) (hR : L ≤ C.R)
    (ha : a ≤ C.r) (hb : b ≤ C.s) (T : Across L a b lo t) (T' : Across L b a t hi)
    (hm : Margins C.R C.s lo hi true) (hl : 0 ≤ lo)
    (h₀ : 0 < c) (h₁ : LengthCap C.s c) (h₂ : LengthCap C.r m)
    (hD : C.R+C.s+1 ≤ 1.154*C.R)
    {p : ℝ} (hp : c*p ≤ 4*((hi-lo)*C.R-1-m)) : p*C.K ≤ C.S := by
  apply density C true (B := (hi-lo)*C.R-1-m) (c := c) (by positivity) hD
    (by rw [card_dirs]; norm_num; linarith only [hp])
  intro d hd v
  obtain ⟨n,⟨S⟩⟩ := select C d hd hm (hL.trans hR) v
  have hw (i : ℕ) (h : i < n) (he : S.owner i ∉ sm C d true v) : (S.owner i).size = C.r :=
    (S.classes hd hc h).resolve_left (fun he' => he (S.sm_mem hm h he'))
  have hspan : ∀ i j, i < n → j < n → S.owner i ∉ sm C d true v →
      S.owner j ∉ sm C d true v → j < i+m := by
    intro i j hi₀ hj he he'
    by_cases h : i ≤ j
    · have h₃ := S.towards hd hr hc hL hR ha hb T T' hl hm.2.2.1 h hj
        (hw i hi₀ he) (hw j hj he')
      exact S.span_of hd hi₀ hj h₃ (by rw [hw _ hi₀ he]; exact h₂)
    omega
  have hh : (n:ℝ) ≤ c*((sm C d true v).card:ℝ)+m := by
    exact_mod_cast unique_count n m c S.owner _ (S.small_span hd h₁ true) hspan
  linarith only [S.width,hh]

/-- When propagation is possible both ways, every column is small. -/
theorem complete (hc : Clear C) (hr : C.R ≤ 75)
    {L a b q : ℝ} {c m : ℕ} (hL : 49 ≤ L) (hR : L ≤ C.R)
    (ha : a ≤ C.r) (hb : b ≤ C.s) (T : Across L a b 0 0.68) (T' : Across L b a 0 0.68)
    (hm : Margins C.R C.s (-q) q false) (hn : (m:ℝ) < 2*q*C.R-1)
    (h₀ : 0 < c) (h₁ : LengthCap C.s c) (h₂ : LengthCap C.r m)
    (hD : C.R+C.s+1 ≤ 1.154*C.R)
    {p : ℝ} (hp : c*p ≤ 2*(2*q*C.R-1)) : p*C.K ≤ C.S := by
  apply density C false (B := 2*q*C.R-1) (c := c) (by positivity) hD
    (by rw [card_dirs]; norm_num; linarith only [hp])
  intro d hd v
  obtain ⟨n,⟨S⟩⟩ := select C d hd hm (hL.trans hR) v
  have hm' : m < n := by exact_mod_cast (show (m:ℝ) < n by linarith only [hn,S.width])
  have hsmall (i : ℕ) (h : i < n) : S.owner i ∈ sm C d false v := by
    apply S.sm_mem hm h
    exact S.all_small hd hr hc hL hR ha hb T T' (by linarith [hm.2.2.1]) hm.2.2.1 h₂ hm' h
  have hh : (n:ℝ) ≤ c*((sm C d false v).card:ℝ)+0 := by
    exact_mod_cast unique_count n 0 c S.owner _ (S.small_span hd h₁ false)
      (fun i _ hi _ he _ => (he (hsmall i hi)).elim)
  linarith only [S.width,hh]

/-- The general run count when another large disc cannot meet the row. -/
theorem plain (hc : Clear C) (hR : 49 ≤ C.R) (hr : C.R ≤ 75) (ha : 2.915 ≤ C.r)
    {q : ℝ} {c m : ℕ} (hm : Margins C.R C.s (-q) q false)
    (h₀ : 0 < c) (h₁ : LengthCap C.s c) (h₂ : LengthCap C.r m)
    (hD : C.R+C.s+1 ≤ 1.154*C.R)
    {p : ℝ} (hp : (c+m:ℝ)*p ≤ 2*(2*q*C.R-1-m)) : p*C.K ≤ C.S := by
  apply density C false (B := 2*q*C.R-1-m) (c := (c:ℝ)+m) (by positivity) hD
    (by rw [card_dirs]; norm_num; linarith only [hp])
  intro d hd v
  obtain ⟨n,⟨S⟩⟩ := select C d hd hm hR v
  have hrun (i : ℕ) (hi : i+m < n) : S.owner i ∈ (∅ : Finset (DiscAddress A)) ∨
      ∃ j ≤ m, S.owner (i+j) ∈ sm C d false v := by
    right
    apply S.run hd hR hr ha h₂ hm hi
    rcases S.classes hd hc (show i < n by omega) with h|h
    · exact (h.trans_lt (C.hsr.trans C.hrR)).ne
    · exact (h.trans_lt C.hrR).ne
  have h₃ := run_count n m c 0 S.owner _ _ (S.small_span hd h₁ false)
    (fun _ _ _ _ he _ => (notMem_empty _ he).elim) hrun
  simp only [zero_mul,add_zero] at h₃
  have hh : (n:ℝ) ≤ (c+m:ℝ)*((sm C d false v).card:ℝ)+m := by exact_mod_cast h₃
  linarith only [S.width,hh]

/-- If s is below one, allow six other large discs. Each can reach at
most eighteen columns across the four shorter strips. -/
theorem bare (hR : 58 ≤ C.R) (hr : C.R ≤ 75) (ha : 2.915 ≤ C.r)
    (hs : C.s < 1) (hb : C.r ≤ 3.36)
    {p : ℝ} (hp : 14*p ≤ 4.8*C.R-132) : p*C.K ≤ C.S := by
  have hm : Margins C.R C.s (-0.6) 0.6 false := by
    norm_num [Margins]
    nlinarith [C.hs]
  have h₁ : LengthCap C.s 2 := Or.inl (by norm_num; linarith)
  have h₂ : LengthCap C.r 5 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hh (d : DiscAddress A) (hd : d.size = C.R) : 2*p ≤ (smallSet C d).card := by
    have hsec (v : Direction) :
        1.2*C.R-6 ≤ 7*((sm C d false v).card:ℝ)+18*((lg C d v).card:ℝ) := by
      obtain ⟨n,⟨S⟩⟩ := select C d hd hm (by linarith) v
      have hrun (i : ℕ) (hi : i+5 < n) : S.owner i ∈ lg C d v ∨
          ∃ j ≤ 5, S.owner (i+j) ∈ sm C d false v := by
        by_cases h : (S.owner i).size = C.R
        · exact .inl (S.lg_mem hd hR (by norm_num) (by norm_num) (by omega) h)
        · exact .inr (S.run hd (by linarith) hr ha h₂ hm hi h)
      have h₃ := run_count n 5 2 18 S.owner _ _ (S.small_span hd h₁ false)
        (S.large_span hd hr) hrun
      have h₄ : (n:ℝ) ≤ 7*((sm C d false v).card:ℝ)+18*((lg C d v).card:ℝ)+5 := by
        exact_mod_cast h₃
      linarith only [S.width,h₄]
    have h₅ := sum_le_sum (s := dirs false) (fun v _ => hsec v)
    rw [sum_const,nsmul_eq_mul,card_dirs,sum_add_distrib,← mul_sum,← mul_sum] at h₅
    norm_num at h₅
    have h₆ : ((largeSet C d).card:ℝ) ≤ 6 := by
      exact_mod_cast Initial.nearby_large C d hd hR 1 (by norm_num)
    unfold sm lg at h₅
    linarith only [h₅,h₆,hp,part_sum false (offset d) (smallSet C d),
      part_sum false (offset d) (largeSet C d)]
  have hD : C.R+C.s+1 ≤ 1.154*C.R := by linarith
  linarith only [C.owner_density hD hh]

end
end GlobalOptimality.Columns
