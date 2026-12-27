import GlobalOptimality.Result

/-! # Density inequalities for three classes

The classes may be empty. In particular the initial radius reduction can
pad a one- or two-radius packing with unused radii. Each bound is on the
number of sites in a single translated disc, including tangencies.
-/

namespace GlobalOptimality
open Finset

noncomputable section

/-- A uniform upper bound over all real centres, including boundary sites. -/
def SiteCap (a N : ℝ) : Prop :=
  ∀ c, ((discSiteFinset c a).card : ℝ) ≤ N

theorem SiteCap.nonneg {a N : ℝ} (h : SiteCap a N) : 0 ≤ N :=
  (Nat.cast_nonneg _).trans (h 0)

theorem SiteCap.mono {a b N M : ℝ} (h : SiteCap b N) (hab : a ≤ b) (hNM : N ≤ M) :
    SiteCap a M := by
  intro c
  have hs : discSiteFinset c a ⊆ discSiteFinset c b :=
    fun _ hp => mem_discSiteFinset.mpr ((mem_discSiteFinset.mp hp).trans hab)
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((h c).trans hNM)

theorem SiteCap.tile (r : ℝ) (hr : 0 ≤ r) :
    SiteCap r (Real.pi * (r + Real.sqrt (1/2))^2) :=
  fun c => discSiteFinset_card_le_tile_area c hr

theorem SiteCap.small {s : ℝ} (hs : s < 1) : SiteCap s 4 := by
  intro c
  exact_mod_cast small_disc_capacity hs (discSiteFinset c s) (fun _ hz => mem_discSiteFinset.mp hz)

theorem SiteCap.under_critical {r : ℝ} (hr : r^2 < 17/2) : SiteCap r 28 := by
  intro c
  exact_mod_cast (card_le_28 (c := c) hr)

theorem SiteCap.two {s : ℝ} (hs : s < 1 / Real.sqrt 2) : SiteCap s 2 := by
  intro c
  let D := discSiteFinset c s
  have hpair (x y : ℤ × ℤ) (hx : x ∈ D) (hy : y ∈ D) :
      (x.1-y.1)^2 + (x.2-y.2)^2 ≤ 1 := by
    have h := dist_triangle (grid x.1 x.2) c (grid y.1 y.2)
    rw [dist_comm c] at h
    have hd : dist (grid x.1 x.2) (grid y.1 y.2) < Real.sqrt 2 := by
      have h' : 2 * s < Real.sqrt 2 := by
        have hs' := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mp hs
        have hsp := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
          mul_lt_mul_of_pos_right hs' hsp]
      exact lt_of_le_of_lt (by linarith [mem_discSiteFinset.mp hx, mem_discSiteFinset.mp hy]) h'
    have hsq := pow_lt_pow_left₀ hd dist_nonneg (by decide : 2 ≠ 0)
    rw [dist_sq_coordinates, Real.sq_sqrt (by norm_num)] at hsq
    change ((x.1:ℝ)-y.1)^2 + ((x.2:ℝ)-y.2)^2 < 2 at hsq
    have hsq' : (x.1-y.1)^2 + (x.2-y.2)^2 < 2 := by exact_mod_cast hsq
    omega
  have haxis (x y : ℤ × ℤ) (hx : x ∈ D) (hy : y ∈ D) :
      (x.1 = y.1 ∨ x.2 = y.2) ∧ |x.1-y.1| ≤ 1 ∧ |x.2-y.2| ≤ 1 := by
    have h := hpair x y hx hy
    refine ⟨?_,?_,?_⟩
    · by_contra! hn
      have hp : 1 ≤ (x.1-y.1)^2 :=
        Int.add_one_le_of_lt (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.1))
      have hq : 1 ≤ (x.2-y.2)^2 :=
        Int.add_one_le_of_lt (sq_pos_of_ne_zero (sub_ne_zero.mpr hn.2))
      linarith
    · by_contra! hn
      have hn' : 2 ≤ |x.1-y.1| := by omega
      nlinarith [sq_nonneg (x.2-y.2), sq_abs (x.1-y.1)]
    · by_contra! hn
      have hn' : 2 ≤ |x.2-y.2| := by omega
      nlinarith [sq_nonneg (x.1-y.1), sq_abs (x.2-y.2)]
  have hcard : D.card ≤ 2 := by
    by_cases hn : D.Nonempty
    · obtain ⟨p, hp⟩ := hn
      by_cases hline : ∀ q ∈ D, q.1 = p.1
      · obtain ⟨q,hq,hmin⟩ := exists_min_image D Prod.snd ⟨p,hp⟩
        have hsub : D ⊆ {q, (q.1,q.2+1)} := by
          intro z hz
          have h₁ := (hline z hz).trans (hline q hq).symm
          have h₂ := hmin z hz
          have h₃ := abs_le.mp (haxis z q hz hq).2.2
          simp only [mem_insert, mem_singleton, Prod.ext_iff]
          omega
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
      · push Not at hline
        obtain ⟨q,hq,hneq⟩ := hline
        have heq := (haxis q p hq hp).1.resolve_left hneq
        have hsub : D ⊆ {p,q} := by
          intro z hz
          have h₁ := (haxis z p hz hp).1
          have h₂ := (haxis z q hz hq).1
          have h₃ := abs_le.mp (haxis q p hq hp).2.1
          have h₄ := abs_le.mp (haxis z p hz hp).2.1
          have h₅ := abs_le.mp (haxis z q hz hq).2.1
          simp only [mem_insert, mem_singleton, Prod.ext_iff]
          omega
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      decide
  exact_mod_cast hcard

/-- Three ordered radii accounting for every orbit. -/
structure Classes (A : Arrangement) where
  s : ℝ
  r : ℝ
  R : ℝ
  hs : 0 < s
  hsr : s < r
  hrR : r < R
  all : ∀ i, A.radius i = s ∨ A.radius i = r ∨ A.radius i = R

namespace Classes
variable {A : Arrangement} (C : Classes A)

def small : Finset (Fin A.orbitCount) := A.largeOrbits C.s
def middle : Finset (Fin A.orbitCount) := A.largeOrbits C.r
def large : Finset (Fin A.orbitCount) := A.largeOrbits C.R
def S : ℝ := A.largeDensity C.s
def J : ℝ := A.largeDensity C.r
def K : ℝ := A.largeDensity C.R
def Q : ℝ := Real.pi * C.R^2 * C.K
def M : ℝ := Real.pi * C.r^2 * C.J

theorem hs' : 0 < C.r := C.hs.trans C.hsr
theorem hR : 0 < C.R := C.hs'.trans C.hrR

theorem nonneg : 0 ≤ C.S ∧ 0 ≤ C.J ∧ 0 ≤ C.K :=
  ⟨A.largeDensity_nonneg _, A.largeDensity_nonneg _, A.largeDensity_nonneg _⟩

theorem Q_nonneg : 0 ≤ C.Q := mul_nonneg (by positivity) C.nonneg.2.2

theorem small_middle : Disjoint C.small C.middle := by
  rw [disjoint_left]
  intro i hi hj
  exact C.hsr.ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem middle_large : Disjoint C.middle C.large := by
  rw [disjoint_left]
  intro i hi hj
  exact C.hrR.ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem split : C.small ∪ C.middle ∪ C.large = univ := by
  ext i
  simp only [mem_union, small, middle, large, Arrangement.largeOrbits, mem_filter,
    mem_univ, true_and, iff_true]
  exact or_assoc.mpr (C.all i)

theorem disjoint : Disjoint (C.small ∪ C.middle) C.large := by
  rw [disjoint_left]
  intro i hi hj
  rcases mem_union.mp hi with hs | hm
  · exact (C.hsr.trans C.hrR).ne ((mem_filter.mp hs).2.symm.trans (mem_filter.mp hj).2)
  · exact disjoint_left.mp C.middle_large hm hj

theorem total : C.S + C.J + C.K = A.discDensity := by
  have h := congrArg card C.split
  rw [card_union_of_disjoint C.disjoint, card_union_of_disjoint C.small_middle,
    card_univ, Fintype.card_fin] at h
  unfold S J K Arrangement.largeDensity Arrangement.discDensity
  rw [← add_div, ← add_div]
  congr 1
  exact_mod_cast h

theorem density_le (hscore : 322 ≤ A.score) : C.S + C.J + C.K ≤ 1/322 := by
  rw [C.total, A.discDensity_eq, one_div]
  exact inv_anti₀ (by norm_num) hscore

theorem density_bound (hscore : bound ≤ A.score) :
    C.S + C.J + C.K ≤ (1 - Real.pi / (2 * Real.sqrt 3))/30 := by
  rw [C.total, A.discDensity_eq]
  have hb : 0 < bound := by linarith [bound_gt]
  exact (inv_anti₀ hb hscore).trans_eq (by unfold bound; rw [inv_div])

theorem area (a : ℝ) :
    A.areaFraction (A.largeOrbits a) = Real.pi * a^2 * A.largeDensity a := by
  unfold Arrangement.areaFraction Arrangement.largeDensity
  rw [sum_congr rfl (g := fun _ => Real.pi * a^2)
    (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul]
  ring

theorem packing : C.Q ≤ Real.pi/(2*Real.sqrt 3) := by
  rw [Q, K, ← area]
  exact A.equal_radius_areaFraction _ C.hR (fun i hi => (mem_filter.mp hi).2)

theorem two_packing :
    (2*Real.sqrt 3/Real.pi)*C.M +
      sectorRatio (Real.sqrt (C.R*C.r^2/(C.R+2*C.r))/C.R)*C.Q ≤ 1 := by
  rw [M, Q, J, K, ← area, ← area]
  exact A.two_radius_areaFraction C.middle C.large C.middle_large C.hs' C.hrR.le
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2)

theorem area_bound : 2*Real.sqrt 3*C.r^2*C.J + C.Q ≤ 1 := by
  have hr := C.hs'
  have hR := C.hR
  have hx : 0 < Real.sqrt (C.R*C.r^2/(C.R+2*C.r))/C.R := by positivity
  have hα : 1 ≤ sectorRatio (Real.sqrt (C.R*C.r^2/(C.R+2*C.r))/C.R) := by
    rw [sectorRatio, le_div_iff₀ (Real.arctan_pos.mpr hx), one_mul]
    exact Real.arctan_le_self hx.le
  have hh := mul_le_mul_of_nonneg_right hα C.Q_nonneg
  have h := C.two_packing
  rw [M, show (2*Real.sqrt 3/Real.pi)*(Real.pi*C.r^2*C.J) =
    2*Real.sqrt 3*C.r^2*C.J by field_simp] at h
  linarith

theorem coverage {k n N : ℝ} (hk : SiteCap C.s k) (hn : SiteCap C.r n)
    (hN : SiteCap C.R N) : 1 ≤ k*C.S + n*C.J + N*C.K := by
  let f (i : Fin A.orbitCount) := if A.radius i = C.s then k else
    if A.radius i = C.r then n else N
  have hf (i : Fin A.orbitCount) : SiteCap (A.radius i) (f i) := by
    rcases C.all i with he | he | he
    · simp [f, he, hk]
    · simp [f, he, C.hsr.ne', hn]
    · simp [f, he, C.hrR.ne', (C.hsr.trans C.hrR).ne', hN]
  have hsum := A.cellArea_le_capacity_sum (fun i => ⌊f i⌋₊)
    (fun i _ => Nat.le_floor (hf i _))
  have hc : A.cellArea ≤ ∑ i, f i :=
    hsum.trans (sum_le_sum fun i _ => Nat.floor_le (hf i).nonneg)
  rw [← C.split, sum_union C.disjoint, sum_union C.small_middle] at hc
  have h₁ : ∑ i ∈ C.small, f i = C.small.card * k := by
    rw [sum_congr rfl (g := fun _ => k) (fun i hi => by simp [f, (mem_filter.mp hi).2]),
      sum_const, nsmul_eq_mul]
  have h₂ : ∑ i ∈ C.middle, f i = C.middle.card * n := by
    rw [sum_congr rfl (g := fun _ => n)
      (fun i hi => by simp [f, (mem_filter.mp hi).2, C.hsr.ne']), sum_const, nsmul_eq_mul]
  have h₃ : ∑ i ∈ C.large, f i = C.large.card * N := by
    rw [sum_congr rfl (g := fun _ => N)
      (fun i hi => by simp [f, (mem_filter.mp hi).2, C.hrR.ne', (C.hsr.trans C.hrR).ne']),
      sum_const, nsmul_eq_mul]
  rw [h₁,h₂,h₃] at hc
  unfold S J K Arrangement.largeDensity
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div,
    le_div_iff₀ A.cellArea_pos, one_mul]
  simpa [small, middle, large, mul_comm] using hc

/-- The single-variable test of Section 4.2. -/
theorem scalar {k n N p : ℝ} (hk : SiteCap C.s k) (hn : SiteCap C.r n)
    (hN : SiteCap C.R N) (hkn : k ≤ n) (hscore : 322 ≤ A.score)
    (hsmall : p*C.K ≤ C.S) :
    322-n ≤ (N-n-p*(n-k))*(322*C.K) := by
  have hd := C.density_le hscore
  have hs := C.coverage hk hn hN
  have hn' := hn.nonneg
  nlinarith only [hs, mul_le_mul_of_nonneg_left hd hn',
    mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr hkn)]

theorem scalar_area {k n N a w b : ℝ} (hk : SiteCap C.s k) (hn : SiteCap C.r n)
    (hN : SiteCap C.R N) (hkn : k ≤ n) (hscore : 322 ≤ A.score)
    (ha : 0 ≤ a) (harea : a*C.J + w*C.K ≤ b) :
    a*(322-k)-322*b*(n-k) ≤ (a*(N-k)-w*(n-k))*(322*C.K) := by
  have hd := C.density_le hscore
  have hs := C.coverage hk hn hN
  have h := mul_le_mul_of_nonneg_left hd hk.nonneg
  have H : 1-k/322 ≤ (n-k)*C.J+(N-k)*C.K := by linarith only [hs,h]
  linarith only [mul_le_mul_of_nonneg_left H ha,
    mul_le_mul_of_nonneg_left harea (sub_nonneg.mpr hkn)]

end Classes

def Candidate.classes {A : Arrangement} (C : Candidate A) : Classes A :=
  ⟨A.radius C.smallest, A.radius C.middle, A.radius C.largest, A.radius_pos _,
    C.first, C.second, C.sizes⟩

end
end GlobalOptimality
