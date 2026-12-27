import GlobalOptimality.RadiusCases

/-! # Initial area exclusions

The forbidden triple test can be applied before the large-radius row
argument. In this part the three classes are allowed to be empty.
-/

namespace GlobalOptimality
namespace Classes

noncomputable section
variable {A : Arrangement} (C : Classes A)

theorem radius_min (d : DiscAddress A) : C.s ≤ d.size := by
  change C.s ≤ A.radius d.index
  rcases C.all d.index with h | h | h
  · exact h.ge
  · exact C.hsr.le.trans_eq h.symm
  · exact (C.hsr.trans C.hrR).le.trans_eq h.symm

theorem effective_large {a b : ℚ} (ha : (a:ℝ) ≤ C.R) (hb : (b:ℝ) ≤ C.s)
    (ht : forbiddenTriple (707107/1000000) a a b = true)
    (hg : C.R + 707107/1000000 < grownRadius C.R b (707107/1000000)) :
    2*Real.sqrt 3*(grownRadius C.R b (707107/1000000))^2*C.K ≤ 1 := by
  have h := forbiddenTriple_sound ht
  have hb' : 0 < (b:ℝ) := h.1.trans h.2.2.2.1
  let g := grownRadius C.R b (707107/1000000) - C.R
  have hp : 0 ≤ g := by unfold g; linarith
  have he : C.R+g = grownRadius C.R b (707107/1000000) := by unfold g; ring
  rw [← he]
  apply A.large_packing C.hR hp
  intro d e hd he' hne
  have hsep := A.enlarged_separation_of_forbidden_third hne fun f hfd hfe => by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      A.no_triple_of_forbidden hne hfe.symm hfd ht (ha.trans_eq hd.symm)
        (ha.trans_eq he'.symm) (hb.trans (C.radius_min f))
  have hh := A.grown_separation hb' (fun f => hb.trans (C.radius_min f)) hsep
    (hd.symm ▸ hg) (he'.symm ▸ hg)
  rw [hd, he', ← he, ← two_mul] at hh
  exact hh

theorem grown_large (hR : 10 ≤ C.R) (hs : 1.9 ≤ C.s) :
    2*Real.sqrt 3*(C.R+1.61)^2*C.K ≤ 1 := by
  have h : C.R+1.61 ≤ grownRadius C.R (1.9:ℚ) (707107/1000000) := by
    unfold grownRadius
    norm_num
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h₁ := C.effective_large (a := 10) (b := 1.9)
    (by norm_num; exact hR) (by norm_num; linarith) (by decide +kernel)
    (by linarith)
  have h₂ : 0 < C.R+1.61 := by linarith
  have hK := C.nonneg.2.2
  exact le_trans (by gcongr) h₁

/-- A uniform test using a common cap for the two smaller classes. -/
theorem common_cap {n g : ℝ} (hs : SiteCap C.s n) (hr : SiteCap C.r n)
    (hscore : bound ≤ A.score) (hg : 0 ≤ g)
    (hpack : 2*Real.sqrt 3*(C.R+g)^2*C.K ≤ 1) :
    1 ≤ n/322 + 0.9069*((C.R+0.708)/(C.R+g))^2 := by
  have hR := C.hR
  have hN : SiteCap C.R (Real.pi*(C.R+0.708)^2) :=
    (SiteCap.tile _ hR.le).mono le_rfl (by
      have hu : Real.sqrt (1/2) ≤ 0.708 := Real.sqrt_le_iff.mpr (by norm_num)
      gcongr)
  have hd := C.density_le (by linarith [bound_gt])
  have hk := C.nonneg.2.2
  have h := C.coverage hs hr hN
  have hb : Real.pi*(C.R+0.708)^2*C.K ≤ 0.9069*((C.R+0.708)/(C.R+g))^2 :=
    by
      calc
        _ = (Real.pi/(2*Real.sqrt 3)) * ((C.R+0.708)/(C.R+g))^2 *
            (2*Real.sqrt 3*(C.R+g)^2*C.K) := by field_simp
        _ ≤ 0.9069*((C.R+0.708)/(C.R+g))^2*1 := by
          gcongr
          exact delta_bounds.2
        _ = _ := by ring
  linarith only [h, hb, mul_le_mul_of_nonneg_left hd hr.nonneg, mul_nonneg hr.nonneg hk]

/-- The first range of Section 4 with all radii at least 1.9. -/
theorem initial_middle (hscore : bound ≤ A.score) (hR : 10 ≤ C.R) (hR' : C.R ≤ 75)
    (hs : 1.9 ≤ C.s) : 581/64 < C.r^2 := by
  by_contra! hr
  have hk := SiteCap.critical hr
  have hc := C.common_cap (hk.mono C.hsr.le le_rfl) hk hscore (by norm_num) (C.grown_large hR hs)
  have h : (C.R+0.708)/(C.R+1.61) ≤ 0.989 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hs' := pow_le_pow_left₀ (by have := C.hR; positivity) h 2
  linarith

theorem exclude_with_cap {n N : ℝ} (hscore : bound ≤ A.score)
    (hn : SiteCap C.r n) (hN : SiteCap C.R N)
    (h : N - n < (1-n/322)*(2*Real.sqrt 3*C.R^2)) (hn' : n < 322) : False := by
  have hcov := C.coverage (hn.mono C.hsr.le le_rfl) hn hN
  have hD := C.density_le (by linarith [bound_gt])
  have hK := C.nonneg.2.2
  have hQ := C.packing
  rw [Q, le_div_iff₀ (by positivity)] at hQ
  have hp : 2*Real.sqrt 3*C.R^2*C.K ≤ 1 := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith only [hQ]
  have h₀ : 1-n/322 ≤ (N-n)*C.K := by
    linarith only [hcov, mul_le_mul_of_nonneg_left hD hn.nonneg]
  have hpos : 0 < C.K := by
    by_contra! hbad
    rw [le_antisymm hbad hK, mul_zero] at h₀
    linarith
  linarith only [mul_lt_mul_of_pos_right h hpos, h₀,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 1-n/322 by linarith)]

theorem initial_cap {n T : ℝ} (hscore : bound ≤ A.score)
    (hn : SiteCap C.r n) (hT : 0 < T) (hR : T ≤ C.R)
    (h : n/322+0.9069*(1+0.708/T)^2 < 1) : False := by
  have hN := SiteCap.tile_relative hT hR
  have hcov := C.coverage (hn.mono C.hsr.le le_rfl) hn hN
  have hD := C.density_le (by linarith [bound_gt])
  have hK := C.nonneg.2.2
  have hQ := C.packing.trans delta_bounds.2
  unfold Q at hQ
  linarith only [hcov, h, mul_le_mul_of_nonneg_left hD hn.nonneg,
    mul_nonneg hn.nonneg hK, mul_le_mul_of_nonneg_left hQ (sq_nonneg (1+0.708/T))]

theorem initial_small (hscore : bound ≤ A.score) (hR : 17 ≤ C.R) : 1 ≤ C.r := by
  by_contra! hr
  exact C.initial_cap hscore (SiteCap.small hr) (by norm_num) hR (by norm_num)

theorem initial_small_middle (hscore : bound ≤ A.score) (hR : 27 ≤ C.R) :
    13778/4096 ≤ C.r^2 := by
  by_contra! hr
  have hn : SiteCap C.r 12 := fun _ => by exact_mod_cast MeshCount.card_le_12 hr
  exact C.initial_cap hscore hn (by norm_num) hR (by norm_num)

end
end Classes

namespace MeshCount

/-- The site profile below fourteen supplies an exclusion test for
every transition, including the value on the jump itself. -/
def upperTest (low : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (12544 < low)
  | (q,n) :: rows => (decide (q ≤ 6400 ∨ 322*64*10000*n < 322*64*10000*43 +
      (322-43)*34641*low)) && upperTest q rows

theorem upperTest_sound (low : ℕ) (rows : List (ℕ × ℕ)) (h : upperTest low rows = true)
    (d : ℕ) (hd : 6400 ≤ d) (hd' : d ≤ 12544) (hl : low ≤ d) :
    322*64*10000*threshold rows d < 322*64*10000*43 + (322-43)*34641*d := by
  induction rows generalizing low with
  | nil =>
    simp [upperTest] at h
    omega
  | cons pair rows ih =>
    obtain ⟨q,n⟩ := pair
    simp only [upperTest, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [threshold]
    split
    · omega
    · exact ih _ h.2 (by omega)

theorem profile14_upper : upperTest 0 profile14 = true := by decide +kernel

theorem cap14 {R : ℝ} (hR : 10 ≤ R) (hR' : R ≤ 14) :
    ∃ N, SiteCap R N ∧ N - 43 < (1-43/322)*(2*Real.sqrt 3*R^2) := by
  let d := ⌊64*R^2⌋₊
  have h₀ : 0 ≤ R := by linarith
  have hd : 6400 ≤ d := Nat.le_floor (by norm_num; nlinarith)
  have hd' : d ≤ 12544 := Nat.floor_le_of_le (by norm_num; nlinarith)
  have h := upperTest_sound 0 profile14 profile14_upper d hd hd' (Nat.zero_le _)
  have h' : (322*64*10000:ℝ)*threshold profile14 d < 322*64*10000*43 +
      279*34641*(d:ℝ) := by
    have h₁ := (Nat.cast_lt (α := ℝ)).mpr h
    norm_num at h₁ ⊢
    exact h₁
  have hs : 3.4641 ≤ 2*Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  refine ⟨threshold profile14 d, fun c => Nat.cast_le.mpr (card_le_profile14 h₀ hR'), ?_⟩
  have hd'' : (d:ℝ) ≤ 64*R^2 := Nat.floor_le (by positivity)
  linarith only [h', hd'', mul_le_mul_of_nonneg_right hs (sq_nonneg R)]

end MeshCount

theorem Classes.initial_14 {A : Arrangement} (C : Classes A)
    (hscore : bound ≤ A.score) (hR : 10 ≤ C.R) (hR' : C.R ≤ 14) : 25/2 ≤ C.r^2 := by
  by_contra! hr
  obtain ⟨N,hN,ht⟩ := MeshCount.cap14 hR hR'
  have hn : SiteCap C.r 43 := by
    intro c
    have h := MeshCount.check_sound (m := 8) (B := 4) (q := 800) (n := 43)
      (by decide) (by decide +kernel) (c := c) (r := C.r)
      (by norm_num; nlinarith) (by norm_num; linarith)
    exact_mod_cast h
  exact C.exclude_with_cap hscore hn hN ht (by norm_num)

open Finset

/-- Any arrangement with a largest radius above ten and a radius below
3.8 has three ordered classes, possibly with an empty middle class. -/
theorem Arrangement.initial_classes (A : Arrangement) (i : Fin A.orbitCount)
    (hmax : ∀ j, A.radius j ≤ A.radius i)
    (hR : 10 < A.radius i) (hsmall : ∃ j, A.radius j < 3.8) :
    ∃ C : Classes A, C.R = A.radius i ∧ C.s < 3.8 := by
  classical
  obtain ⟨j,hj⟩ := hsmall
  obtain ⟨l,_,hl⟩ := exists_min_image univ A.radius ⟨j, mem_univ _⟩
  have hmin : ∀ k, A.radius l ≤ A.radius k := fun k => hl k (mem_univ k)
  have hs := (hmin j).trans_lt hj
  have hlt : A.radius l < A.radius i := by linarith
  by_cases hm : ∃ k, A.radius l < A.radius k ∧ A.radius k < A.radius i
  · obtain ⟨k,hk,hk'⟩ := hm
    refine ⟨⟨A.radius l, A.radius k, A.radius i, A.radius_pos l, hk, hk', ?_⟩, rfl, hs⟩
    intro m
    by_contra! h
    have hsub : {A.radius m, A.radius l, A.radius k, A.radius i} ⊆ A.sizes := by
      simp [insert_subset_iff, A.radius_mem]
    have hc := card_le_card hsub
    simp [h.1, h.2.1, h.2.2, hk.ne, hk'.ne, hlt.ne] at hc
    have := A.sizes_card
    omega
  · refine ⟨⟨A.radius l, (A.radius l + A.radius i)/2, A.radius i, A.radius_pos l,
      by linarith, by linarith, ?_⟩, rfl, hs⟩
    intro m
    by_contra! h
    exact hm ⟨m, lt_of_le_of_ne (hmin m) h.1.symm, lt_of_le_of_ne (hmax m) h.2.2⟩

/-- The residual initial region after the small-radius tests. -/
structure InitialRegion {A : Arrangement} (C : Classes A) : Prop where
  lower : 10 < C.R
  upper : C.R < 75
  small : C.s < 3.8
  below_fourteen : C.R ≤ 14 → 25/2 ≤ C.r^2
  above_seventeen : 17 ≤ C.R → 1 ≤ C.r
  above_twenty_seven : 27 ≤ C.R → 13778/4096 ≤ C.r^2
  large_small : 1.9 ≤ C.s → 581/64 < C.r^2

theorem initial_reduction
    (exclude : ∀ (A : Arrangement), bound ≤ A.score → ∀ C : Classes A, InitialRegion C → False)
    (A : Arrangement) (hs : bound ≤ A.score) (i : Fin A.orbitCount)
    (hmax : ∀ j, A.radius j ≤ A.radius i) (hR : 10 < A.radius i)
    (hsmall : ∃ j, A.radius j < 3.8) : 75 ≤ A.radius i := by
  by_contra! h
  obtain ⟨C, hC, hs'⟩ := A.initial_classes i hmax hR hsmall
  rw [← hC] at hR h
  exact exclude A hs C ⟨hR,h,hs',C.initial_14 hs hR.le,C.initial_small hs,
    C.initial_small_middle hs,C.initial_middle hs hR.le h.le⟩

end GlobalOptimality
