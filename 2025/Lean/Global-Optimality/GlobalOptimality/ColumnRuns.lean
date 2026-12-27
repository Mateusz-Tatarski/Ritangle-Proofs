import GlobalOptimality.ColumnCoverage

/-! # Propagating a common owner along the first exterior row -/

namespace GlobalOptimality.Columns
open Real Finset
open scoped Classical
noncomputable section
variable {A : Arrangement} {C : Classes A} {d : DiscAddress A}
    {lo hi : ℝ} {v : Direction} {n : ℕ}

namespace Selection
variable (S : Selection C d lo hi v n)

theorem join_edge (hd : d.size = C.R) (hr : C.R ≤ 75) {L a b l r X : ℝ}
    (hL : 49 ≤ L) (hR : L ≤ C.R) (T : Across L a b l r)
    {i j : ℕ} (i₀ : i < n) (j₀ : j < n)
    (e : Edge C.R X (S.site i) (S.site j))
    (hl : l*C.R ≤ max 0 X) (hh : max 0 X ≤ r*C.R)
    (ha : a ≤ (S.owner i).size) (hb : b ≤ (S.owner j).size) : S.owner i = S.owner j := by
  by_contra hne
  refine T.same hL hR hr e hl hh (S.sep hd i₀) (S.sep hd j₀) (S.cov i) (S.cov j) ha hb ?_
  rw [pos,pos,frame_dist,offset,offset,dist_sub_right]
  exact DiscAddress.separation hne

theorem join_full (hd : d.size = C.R) (hr : C.R ≤ 75) {L a b : ℝ}
    (hL : 49 ≤ L) (hR : L ≤ C.R) (T : Across L a b 0 0.68)
    (T' : Across L b a 0 0.68)
    (hl : -0.68 ≤ lo) (hh : hi ≤ 0.68) {i : ℕ} (h : i+1 < n)
    (ha : a ≤ (S.owner i).size) (hb : b ≤ (S.owner (i+1)).size) :
    S.owner i = S.owner (i+1) := by
  have hp := hL.trans hR
  rcases le_total (-0.5) (S.site i).re with he|he
  · have e := S.toStrip.forward hp hh h he
    exact S.join_edge hd hr hL hR T (by omega) h e
      (by rw [zero_mul]; exact le_max_left _ _) (max_le (by linarith) e.right) ha hb
  · have e := S.toStrip.backward hp hl h he
    exact (S.join_edge hd hr hL hR T' h (by omega) e
      (by rw [zero_mul]; exact le_max_left _ _) (max_le (by linarith) e.right) hb ha).symm

private theorem wide {e : DiscAddress A} (h : e.size ≠ C.s) : C.r ≤ e.size := by
  rcases C.all e.index with hs | hr | hb
  · exact (h hs).elim
  · exact le_of_eq hr.symm
  · exact C.hrR.le.trans_eq hb.symm

/-- The small class can be arbitrarily small. Adjacent non-small
owners coincide, including when one of them is a second large disc. -/
theorem run (hd : d.size = C.R) (hR : 49 ≤ C.R) (hr : C.R ≤ 75) (ha : 2.915 ≤ C.r)
    {m : ℕ} (hm : LengthCap C.r m) {oct : Bool} (h : Margins C.R C.s lo hi oct)
    {i : ℕ} (hi₀ : i+m < n) (hiR : (S.owner i).size ≠ C.R) :
    ∃ j ≤ m, S.owner (i+j) ∈ sm C d oct v := by
  have hl : -0.68 ≤ lo := by linarith [h.1,h.2.2.1]
  by_contra! hn
  have hs (j : ℕ) (hj : j ≤ m) : (S.owner (i+j)).size ≠ C.s :=
    fun he => hn j hj (S.sm_mem h (by omega) he)
  have he (j : ℕ) (hj : j ≤ m) : S.owner i = S.owner (i+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (ih (by omega)).trans ?_
      exact S.join_full hd hr (by norm_num) hR Bounds.base Bounds.base hl h.2.2.1
        (by omega) (ha.trans (wide (hs j (by omega)))) (ha.trans (wide (hs (j+1) hj)))
  have hs₀ := hs 0 (by omega)
  rw [add_zero] at hs₀
  have hsize : (S.owner i).size = C.r := by
    rcases C.all (S.owner i).index with h|h|h
    · exact (hs₀ h).elim
    · exact h
    · exact (hiR h).elim
  have := S.span_of hd (by omega) hi₀ (he m le_rfl) (m := m) (by rw [hsize]; exact hm)
  omega

theorem towards (hd : d.size = C.R) (hr : C.R ≤ 75) (hc : Clear C)
    {L a b t : ℝ} (hL : 49 ≤ L) (hR : L ≤ C.R) (ha : a ≤ C.r) (hb : b ≤ C.s)
    (T : Across L a b lo t) (T' : Across L b a t hi)
    (hl : 0 ≤ lo) (hh : hi ≤ 0.68)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n)
    (hi' : (S.owner i).size = C.r) (hj' : (S.owner j).size = C.r) :
    S.owner i = S.owner j := by
  let P (k : ℕ) := (S.site k).re ≤ t*C.R
  have h₁ (k : ℕ) (hk : k+1 < n) : lo*C.R ≤ (S.site k).re ∧ (S.site k).re ≤ hi*C.R :=
    ⟨S.left _ (by omega),S.right _ (by omega)⟩
  have h₂ (k : ℕ) (hk : k+1 < n) : 0 ≤ (S.site k).re :=
    (mul_nonneg hl C.hR.le).trans (h₁ _ hk).1
  have e (k : ℕ) (hk : k+1 < n) :=
    S.toStrip.forward (hL.trans hR) hh hk (by linarith [h₂ k hk])
  refine toward_cut (n := n) S.owner (fun d => d.size = C.r) P ?_ ?_ ?_ i j hij hj hi' hj'
  · intro k l hkl h
    dsimp [P] at h ⊢
    linarith [S.horizontal k l,show (k:ℝ) ≤ l by exact_mod_cast hkl]
  · intro k hk ht hk'
    exact S.join_edge hd hr hL hR T (by omega) hk (e _ hk)
      ((h₁ k hk).1.trans (le_max_right _ _)) (by rw [max_eq_right (h₂ k hk)]; exact ht)
      (ha.trans_eq hk'.symm) (hb.trans (C.radius_min _))
  · intro k hk ht hk'
    exact S.join_edge hd hr hL hR T' (by omega) hk (e _ hk)
      ((le_of_not_ge ht).trans (le_max_right _ _))
      (by rw [max_eq_right (h₂ k hk)]; exact (h₁ k hk).2)
      (hb.trans (C.radius_min _)) (ha.trans_eq hk'.symm)

/-- Full propagation to both ends contradicts the span of one middle disc. -/
theorem all_small (hd : d.size = C.R) (hr : C.R ≤ 75) (hc : Clear C)
    {L a b : ℝ} (hL : 49 ≤ L) (hR : L ≤ C.R) (ha : a ≤ C.r) (hb : b ≤ C.s)
    (T : Across L a b 0 0.68) (T' : Across L b a 0 0.68)
    (hl : -0.68 ≤ lo) (hh : hi ≤ 0.68)
    {m : ℕ} (hm : LengthCap C.r m) (hn : m < n)
    {i : ℕ} (hi₀ : i < n) : (S.owner i).size = C.s := by
  by_contra hbad
  have he := (S.classes hd hc hi₀).resolve_left hbad
  have hright (k : ℕ) (hk : i+k < n) : S.owner i = S.owner (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he' := ih (by omega)
      exact he'.trans (S.join_full hd hr hL hR T T' hl hh hk
        (by rw [← he',he]; exact ha) (hb.trans (C.radius_min _)))
  have hleft (k : ℕ) (hk : k ≤ i) : S.owner i = S.owner (i-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he' := ih (by omega)
      refine he'.trans (Eq.symm ?_)
      rw [show i-k = i-(k+1)+1 by omega]
      apply S.join_full hd hr hL hR T' T hl hh (by omega) (hb.trans (C.radius_min _))
      rw [show i-(k+1)+1 = i-k by omega,← he',he]
      exact ha
  have he₀ := hleft i le_rfl
  rw [Nat.sub_self] at he₀
  have hem : S.owner i = S.owner m := by
    rcases le_total i m with h|h
    · simpa [Nat.add_sub_of_le h] using hright (m-i) (by omega)
    · simpa [Nat.sub_sub_self h] using hleft (i-m) (by omega)
  have := S.span_of hd (by omega) hn (he₀.symm.trans hem) (m := m) (by rw [← he₀,he]; exact hm)
  omega

end Selection
end
end GlobalOptimality.Columns
