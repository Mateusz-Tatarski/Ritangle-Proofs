import GlobalOptimality.PackedDigits

/-! # Simultaneous disc-count bounds

The coefficient of a given power in the product of two packed offset
vectors counts pairs of grid coordinates. Multiplying by a geometric
series gives the cumulative count at all radii in the profile. -/

namespace GlobalOptimality.MeshCount.Packed
open Finset

def axisOffset (m B i k : ℕ) : ℕ := if k = B then 0 else offset m B i k

def powers (m B g w i : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => powers m B g w i l + pulse w ((axisOffset m B i l)^2/g)

theorem powers_eq (m B g w i n : ℕ) :
    powers m B g w i n = ∑ l ∈ range n, pulse w ((axisOffset m B i l)^2/g) := by
  induction n with
  | zero => simp [powers]
  | succ n ih => rw [powers, ih, sum_range_succ]

def counts (m B g w n i j : ℕ) : ℕ :=
  (powers m B g w i (2*B+1)*powers m B g w j (2*B+1)*ones w (n+1)) % pulse w (n+1)

def count (m B g i j q : ℕ) : ℕ :=
  ∑ x ∈ range (2*B+1), ∑ y ∈ range (2*B+1),
    if (axisOffset m B i x)^2/g + (axisOffset m B j y)^2/g ≤ q then 1 else 0

theorem count_bound (m B g i j q : ℕ) : count m B g i j q ≤ (2*B+1)^2 := by
  unfold count
  apply le_trans (b := ∑ _x ∈ range (2*B+1), ∑ _y ∈ range (2*B+1), 1)
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
  · simp [pow_two]

theorem sum_modEq {ι : Type*} {m : ℕ} {f g : ι → ℕ} (s : Finset ι)
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem pulse_prefix (w n d : ℕ) (hw : 0 < w) :
    (pulse w d * ones w n) ≡ pack w n (fun k => if d ≤ k then 1 else 0) [MOD pulse w n] := by
  rw [ones_eq _ _ hw]
  by_cases hd : d ≤ n
  · have h1 : pack w n (fun k => if d ≤ k then 1 else 0) =
        pulse w d * pack w (n-d) (fun _ => 1) := by
      unfold pack
      conv_lhs => rw [← Nat.add_sub_of_le hd, sum_range_add]
      have h0 : (∑ k ∈ range d, (if d ≤ k then 1 else 0) * pulse w k) = 0 :=
        sum_eq_zero fun _ hk => by simp [not_le.mpr (mem_range.mp hk)]
      rw [h0, zero_add, mul_sum]
      simp only [Nat.le_add_right, ite_true, one_mul, pulse_add]
    rw [h1]
    have hs : pack w n (fun _ => 1) = pack w (n-d) (fun _ => 1) +
        pulse w (n-d) * pack w d (fun _ => 1) := by
      unfold pack
      conv_lhs => rw [← Nat.sub_add_cancel hd, sum_range_add]
      simp only [pulse_add,one_mul,mul_sum]
    rw [hs,mul_add,← mul_assoc,← pulse_add,Nat.add_sub_of_le hd]
    exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  · have h1 : pack w n (fun k => if d ≤ k then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro k hk
      dsimp only
      have hk' := mem_range.mp hk
      rw [ite_eq_right (by omega), zero_mul]
    rw [h1]
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_mul_of_dvd_left
    rw [pulse_eq,pulse_eq]
    exact pow_dvd_pow _ (by omega)

theorem counts_eq (m B g w n i j : ℕ) (hw : 0 < w)
    (hB : (2*B+1)^2 < pulse w 1) :
    counts m B g w n i j = pack w (n+1) (count m B g i j) := by
  have h1 : (powers m B g w i (2*B+1)*powers m B g w j (2*B+1)*ones w (n+1)) ≡
      pack w (n+1) (count m B g i j) [MOD pulse w (n+1)] := by
    rw [powers_eq, powers_eq]
    simp only [sum_mul,mul_sum,← pulse_add]
    rw [sum_comm]
    unfold count
    rw [pack_sum]
    apply sum_modEq
    intro x _
    rw [pack_sum]
    apply sum_modEq
    intro y _
    exact pulse_prefix _ _ _ hw
  unfold counts
  exact Eq.trans h1 (Nat.mod_eq_of_lt (pack_lt fun k _ => (count_bound _ _ _ _ _ _).trans_lt hB))

theorem compare_counts {m B g w n i j low K a d : ℕ}
    (hw : 0 < w) (hB : (2*B+1)^2 < pulse w 1)
    (ha : a+d*n < pulse (w-1) 1) (hK : K*(2*B+1)^2 < pulse (w-1) 1)
    (hc : compare w n (counts m B g w (low+n-1) i j * K) low a d = true) :
    ∀ k < n, K*count m B g i j (low+k) ≤ a+d*k := by
  by_cases hn : n = 0
  · subst n; simp
  have hp : pulse (w-1) 1 ≤ pulse w 1 := by
    simp only [pulse_eq,pow_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : ∀ k < low+n, K * count m B g i j k < pulse w 1 :=
    fun _ _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_bound _ _ _ _ _ _)) (hK.trans_le hp)
  apply compare_sound hw ha (fun k _ => lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (count_bound _ _ _ _ _ _)) hK) _ hc
  rw [counts_eq _ _ _ _ _ _ _ hw hB, show low+n-1+1 = low+n by omega,
    mul_comm, ← pack_mul, Nat.shiftRight_eq_div_pow,
    ← show pulse w low = 2^(w*low) by simp [pulse,Nat.shiftLeft_eq],
    pack_div _ _ _ _ (by omega) h, Nat.add_sub_cancel_left,
    Nat.mod_eq_of_lt (pack_lt fun k hk => h _ (by omega))]


theorem rows_le {m B j q : ℕ} (hm : 0 < m) (hj : j+1 < m)
    (hq : q ≤ (m*B)^2 + 1) :
    rowCount m j q ≤ ∑ k ∈ range (2*B+1), if axisOffset m B j k ^ 2 < q then 1 else 0 := by
  by_cases h : q = 0
  · simp [rowCount,h]
  let a := (j+1+(q-1).sqrt)/m
  let b := ((q-1).sqrt-j)/m
  have hs : (q-1).sqrt ≤ m*B := Nat.sqrt_le_sqrt (show q-1 ≤ (m*B)^2 by omega) |>.trans
    (Nat.sqrt_eq' _).le
  have ha : a ≤ B := by
    unfold a
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, mul_comm B m]
    omega
  have hb : b ≤ B := by
    unfold b
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, mul_comm B m]
    omega
  have hsub : Icc (B-b) (B+a) ⊆ range (2*B+1) := by
    intro k hk
    rw [mem_Icc] at hk
    exact mem_range.mpr (by omega)
  have h1 : rowCount m j q ≤ ∑ k ∈ Icc (B-b) (B+a), if axisOffset m B j k ^ 2 < q then 1 else 0 := by
    rw [rowCount, ite_eq_right (by simpa using h)]
    have hc : ∀ k ∈ Icc (B-b) (B+a), axisOffset m B j k ^ 2 < q := by
      intro k hk
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      have h1 := Nat.mul_le_mul_left m (show B ≤ k+b by omega)
      have h2 := Nat.mul_le_mul_left m hu
      rw [mul_add] at h1 h2
      have h3 : m*a ≤ j+1+(q-1).sqrt := Nat.mul_div_le _ _
      have h4 : m*b ≤ (q-1).sqrt-j := Nat.mul_div_le _ _
      have h5 : axisOffset m B j k ≤ (q-1).sqrt := by
        unfold axisOffset
        by_cases hk' : k = B
        · simp [hk']
        rw [ite_eq_right hk']
        unfold offset
        apply max_le
        · by_cases hj' : j ≤ (q-1).sqrt
          · omega
          · have hb' : b = 0 := by unfold b; rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_div]
            have h6 := Nat.mul_le_mul_left m (show B+1 ≤ k by omega)
            rw [mul_add, mul_one] at h6
            omega
        · omega
      exact Nat.lt_of_le_pred (Nat.pos_of_ne_zero h) (Nat.le_sqrt'.mp h5)
    rw [sum_congr rfl (g := fun _ => 1) (fun k hk => ite_eq_left (hc k hk))]
    rw [sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
    change a+1+b ≤ _
    omega
  exact h1.trans (sum_le_sum_of_subset_of_nonneg hsub (by intros; omega))

theorem squareCount_le {m B i j g q e : ℕ} (hm : 0 < m) (hj : j+1 < m)
    (hq : q ≤ (m*B)^2 + 1) (hg : 0 < g)
    (he : q-1 < (e+1)*g) :
    squareCount m B i j q ≤ count m B g i j e := by
  rw [squareCount, sumColumns_eq, count]
  apply sum_le_sum
  intro x _
  unfold column
  apply le_trans (rows_le (B := B) hm hj (by omega))
  apply sum_le_sum
  intro y _
  split
  · rename_i hy
    have hx : axisOffset m B i x ≤ offset m B i x := by unfold axisOffset; split <;> simp
    have h0 : axisOffset m B i x ^ 2 + axisOffset m B j y ^ 2 < (e+1)*g := by
      have hx' := Nat.pow_le_pow_left hx 2
      omega
    have h1 := Nat.div_mul_le_self (axisOffset m B i x ^ 2) g
    have h2 := Nat.div_mul_le_self (axisOffset m B j y ^ 2) g
    have h3 : (axisOffset m B i x ^ 2/g+axisOffset m B j y ^ 2/g)*g < (e+1)*g := by
      rw [add_mul]
      omega
    rw [Nat.mul_lt_mul_right hg] at h3
    rw [ite_eq_left (by omega)]
  · exact Nat.zero_le _

end GlobalOptimality.MeshCount.Packed
