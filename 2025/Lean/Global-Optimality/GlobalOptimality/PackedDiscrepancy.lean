import GlobalOptimality.PackedCount

/-! # The packed checker for a whole radius interval -/

namespace GlobalOptimality.MeshCount.Packed

def checkBand (m B g w low n K a d : ℕ) : Bool :=
  (List.range ((m+1)/2)).all fun i =>
    (List.range (i+1)).all fun j =>
      compare w n (counts m B g w (low+n-1) i j * K) low a d

theorem checkBand_sound {m B g w low n K a d : ℕ}
    (hw : 0 < w) (hB : (2*B+1)^2 < pulse w 1)
    (ha : a+d*n < pulse (w-1) 1) (hK : K*(2*B+1)^2 < pulse (w-1) 1)
    (hm : 1 < m) (hg : 0 < g) (hk : 0 < K)
    (hc : checkBand m B g w low n K a d = true)
    {R : ℝ} (hr0 : 0 ≤ R) (hR : R ≤ B) (hlo : low*g ≤ (m:ℝ)^2 * R^2)
    (hhi : (m:ℝ)^2 * R^2 < (low+n : ℝ)*g) :
    ∃ k < n, (g:ℝ)*k ≤ (m:ℝ)^2*R^2 - low*g ∧
      SiteCap R ((a+d*k:ℝ)/K) := by
  let q := ⌊(m:ℝ)^2*R^2⌋₊
  have hq : (q:ℝ) ≤ (m:ℝ)^2 * R^2 := Nat.floor_le (by positivity)
  have hq' : (m:ℝ)^2 * R^2 < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hB' : q ≤ (m*B)^2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    exact hq.trans (by rw [mul_pow]; gcongr)
  let k := q/g - low
  have h1 : low*g ≤ q := Nat.le_floor (by push_cast; exact hlo)
  have h2 : q < (low+n)*g := by exact_mod_cast hq.trans_lt hhi
  have h3 : low ≤ q/g := (Nat.le_div_iff_mul_le hg).mpr h1
  have h4 : k < n := by
    have h := (Nat.div_lt_iff_lt_mul hg).mpr h2
    unfold k
    omega
  have h5 : (low+k)*g ≤ q := by
    unfold k
    rw [Nat.add_sub_of_le h3]
    exact Nat.div_mul_le_self _ _
  have h6 : q < (low+k+1)*g := by
    unfold k
    rw [Nat.add_sub_of_le h3, mul_comm]
    exact Nat.lt_mul_div_succ _ hg
  refine ⟨k,h4,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.mpr h5
    push_cast at h
    linarith
  · intro c
    have h : check m B (q+1) ((a+d*k)/K) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      apply List.all_eq_true.mpr
      intro j hj
      have hb := List.all_eq_true.mp (List.all_eq_true.mp hc i hi) j hj
      have hj' : j+1 < m := by
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        omega
      apply decide_eq_true
      apply (squareCount_le (show 0 < m by omega) hj' (Nat.succ_le_succ hB') hg (e := low+k)
        (by omega)).trans
      rw [Nat.le_div_iff_mul_le hk, mul_comm]
      exact compare_counts hw hB ha hK hb k h4
    have hcap := check_sound (by omega) h (c := c) hR (by push_cast; exact hq')
    have hh := (Nat.cast_le (α := ℝ) |>.mpr hcap).trans Nat.cast_div_le
    push_cast at hh
    exact hh

theorem packed_discrepancy {m A B g w low n K a d gamma : ℕ}
    (hw : 0 < w) (hB : (2*B+1)^2 < pulse w 1)
    (ha : a+d*n < pulse (w-1) 1) (hK : K*(2*B+1)^2 < pulse (w-1) 1)
    (hm : 1 < m) (hg : 0 < g) (hk : 0 < K) (hA : 0 < A)
    (hl : low*g = (m*A)^2) (hu : (m*B)^2 < (low+n)*g)
    (hbase : 1000000*a ≤ K*(3141592*A^2+1000*gamma*A))
    (hslope : 1000000*d*m^2*(A+B) ≤ K*g*(3141592*(A+B)+1000*gamma))
    (hc : checkBand m B g w low n K a d = true)
    {R : ℝ} (hR : A ≤ R) (hR' : R ≤ B) :
    SiteCap R (3.141592*R^2 + gamma/1000*R) := by
  have hp : 0 < (A:ℝ) := Nat.cast_pos.mpr hA
  have h0 : 0 ≤ R := hp.le.trans hR
  have h1 : (low:ℝ)*g = (m*A:ℝ)^2 := by exact_mod_cast hl
  have h2 : (m*B:ℝ)^2 < (low+n:ℝ)*g := by exact_mod_cast hu
  obtain ⟨k,_,hlo,hc⟩ := checkBand_sound hw hB ha hK hm hg hk hc h0 hR' (by
    rw [h1, mul_pow]; gcongr) (by
    apply lt_of_le_of_lt _ h2
    rw [mul_pow]
    gcongr)
  apply hc.mono le_rfl
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk' : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have h3 : (g:ℝ)*k ≤ (m:ℝ)^2*(R^2-(A:ℝ)^2) := by nlinarith
  have h4 : (g:ℝ)*k ≤ (m:ℝ)^2*((A:ℝ)+B)*(R-A) := by
    apply h3.trans
    apply le_of_eq_of_le (by ring : (m:ℝ)^2*(R^2-(A:ℝ)^2) = (m:ℝ)^2*(R+A)*(R-A))
    have hR0 : 0 ≤ R - A := sub_nonneg.mpr hR
    apply mul_le_mul_of_nonneg_right _ hR0
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h5 : (1000000:ℝ)*a ≤ K*(3141592*(A:ℝ)^2+1000*(gamma:ℝ)*A) := by exact_mod_cast hbase
  have h6 : (1000000:ℝ)*d*m^2*((A:ℝ)+B) ≤ K*g*(3141592*((A:ℝ)+B)+1000*(gamma:ℝ)) := by
    exact_mod_cast hslope
  rw [div_le_iff₀ hk']
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^2*((A:ℝ)+B) by positivity)
  linarith only [mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right h5 (show 0 ≤ (m:ℝ)^2*((A:ℝ)+B) by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3141592*(K:ℝ)*((A:ℝ)+B) by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1000*(K:ℝ)*gamma by positivity)]

end GlobalOptimality.MeshCount.Packed
