import GlobalOptimality.TransferSigns

/-! # Charging an interval of directed edges -/

namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 600000

structure Tariff where
  bins : ℕ
  rates : Rates

namespace Tariff
variable (t : Tariff)

def fee (x y d : ℕ) : ℝ :=
  if t.bins = 0 ∨ x = y then 0 else
  if y < x then t.rates.evaluate x y d else -t.rates.evaluate y x d

def edge (v : Ray.V) (x y : ℕ) : ℝ :=
  Ray.skew v * t.fee x y (Ray.bin t.bins v)

theorem swap_edge (v : Ray.V) (x y : ℕ) : t.edge v.swap x y = -t.edge v x y := by
  rw [edge,edge,Ray.swap_skew,Ray.swap_bin,neg_mul]

theorem flip_edge (v : Ray.V) (x y : ℕ) : t.edge (Ray.flip v) x y = -t.edge v x y := by
  rw [edge,edge,Ray.flip_skew,Ray.flip_bin,neg_mul]

theorem edge_neg (v : Ray.V) (x y : ℕ) : t.edge (-v) x y = t.edge v x y := by simp [edge]

theorem edge_rev (v : Ray.V) (x y : ℕ) : t.edge v y x = -t.edge v x y := by
  unfold edge fee
  split_ifs <;> first | omega | ring

theorem edge_bound (h : t.rates.valid = true) (v : Ray.V) (x y : ℕ) :
    |t.edge v x y| ≤ 2000000 := by
  have hk (x y d : ℕ) : |t.rates.evaluate x y d| ≤ 2000000 := by
    have hb : (t.rates.get x y d:ℝ) ≤ 4000000 := by
      exact_mod_cast t.rates.bounded h x y d
    unfold Rates.evaluate
    rw [abs_le]
    constructor <;> linarith
  unfold edge
  rw [abs_mul]
  have hs : |Ray.skew v| ≤ 1 := by unfold Ray.skew sign;split_ifs <;> norm_num
  apply (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
  unfold fee
  rw [one_mul]
  split_ifs
  · norm_num
  · exact hk _ _ _
  · rw [abs_neg]; exact hk _ _ _

theorem edge_order {v : Ray.V} {x y : ℕ} (hxy : y ≤ x) (hp : t.bins ≠ 0) :
    t.edge v x y = if x = y then 0 else Ray.skew v * t.rates.evaluate x y (Ray.bin t.bins v) := by
  unfold edge fee
  split_ifs <;> first | omega | ring

def bound (p : Bool) (s : Box) (k l u a b : ℕ) : ℕ :=
  if t.bins == 0 then 2000000 else
  let same := p == s.polarity
  let q : Rates.Query := ⟨u,b,k,s.changes || same,s.changes || !same⟩
  t.rates.allow q l a (s.firstBin t.bins) (s.lastBin t.bins) s.changes

private theorem orient (p r : Bool) :
    sign p * sign r = if (p == r) then 1 else -1 := by
  cases p <;> cases r <;> norm_num [sign]

theorem estimate {s : Box} {v : Ray.V} (p : Bool) (k : ℕ) {x y l u a b : ℕ}
    (hs : s.Step v) (hxy : y ≤ x)
    (hl : l ≤ x) (hu : x ≤ u) (ha : a ≤ y) (hb : y ≤ b) :
    sign p * t.edge v x y ≤ (t.bound p s k l u a b:ℝ)-2000000+
      k*((u:ℝ)-x+((b:ℝ)-y)) := by
  have h₁ : (x:ℝ) ≤ u := by exact_mod_cast hu
  have h₂ : (y:ℝ) ≤ b := by exact_mod_cast hb
  have hh : 0 ≤ (k:ℝ)*((u:ℝ)-x+((b:ℝ)-y)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  by_cases h : t.bins = 0
  · simp [edge,fee,h,bound]
    exact hh
  let same := p == s.polarity
  let q : Rates.Query := ⟨u,b,k,s.changes || same,s.changes || !same⟩
  have he : t.bound p s k l u a b =
      t.rates.allow q l a (s.firstBin t.bins) (s.lastBin t.bins) s.changes := by
    simp only [bound,beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,ite_false]
    rfl
  rw [he, t.edge_order hxy h]
  by_cases hv : Ray.ordinary v
  · obtain ⟨hd,he'⟩ := hs.bins t.bins hv
    apply t.rates.price (q := q) hl hu ha hb hd he'
    split
    · next h => exact Or.inl ⟨mul_zero _,Or.inr h⟩
    rw [Ray.skew,ite_eq_left hv,← mul_assoc,orient]
    by_cases hc : s.changes = true
    · split
      · exact Or.inr (Or.inl ⟨by simp [q,hc],one_mul _⟩)
      · exact Or.inr (Or.inr ⟨by simp [q,hc],neg_one_mul _⟩)
    have hf := (hs.fixed (Bool.eq_false_iff.mpr hc)).2
    rw [hf]
    split
    · next hs' => exact Or.inr (Or.inl ⟨by simp [q,same,hs'],one_mul _⟩)
    · next hs' => exact Or.inr (Or.inr ⟨by simp [q,same,hs'],neg_one_mul _⟩)
  have hc : s.changes = true := by
    by_contra hn
    exact hv (hs.fixed (Bool.eq_false_iff.mpr hn)).1
  have hg : 2000000 ≤ t.rates.allow q l a (s.firstBin t.bins) (s.lastBin t.bins) s.changes :=
    by simp [Rates.allow,hc]
  have hg' := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at hg'
  simp only [Ray.skew,ite_eq_right hv,zero_mul,ite_self,mul_zero]
  linarith

def global (k n : ℕ) : ℕ :=
  if t.bins == 0 then 2000000 else
  t.rates.allow ⟨n,n,k,true,true⟩ 0 0 0 t.bins true

theorem all_edges (k n : ℕ) {v : Ray.V} {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    t.edge v x y ≤ (t.global k n:ℝ)-2000000+k*((n:ℝ)-x+((n:ℝ)-y)) := by
  have h₁ : (x:ℝ) ≤ n := by exact_mod_cast hx
  have h₂ : (y:ℝ) ≤ n := by exact_mod_cast hy
  have hh : 0 ≤ (k:ℝ)*((n:ℝ)-x+((n:ℝ)-y)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hg : 2000000 ≤ t.global k n := by
    unfold Tariff.global
    split
    · exact le_rfl
    simp [Rates.allow]
  have hg' := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at hg'
  by_cases h : t.bins = 0 ∨ x = y
  · simp only [edge,fee,ite_eq_left h,mul_zero]
    linarith
  by_cases hv : Ray.ordinary v
  · have hpos : 0 < max v.1.natAbs v.2.natAbs := by unfold Ray.ordinary at hv;omega
    have hd : Ray.bin t.bins v ≤ t.bins := by
      unfold Ray.bin
      apply le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (show
        min v.1.natAbs v.2.natAbs ≤ max v.1.natAbs v.2.natAbs by omega)))
      rw [Nat.mul_div_cancel _ hpos]
    simp only [Tariff.global,beq_eq_false_iff_ne.mpr (show t.bins ≠ 0 by omega),
      Bool.false_eq_true,ite_false]
    unfold edge fee
    rw [ite_eq_right h,Ray.skew,ite_eq_left hv]
    split
    · apply t.rates.price (q := ⟨n,n,k,true,true⟩) (Nat.zero_le _) hx (Nat.zero_le _) hy
        (Nat.zero_le _) hd
      unfold sign
      split
      · exact Or.inr (Or.inl ⟨rfl,one_mul _⟩)
      · exact Or.inr (Or.inr ⟨rfl,neg_one_mul _⟩)
    · rw [add_comm ((n:ℝ)-x)]
      apply t.rates.price (q := ⟨n,n,k,true,true⟩) (Nat.zero_le _) hy (Nat.zero_le _) hx
        (Nat.zero_le _) hd
      unfold sign
      split
      · exact Or.inr (Or.inr ⟨rfl,one_mul _⟩)
      · exact Or.inr (Or.inl ⟨rfl,by ring⟩)
  simp only [edge,Ray.skew,ite_eq_right hv,zero_mul]
  linarith

end Tariff
end
end GlobalOptimality.Cells
