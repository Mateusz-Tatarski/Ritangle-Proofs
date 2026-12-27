import GlobalOptimality.Discrepancy

/-! # Batched translated-disc checks

The same squared column offset serves a whole radius profile. Within
a column the count may be retained until the next ordinate is reached.
The checker works for arbitrary threshold lists. -/

namespace GlobalOptimality.MeshCount

/-- A row bound and a threshold up to which it remains valid. -/
def rowStep (m j q : ℕ) : ℕ × ℕ :=
  if q == 0 then (0,0) else
  let h := Nat.sqrt (q-1)
  let a := (j+1+h)/m
  let b := (h-j)/m
  (a+1+b, min (m*(a+1)-(j+1)) (m*(b+1)+j) ^ 2)

theorem rowStep_sound {m j q t : ℕ} (hm : 0 < m)
    (ht : t ≤ (rowStep m j q).2) :
    rowCount m j t ≤ (rowStep m j q).1 := by
  unfold rowStep at ht ⊢
  by_cases hq : (q == 0) = true
  · rw [ite_eq_left hq] at ht ⊢
    have h : t = 0 := Nat.eq_zero_of_le_zero ht
    simp [rowCount,h]
  · rw [ite_eq_right hq] at ht ⊢
    by_cases he : t = 0
    · simp [rowCount,he]
    rw [rowCount, ite_eq_right (by simpa using he)]
    dsimp only at ht ⊢
    let h := (q-1).sqrt
    let a := (j+1+h)/m
    let b := (h-j)/m
    let l := min (m*(a+1)-(j+1)) (m*(b+1)+j)
    have ht' : (t-1).sqrt < l :=
      Nat.sqrt_lt'.mpr (by change t ≤ l^2 at ht; omega)
    have ha : (j+1+(t-1).sqrt)/m ≤ a := by
      rw [Nat.div_le_iff_le_mul hm]
      have h1 := ht'.trans_le (min_le_left _ _)
      change (t-1).sqrt < m*(a+1)-(j+1) at h1
      rw [mul_add, mul_one, mul_comm m a] at h1
      omega
    have hb : ((t-1).sqrt-j)/m ≤ b := by
      rw [Nat.div_le_iff_le_mul hm]
      have h1 := ht'.trans_le (min_le_right _ _)
      change (t-1).sqrt < m*(b+1)+j at h1
      rw [mul_add, mul_one, mul_comm m b] at h1
      omega
    change (j+1+(t-1).sqrt)/m + 1 + ((t-1).sqrt-j)/m ≤ a+1+b
    omega

theorem rowStep_valid {m j q : ℕ} (hm : 0 < m) :
    q ≤ (rowStep m j q).2 := by
  unfold rowStep
  split
  · simp_all
  · rename_i he
    have hq : q ≠ 0 := by simpa using he
    dsimp only
    let h := (q-1).sqrt
    let a := (j+1+h)/m
    let b := (h-j)/m
    have ha : j+1+h < m*(a+1) := Nat.lt_mul_div_succ _ hm
    have hb : h-j < m*(b+1) := Nat.lt_mul_div_succ _ hm
    have h1 : q-1 < (min (m*(a+1)-(j+1)) (m*(b+1)+j))^2 :=
      Nat.sqrt_lt'.mp (by change h < _; omega)
    change q ≤ (min (m*(a+1)-(j+1)) (m*(b+1)+j))^2
    omega

/-- For a fixed offset a, build a vector of row bounds in the same order
as the squared-radius thresholds. -/
def rowVector (m j a : ℕ) : ℕ × ℕ → List ℕ → List ℕ
  | _, [] => []
  | state, q::qs =>
    let next := if q-a ≤ state.2 then state else rowStep m j (q-a)
    next.1 :: rowVector m j a next qs

theorem rowVector_sound {m j a : ℕ} (hm : 0 < m)
    (qs : List ℕ) (state : ℕ × ℕ)
    (hstate : ∀ t ≤ state.2, rowCount m j t ≤ state.1)
    (i : ℕ) (hi : i < qs.length) :
    rowCount m j (qs[i]-a) ≤ (rowVector m j a state qs).getD i 0 := by
  induction qs generalizing state i with
  | nil => simp at hi
  | cons q qs ih =>
    let next := if q-a ≤ state.2 then state else rowStep m j (q-a)
    have hn : ∀ t ≤ next.2, rowCount m j t ≤ next.1 := by
      unfold next
      split
      · exact hstate
      · exact fun _ h => rowStep_sound hm h
    rw [rowVector]
    cases i with
    | zero =>
      apply hn
      unfold next
      split
      · assumption
      · exact rowStep_valid hm
    | succ i =>
      exact ih next hn i (by simpa using hi)

def addVector : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: addVector xs ys

theorem addVector_getD (xs ys : List ℕ) (i : ℕ) :
    (addVector xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [addVector]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addVector]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

def batchColumns (m B i j : ℕ) (qs : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => addVector (batchColumns m B i j qs k)
      (rowVector m j (offset m B i k ^ 2) (0,0) qs)

theorem batchColumns_sound {m B i j : ℕ} (hm : 0 < m)
    (qs : List ℕ) (k p : ℕ) (hp : p < qs.length) :
    sumColumns m B i j qs[p] k ≤ (batchColumns m B i j qs k).getD p 0 := by
  induction k with
  | zero => simp [sumColumns]
  | succ k ih =>
    rw [sumColumns, batchColumns, addVector_getD]
    exact Nat.add_le_add ih (rowVector_sound hm qs (0,0) (by simp [rowCount]) p hp)

def within : List ℕ → List ℕ → Bool
  | [], [] => true
  | x::xs, y::ys => decide (x ≤ y) && within xs ys
  | _, _ => false

theorem within_sound {xs ys : List ℕ} (h : within xs ys = true) (i : ℕ) :
    xs.getD i 0 ≤ ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [within] at h
    | cons y ys =>
      simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i

def batchCheck (m B : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  let qs := rows.map Prod.fst
  let caps := rows.map Prod.snd
  (List.range ((m+1)/2)).all fun i =>
    (List.range (i+1)).all fun j =>
      within (batchColumns m B i j qs (2*B+1)) caps

theorem batchCheck_sound {m B : ℕ} (hm : 0 < m) {rows : List (ℕ × ℕ)}
    (h : batchCheck m B rows = true) {q n : ℕ} (hqn : (q,n) ∈ rows) :
    check m B q n = true := by
  obtain ⟨p,hp,he⟩ := List.mem_iff_getElem.mp hqn
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  have hb := List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj
  have hv := within_sound hb p
  have hp' : p < (rows.map Prod.fst).length := by simpa using hp
  have hs := batchColumns_sound (i := i) (j := j) (B := B) hm (rows.map Prod.fst)
    (2*B+1) p hp'
  rw [List.getElem_map, he] at hs
  have hp'' : p < (rows.map Prod.snd).length := by simpa using hp
  have he' : (rows.map Prod.snd).getD p 0 = n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp'', Option.getD_some,
      List.getElem_map, he]
  rw [he'] at hv
  exact hs.trans hv


def discrepancyRows (m gamma stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | low, [] => decide (stop ≤ low)
  | low, (d,n) :: rows =>
    decide (1000000 * m^2 * n ≤ 3141592 * low + 1000 * gamma * m * low.sqrt) &&
      discrepancyRows m gamma stop d rows

def batchedDiscrepancy (m B gamma stop low : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  discrepancyRows m gamma stop low rows && batchCheck m B rows

theorem batchedDiscrepancy_sound {m B gamma stop low : ℕ} {rows : List (ℕ × ℕ)}
    (hm : 0 < m) (hc : batchedDiscrepancy m B gamma stop low rows = true)
    {R : ℝ} (hR : 0 ≤ R) (hB : R ≤ B)
    (hlo : low ≤ (m : ℝ)^2 * R^2) (hhi : (m : ℝ)^2 * R^2 < stop) :
    SiteCap R (3.141592 * R^2 + (gamma : ℝ)/1000 * R) := by
  apply discrepancy_sound (rows := rows) hm _ hR hB hlo hhi
  simp only [batchedDiscrepancy, Bool.and_eq_true] at hc
  obtain ⟨hr,hb⟩ := hc
  have hx : ∀ qn ∈ rows, check m B qn.1 qn.2 = true :=
    fun _ h => batchCheck_sound hm hb h
  clear hb hlo hhi
  induction rows generalizing low with
  | nil => exact hr
  | cons a rows ih =>
    obtain ⟨d,n⟩ := a
    simp only [discrepancyRows, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [discrepancyCheck, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hr.1, hx (d,n) (by simp)⟩, ih hr.2 (fun _ h => hx _ (List.mem_cons_of_mem _ h))⟩

end GlobalOptimality.MeshCount
