import GlobalOptimality.ArcPrefix
import GlobalOptimality.ArcTable

/-! # Exact interval weights for the packed arc recurrence -/
namespace GlobalOptimality.MovingArc.PackedTicks
open MeshWords
noncomputable section
set_option maxHeartbeats 750000

private theorem short_test (b : Band) (i q Q : ℕ) (x y l h : ℤ) {p : TickInterval}
    (h₀ : testInterval b i q Q x y l h = some p) : p.2 < 700 := by
  have hel : b.ell ≤ 12 := by cases b <;> decide
  have hs : b.slackMicro ≤ 120000 := by cases b <;> decide
  let Z := ceilDiv ((256*y-l).toNat*10^12) (256*q)
  let z := (256*y-h).toNat*10^12/(256*Q)
  let t := min (x*q) (x*Q) + (i*z/256:ℕ)
  let T := max (x*q) (x*Q) + ceilDiv ((i+1)*Z) 256
  let d := max t.natAbs T.natAbs + 708000
  let u := Z + ceilDiv (d*d) (2*b.A*10^6)
  have hh : Nat.sqrt (u*(6030000-u)) < 4000000 := by
    rw [Nat.sqrt_lt]
    rcases le_total u 6030000 with h|h
    · rw [Nat.mul_sub]
      have hk : u*6030000 ≤ u*u+3015000*3015000 := by
        nlinarith [sq_nonneg ((u:ℤ)-3015000)]
      omega
    rw [Nat.sub_eq_zero_of_le h,mul_zero]
    decide
  simp only [testInterval] at h₀
  split_ifs at h₀ with ha hb hc
  obtain rfl := Option.some.inj h₀
  change (T + ↑(Nat.sqrt (u*(6030000-u))+1+b.slackMicro) + 17500000).toNat/50000 < 700
  change ¬b.ell*10^6 ≤ max t.natAbs T.natAbs + 708000 at hb
  omega

theorem tests_short (b : Band) (i j : ℕ) :
    ∀ p ∈ tests b i j, p.2 < 700 := by
  intro p h
  obtain ⟨a,_,he⟩ := List.mem_filterMap.mp h
  unfold candidateInterval at he
  exact short_test _ _ _ _ _ _ _ _ he

theorem tests_size (b : Band) (i j : ℕ) :
    (tests b i j).length ≤ 54 := by
  rw [tests]
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem units_add (a b : ℕ) : units (a+b) = unit a * units b + units a := by
  induction b with
  | zero => simp [units_eq]
  | succ b ih =>
    have he (n : ℕ) : units (n+1) = unit n + units n := by
      rw [units_eq,units_eq,succ,unit_eq,mul_one]
    rw [← add_assoc,he,he,ih,unit_eq,unit_eq,unit_eq,mul_add 10,pow_add]
    ring

theorem encode_eq {a : TickInterval} (h : a.2 < 700) :
    encode a = pack (fun i => if a.1 ≤ i ∧ i ≤ a.2 then 1 else 0) := by
  unfold encode
  by_cases he : a.1 ≤ a.2+1
  · have hh := units_add a.1 (a.2+1-a.1)
    rw [Nat.add_sub_of_le he] at hh
    rw [show unit a.1*units (a.2+1-a.1) = units (a.2+1)-units a.1 by omega]
    have hu (n : ℕ) : units n = rep 10 n := by rw [units_eq,rep_eq (by decide : 0 < 10)]
    rw [hu,hu,band (n := 700) (by decide : 0 < 10) he h]
    apply MeshWords.ext
    intro i _
    split_ifs <;> omega
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),units_eq,empty,mul_zero,← zero 10 700]
  apply MeshWords.ext
  intro i _
  rw [ite_eq_right (by omega)]
  exact (zero ..).symm

theorem weights_eq (xs : List TickInterval) (h : ∀ p ∈ xs, p.2 < 700) :
    weights xs = pack (weight xs) := by
  have he (k : ℕ) :
      xs.foldl (fun s a => s+encode a) k = k + pack (weight xs) := by
    induction xs generalizing k with
    | nil =>
      rw [List.foldl_nil]
      have he : weight [] = fun _ => 0 := by funext i; simp [weight]
      rw [he,pack,zero,add_zero]
    | cons a xs ih =>
      rw [List.foldl_cons,ih (by simpa using (List.forall_mem_cons.mp h).2),add_assoc]
      rw [encode_eq (h _ List.mem_cons_self)]
      have hw : weight (a::xs) =
          fun i => (if a.1 ≤ i ∧ i ≤ a.2 then 1 else 0) + weight xs i := by
        funext i
        simp [weight,List.countP_cons,add_comm]
      rw [hw,pack,pack,pack,plus]
  rw [weights]
  simpa only [zero_add] using he 0

end
end GlobalOptimality.MovingArc.PackedTicks
