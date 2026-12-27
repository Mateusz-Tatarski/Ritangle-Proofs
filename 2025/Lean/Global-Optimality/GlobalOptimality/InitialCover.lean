import GlobalOptimality.InitialCapData
import GlobalOptimality.InitialOuter
import GlobalOptimality.Packed75

/-! # Exhaustion of the two fixed lists of intervals -/

namespace GlobalOptimality.Initial
noncomputable section

private def chain {α : Type} (l u : α → ℕ) (last : ℕ) : ℕ → List α → Bool
  | z, [] => decide (last ≤ z)
  | z, a::as => decide (l a ≤ z) && chain l u last (u a) as

private theorem cover {α : Type} {l u : α → ℕ} {last z : ℕ} {as : List α} {x : ℝ}
    (h : chain l u last z as = true) (hl : (z:ℝ) ≤ x) (hu : x < last) :
    ∃ a ∈ as, (l a:ℝ) ≤ x ∧ x < u a := by
  induction as generalizing z with
  | nil =>
    simp only [chain,decide_eq_true_eq] at h
    exact (hu.not_ge ((Nat.cast_le.mpr h).trans hl)).elim
  | cons a as ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hx : x < u a
    · exact ⟨a,List.mem_cons_self, (Nat.cast_le.mpr h.1).trans hl,hx⟩
    obtain ⟨i,hi,hii⟩ := ih h.2 (le_of_not_gt hx)
    exact ⟨i,List.mem_cons_of_mem _ hi,hii⟩

theorem small_cover {x : ℝ} (hl : 0 < x) (hu : x < 3.8) :
    ∃ a ∈ smalls, (a.low:ℝ) ≤ 1000*x ∧ 1000*x < a.high :=
  cover (l := Small.low) (u := Small.high) (z := 0) (last := 3800)
    (by decide +kernel) (by norm_num; linarith) (by norm_num; linarith)

theorem outer_cover {x : ℝ} (hl : 10 ≤ x) (hu : x < 75) :
    ∃ a ∈ outside, (a.start:ℝ) ≤ x^2 ∧ x^2 < a.stop :=
  cover (l := Outer.start) (u := Outer.stop) (z := 100) (last := 5625)
    (by decide +kernel) (by norm_num; nlinarith) (by norm_num; nlinarith)

/-- At the last endpoint the radius-75 mesh gives 17711.955. Integrality
of the count puts it below the last preliminary envelope, 17711.455. -/
theorem outer_cap {x : ℝ} (hl : 10 ≤ x) (hu : x ≤ 75) :
    ∃ o ∈ outside, (o.start:ℝ) ≤ x^2 ∧ x^2 ≤ o.stop ∧
      SiteCap x (major (o.extra/1000000) x) := by
  rcases hu.eq_or_lt with rfl|h
  · refine ⟨⟨5535,5625,40000000⟩,by decide +kernel,by norm_num,by norm_num,?_⟩
    intro c
    have h := MeshCount.Packed.bound_75_76 (R := 75) le_rfl (by norm_num) c
    have hn : (discSiteFinset c 75).card < 17712 := by
      exact_mod_cast (show ((discSiteFinset c 75).card : ℝ) < 17712 by linarith)
    have hn' : ((discSiteFinset c 75).card : ℝ) ≤ 17711 :=
      by exact_mod_cast (show (discSiteFinset c 75).card ≤ 17711 by omega)
    exact hn'.trans (by norm_num [major])
  obtain ⟨o,ho,h₁,h₂⟩ := outer_cover hl h
  exact ⟨o,ho,h₁,h₂.le,outside_valid o ho x (by linarith) h₁ h₂⟩

def totalCap (x : ℝ) := min (9+1.023*3.141592*x^2) (44+3.141592*x^2)

theorem total_bound {x : ℝ} (hl : 14 ≤ x) (hu : x ≤ 75) : SiteCap x (totalCap x) := by
  obtain ⟨a,ha,hl',_,hcap⟩ := outer_cap (by linarith) hu
  have h : outside.all (fun a => decide (a.extra ≤ 44000000 ∧ 1000*a.extra ≤ 9000000000+23*3141592*a.start)) = true := by
    decide +kernel
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp h a ha)
  have h₁' : (a.extra:ℝ) ≤ 44000000 := by exact_mod_cast h₁
  have h₂' : 1000*(a.extra:ℝ) ≤ 9000000000+23*3141592*a.start := by exact_mod_cast h₂
  apply hcap.mono le_rfl
  unfold totalCap major
  apply le_min <;> linarith

end
end GlobalOptimality.Initial
