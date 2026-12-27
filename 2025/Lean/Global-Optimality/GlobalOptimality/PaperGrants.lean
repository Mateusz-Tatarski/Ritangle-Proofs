import GlobalOptimality.GrantMesh

/-! # Grants for the two kinds of comparison row

The ordinary rows use the original closed disc. The weighted rows use
the upper radius on a closed square of the centre mesh. -/

namespace GlobalOptimality.FinalDensity
open Finset
noncomputable section

def discGrants (A : Arrangement) {r : ℝ} (hr : 0 < r) : Grants A r where
  pos := hr
  sites d := if d.size = r then discSiteFinset d.position r else ∅
  radius := by
    intro d h
    by_contra hn
    simp [hn] at h
  outer := by
    intro d z hz
    split at hz
    · rw [dist_comm]
      exact (mem_discSiteFinset.mp hz).trans (by linarith)
    · simp at hz
  covers := by
    intro d hd
    rw [if_pos hd]

/-- The centre mesh data are independent of the chosen periodic covering. -/
inductive GrantRule (r : ℝ) where
  | ordinary
  | weighted (m : ℕ) (u : ℝ) (hm : 0 < m) (hu : r ≤ u)
      (width : u+Real.sqrt 2/m ≤ 1.02*r)

def GrantRule.grants {r : ℝ} (rule : GrantRule r) (A : Arrangement) (hr : 0 < r) :
    Grants A r :=
  match rule with
  | .ordinary => discGrants A hr
  | .weighted _ _ hm hu width => meshGrants A hr hm hu width

def GrantRule.cap {r : ℝ} (rule : GrantRule r) (n : ℝ) : Prop :=
  match rule with
  | .ordinary => SiteCap r n
  | .weighted m u _ _ _ => ∀ c : ℂ, ((boxGrant m u c).card : ℝ) ≤ n

theorem GrantRule.count {r n : ℝ} (rule : GrantRule r) (h : rule.cap n)
    (A : Arrangement) (hr : 0 < r) (d : DiscAddress A) (hd : d.size = r) :
    ((rule.grants A hr).sites d).card ≤ n := by
  cases rule with
  | ordinary => simpa [grants,discGrants,hd] using h d.position
  | weighted m u hm hu width => simpa [grants,meshGrants,hd] using h d.position

end
end GlobalOptimality.FinalDensity
