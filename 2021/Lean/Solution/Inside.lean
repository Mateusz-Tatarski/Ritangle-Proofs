import Solution.PointBound
import Solution.Weights
import Solution.Tangent

/-! # Bounds for all children of one ball -/
namespace Ritangle2021.Proof

def translate (a t : Ball) : Ball :=
  ⟨⟨t.p.x+a.r-a.p.x,t.p.y+a.r-a.p.y,t.p.z+a.r-a.p.z⟩,t.r⟩

theorem translate_fit {a t : Ball} (ht : child a t) :
    fit (diag (2*a.r)) (translate a t) := by
  have hc := coord_le ht.2.2.2
  unfold Nat.dist at hc
  simp only [child, fit, translate, diag] at *
  omega

theorem translate_dist {a t u : Ball} (ht : child a t) (hu : child a u) :
    dist2 (translate a t).p (translate a u).p = dist2 t.p u.p := by
  have hx := coord_le ht.2.2.2
  have hy := coord_le hu.2.2.2
  have eq {v x y : ℕ} (h : Nat.dist v x ≤ a.r-t.r) (k : Nat.dist v y ≤ a.r-u.r) :
      Nat.dist (x+a.r-v) (y+a.r-v) = Nat.dist x y := by unfold Nat.dist at *; omega
  simp only [translate, dist2, eq hx.1 hy.1, eq hx.2.1 hy.2.1, eq hx.2.2 hy.2.2]

theorem translate_needed {a t : Ball} (ht : child a t) :
    needed a.r (translate a t) = true := by
  have hx := coord_le ht.2.2.2
  have eq {v x : ℕ} (h : Nat.dist v x ≤ a.r-t.r) :
      Nat.dist (x+a.r-v) a.r = Nat.dist v x := by unfold Nat.dist at *; omega
  unfold needed
  rw [Bool.or_eq_true]
  right
  apply decide_eq_true
  simp only [translate, dist2, diag, eq hx.1, eq hx.2.1, eq hx.2.2]
  exact ht.2.2.2

theorem smaller {a : Ball} {l : List Ball} (hr : 0 < a.r) (h8 : a.r ≤ 8)
    (hc : ∀ t ∈ l, child a t) (hs : l.Pairwise sep) (hl : ∀ t ∈ l, t.r ≤ a.r-2) :
    a.r^3 + score l ≤ value a.r := by
  let m := l.map (translate a)
  have hm : score m = score l := by simp [m,score,translate,Function.comp_def]
  rw [← hm]
  have hf : ∀ t ∈ m, fit (diag (2*a.r)) t := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact translate_fit (hc u hu)
  have hcap : ∀ t ∈ m, t.r ≤ a.r-2 := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hn : ∀ t ∈ m, needed a.r t = true := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact translate_needed (hc u hu)
  have hsep : m.Pairwise sep := by
    apply List.pairwise_map.mpr
    apply hs.imp_of_mem
    intro t u ht hu he
    unfold sep
    rw [translate_dist (hc t ht) (hc u hu)]
    exact he
  by_cases h2 : a.r ≤ 2
  · have e : m = [] := by
      by_contra h
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil m h
      have := hcap t ht
      have := (hf t ht).1
      omega
    rw [e]
    interval_cases a.r <;> decide
  have h3 : 3 ≤ a.r := by omega
  interval_cases a.r
  · have h := field_bound inner3_ok (by decide) hf hcap hn hsep
    exact Nat.add_le_add_left h _
  · have h := field_bound inner4_ok (by decide) hf hcap hn hsep
    exact Nat.add_le_add_left h _
  · have h := field_bound inner5_ok (by decide) hf hcap hn hsep
    exact Nat.add_le_add_left h _
  · have h := field_bound inner6_ok (by decide) hf hcap hn hsep
    exact Nat.add_le_add_left h _
  · have h := field_bound inner7_ok (by decide) hf hcap hn hsep
    exact Nat.add_le_add_left h _
  · have h := field_bound inner8_ok (by decide) hf hcap hn hsep
    exact Nat.add_le_add_left h _

theorem inside {a : Ball} {l : List Ball} (hr : 0 < a.r) (h8 : a.r ≤ 8)
    (hc : ∀ t ∈ l, child a t) (hs : l.Pairwise sep) :
    a.r^3 + score l ≤ value a.r := by
  by_cases h : ∃ t ∈ l, t.r = a.r-1
  · obtain ⟨t,ht,he⟩ := h
    have hp := List.perm_cons_erase ht
    have hb := big_child (hc t ht) he
      (fun u hu => hc u (List.mem_of_mem_erase hu)) ((hp.pairwise_iff sep_symm).mp hs)
    have h2 : 2 ≤ a.r := by have := (hc t ht).1; omega
    have recu : a.r^3 + (value (a.r-1)+1) = value a.r := by interval_cases a.r <;> decide
    have pe : score l = value t.r + score (l.erase t) := by
      simpa only [score,List.map_cons,List.sum_cons] using (hp.map (fun u : Ball => value u.r)).sum_eq
    rw [pe, he]
    omega
  · refine smaller hr h8 hc hs ?_
    intro t ht
    have := (hc t ht).2.1
    have hn : t.r ≠ a.r-1 := fun e => h ⟨t,ht,e⟩
    omega

end Ritangle2021.Proof
