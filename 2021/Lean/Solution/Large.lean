import Solution.GroupBound
import Solution.Case0
import Solution.Case1
import Solution.Case2
import Solution.Case3
import Solution.Case4

/-! # Reduction to the five possible placements of a radius-eight ball -/
namespace Ritangle2021.Proof

def flip (d k x : ℕ) := if k+k ≤ d then x else d-x

def reflect (b p : P) (t : Ball) : Ball :=
  ⟨⟨flip b.x p.x t.p.x,flip b.y p.y t.p.y,flip b.z p.z t.p.z⟩, t.r⟩

theorem flip_axis {d x y : ℕ} (k : ℕ) (hx : x ≤ d) (hy : y ≤ d) :
    Nat.dist (flip d k x) (flip d k y) = Nat.dist x y := by
  unfold flip Nat.dist
  split <;> omega

theorem reflect_sep {b : P} (p : P) {a t : Ball} (ha : fit b a) (ht : fit b t)
    (h : sep a t) : sep (reflect b p a) (reflect b p t) := by
  unfold fit at ha ht
  simp only [reflect, sep, dist2]
  rw [flip_axis _ (by omega) (by omega), flip_axis _ (by omega) (by omega),
    flip_axis _ (by omega) (by omega)]
  exact h

theorem reflect_fit {b : P} (p : P) {t : Ball} (ht : fit b t) :
    fit b (reflect b p t) := by
  simp only [fit,reflect,flip] at *
  split_ifs <;> omega

theorem group_cert {b : P} {a : Ball} (hu : b.x ≤ b.y) (hv : b.y ≤ b.z)
    (ht : b.x+b.y+b.z = 51) (hf : fit b a) (h8 : a.r = 8) :
    ∃ gs, checkGroups b (reflect b a.p a).p gs = true := by
  let c := (reflect b a.p a).p
  have flip_le (d k : ℕ) (h : k ≤ d) : 2 * flip d k k ≤ d := by
    unfold flip
    split <;> omega
  have hc : fit b ⟨c,8⟩ := by
    have h := reflect_fit a.p hf
    change fit b ⟨c,a.r⟩ at h
    rwa [h8] at h
  unfold fit at hf
  have hx : 2*c.x ≤ b.x := flip_le _ _ (by omega)
  have hy : 2*c.y ≤ b.y := flip_le _ _ (by omega)
  have hz : 2*c.z ≤ b.z := flip_le _ _ (by omega)
  change ∃ gs, checkGroups b c gs = true
  clear_value c
  rcases b with ⟨u,v,w⟩
  rcases c with ⟨x,y,z⟩
  simp only [fit] at hc
  simp only at hu hv ht hx hy hz
  have ex : x = 8 := by omega
  have ey : y = 8 := by omega
  subst x y
  have cases : (u=16 ∧ v=16 ∧ w=19 ∧ z=8) ∨ (u=16 ∧ v=16 ∧ w=19 ∧ z=9) ∨
      (u=16 ∧ v=17 ∧ w=18 ∧ z=8) ∨ (u=16 ∧ v=17 ∧ w=18 ∧ z=9) ∨
      (u=17 ∧ v=17 ∧ w=17 ∧ z=8) := by omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨_,groups0_ok⟩
  · exact ⟨_,groups1_ok⟩
  · exact ⟨_,groups2_ok⟩
  · exact ⟨_,groups3_ok⟩
  · exact ⟨_,groups4_ok⟩

theorem large {b : P} (hu : b.x ≤ b.y) (hv : b.y ≤ b.z)
    (ht : b.x+b.y+b.z = 51) {l : List Ball} (hf : ∀ a ∈ l, fit b a)
    (hr : ∀ a ∈ l, a.r ≤ 8) (hs : l.Pairwise sep) {a : Ball} (ha : a ∈ l) (h8 : a.r = 8) :
    score l ≤ 1610 := by
  obtain ⟨gs,hg⟩ := group_cert hu hv ht (hf a ha) h8
  have hp := List.perm_cons_erase ha
  obtain ⟨hast,hst⟩ := List.pairwise_cons.mp ((hp.pairwise_iff sep_symm).mp hs)
  let m := (l.erase a).map (reflect b a.p)
  have fit' (t : Ball) (h : t ∈ l.erase a) := hf t (List.mem_of_mem_erase h)
  have hfm : ∀ t ∈ m, fit b t := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact reflect_fit _ (fit' s hs)
  have hrm : ∀ t ∈ m, t.r ≤ 8 := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact hr s (List.mem_of_mem_erase hs)
  have hem : ∀ t ∈ m, sep t ⟨(reflect b a.p a).p,8⟩ := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    rw [← h8]
    exact reflect_sep a.p (fit' s hs) (hf a ha) (sep_symm (hast s hs))
  have hsm : m.Pairwise sep :=
    List.pairwise_map.mpr (hst.imp_of_mem fun h k e => reflect_sep _ (fit' _ h) (fit' _ k) e)
  have hb := group_bound hg hfm hrm hem hsm
  have he : score l = value a.r + score m := by
    simpa only [score, m, List.map_map, Function.comp_def, reflect, List.map_cons, List.sum_cons]
      using (hp.map (fun t : Ball => value t.r)).sum_eq
  rw [he,h8]
  exact Nat.add_le_add_left hb _

end Ritangle2021.Proof
