import Solution.Reduction
import Solution.Small
import Solution.Large

/-!
# Ritangle 2021, Stage 3

The maximum is 1610. The final theorem uses the definitions imported
from the unmodified Problem.lean.
-/
namespace Ritangle2021.Proof

def bounded (b : P) : Prop :=
  ∀ l : List Ball, (∀ a ∈ l, fit b a) → l.Pairwise sep → score l ≤ 1610

theorem radius_bound {b : P} {a : Ball} (ht : b.x+b.y+b.z ≤ 51)
    (hf : fit b a) : a.r ≤ 8 := by
  unfold fit at hf
  omega

theorem sorted_bound {u v w : ℕ} (hx : 0 < u) (hu : u ≤ v) (hv : v ≤ w)
    (ht : u+v+w ≤ 51) : bounded ⟨u,v,w⟩ := by
  intro l hf hs
  let b : P := ⟨u,v,51-u-v⟩
  have e : contained ⟨u,v,w⟩ b := by simp [contained,b]; omega
  have hf' (a : Ball) (h : a ∈ l) := extend_fit e (hf a h)
  have hz : b.y ≤ b.z := by simp only [b]; omega
  have hsum : b.x+b.y+b.z = 51 := by simp only [b]; omega
  have hr (a : Ball) (h : a ∈ l) := radius_bound ht (hf a h)
  by_cases h : ∃ a ∈ l, a.r = 8
  · obtain ⟨a,ha,h8⟩ := h
    exact large hu hz hsum hf' hr hs ha h8
  · refine small hx hu hz hsum hf' ?_ hs
    intro a ha
    have hn : a.r ≠ 8 := fun e => h ⟨a,ha,e⟩
    have := hr a ha
    omega

theorem transfer {b c : P} (f : Ball → Ball) (h : bounded c)
    (hr : ∀ a, (f a).r = a.r) (hf : ∀ a, fit b a → fit c (f a))
    (hd : ∀ a t, dist2 (f a).p (f t).p = dist2 a.p t.p) : bounded b := by
  intro l hl hs
  have he : score (l.map f) = score l := by simp [score, Function.comp_def,hr]
  rw [← he]
  apply h
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact hf a (hl a ha)
  · apply List.pairwise_map.mpr
    apply hs.imp
    intro a t hst
    simpa only [sep,hr,hd] using (show (a.r+t.r)^2 ≤ dist2 a.p t.p from hst)

theorem swap_xy {u v w : ℕ} (h : bounded ⟨v,u,w⟩) : bounded ⟨u,v,w⟩ := by
  apply transfer (fun a => ⟨⟨a.p.y,a.p.x,a.p.z⟩,a.r⟩) h (fun _ => rfl)
  · intro a ha
    simp only [fit] at *
    omega
  · intro a t
    simp only [dist2]
    ac_rfl

theorem swap_yz {u v w : ℕ} (h : bounded ⟨u,w,v⟩) : bounded ⟨u,v,w⟩ := by
  apply transfer (fun a => ⟨⟨a.p.x,a.p.z,a.p.y⟩,a.r⟩) h (fun _ => rfl)
  · intro a ha
    simp only [fit] at *
    omega
  · intro a t
    simp only [dist2]
    ac_rfl

theorem box_bound {b : P} (hx : 0 < b.x) (hy : 0 < b.y) (hz : 0 < b.z)
    (ht : b.x+b.y+b.z ≤ 51) : bounded b := by
  rcases b with ⟨u,v,w⟩
  simp only at hx hy hz ht
  rcases le_total u v with a|a
  · rcases le_total v w with b|b
    · exact sorted_bound hx a b ht
    apply swap_yz
    rcases le_total u w with c|c
    · exact sorted_bound hx c b (by omega)
    exact swap_xy (sorted_bound hz c a (by omega))
  · apply swap_xy
    rcases le_total u w with b|b
    · exact sorted_bound hy a b (by omega)
    apply swap_yz
    rcases le_total v w with c|c
    · exact sorted_bound hy c b (by omega)
    exact swap_xy (sorted_bound hz c a (by omega))

end Ritangle2021.Proof

namespace Ritangle2021
open Proof

theorem upper_bound (b : Box) (s : List Sphere) (h : Valid b s) :
    volume s ≤ 1610 := by
  obtain ⟨hb,ht,hf,hp⟩ := h
  rw [Fin.sum_univ_three] at ht
  have hs : (s.map readBall).Pairwise good :=
    List.pairwise_map.mpr (hp.imp fun g => (compatible_iff _ _).mp g)
  have hf' : ∀ a ∈ s.map readBall, fit (coords b) a := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact (fits_iff _ _).mp (hf u hu)
  obtain ⟨m,hm,hs',he⟩ := reduce (fun a ha =>
    ⟨(hf' a ha).1, radius_bound ht (hf' a ha)⟩) hs
  have ub := box_bound (b := coords b) (hb 0) (hb 1) (hb 2) ht m
    (fun a ha => hf' a (hm ha)) hs'
  simpa only [raw,volume,List.map_map,Function.comp_def,readBall] using he.trans ub

theorem finalQuestion : FinalQuestion winningBox 1610 winningSpheres :=
  ⟨feasible,attained,upper_bound⟩

end Ritangle2021
