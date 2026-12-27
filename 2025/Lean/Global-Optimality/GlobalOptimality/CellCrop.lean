import GlobalOptimality.CellBudget
import GlobalOptimality.RasterExact

/-! # Restricting a centre square using its footprint size -/
namespace GlobalOptimality.Cells
open MeshWords
noncomputable section
set_option maxHeartbeats 500000

def CountsAt (r : Raster) (a : Lattice) (n : ℕ) : Prop :=
  ∀ x y : ℕ, a = ((x:ℤ),(y:ℤ)) → r.value (x%r.m) (y%r.m) = n

theorem counted {r : Raster} (hr : r.Valid) {a : Lattice} (s : Finset Lattice)
    (hs : ∀ p, p ∈ s ↔ r.has a p) : CountsAt r a s.card := by
  intro x y he
  subst a
  exact le_antisymm (Raster.full_periodic hr _ _ s (fun p => (hs p).mpr))
    (Raster.periodic hr _ _ s (fun p => (hs p).mp))

namespace Box

def cap (s : Box) (r : Raster) (n : ℕ) : Bool :=
  upper r.m r.table s.x.lo s.x.hi s.y.lo s.y.hi n

def floorTest (s : Box) (r : Raster) (n : ℕ) : Bool :=
  r.lower s.x.lo s.x.hi s.y.lo s.y.hi n

variable {s t : Box} {a : Lattice} {n k : ℕ} {r : Raster}

theorem Holds.natural (h : s.Holds a) : a = ((a.1.toNat:ℤ),(a.2.toNat:ℤ)) := by
  rw [Int.toNat_of_nonneg h.1.zero,Int.toNat_of_nonneg h.2.zero]

theorem Holds.cap (h : s.Holds a) (hr : r.Valid) (hn : CountsAt r a n)
    (ht : s.cap r k = true) : n ≤ k := by
  rw [← hn _ _ h.natural]
  simp only [Holds,Span.Holds] at h
  exact Raster.cap hr (by omega) (by omega) (by omega) (by omega) ht

theorem Holds.floor (h : s.Holds a) (hr : r.Valid) (hn : CountsAt r a n)
    (ht : s.floorTest r k = true) : k ≤ n := by
  rw [← hn _ _ h.natural]
  simp only [Holds,Span.Holds] at h
  exact Raster.lower_sound hr (by omega) (by omega) (by omega) (by omega) ht

def cropTest (s : Box) (r : Raster) (k : ℕ) (t : Box) : Bool :=
  (decide (t.x.lo ≤ s.x.lo) || (Box.mk ⟨s.x.lo,t.x.lo-1⟩ s.y).cap r k) &&
  (decide (s.x.hi ≤ t.x.hi) || (Box.mk ⟨t.x.hi+1,s.x.hi⟩ s.y).cap r k) &&
  (decide (t.y.lo ≤ s.y.lo) || (Box.mk t.x ⟨s.y.lo,t.y.lo-1⟩).cap r k) &&
  (decide (s.y.hi ≤ t.y.hi) || (Box.mk t.x ⟨t.y.hi+1,s.y.hi⟩).cap r k)

theorem Holds.crop (h : s.Holds a) (hr : r.Valid) (hn : CountsAt r a n)
    (hk : k < n) (ht : s.cropTest r k t = true) : t.Holds a := by
  simp only [cropTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hl,hu⟩,hv⟩,hw⟩ := ht
  have hx : t.x.Holds a.1 := by
    obtain ⟨hx,hy⟩ := h
    unfold Span.Holds at hx ⊢
    constructor
    · by_contra! ha
      exact hk.not_ge (Holds.cap (s := ⟨⟨s.x.lo,t.x.lo-1⟩,s.y⟩)
        ⟨by simp only [Span.Holds];omega,hy⟩ hr hn (hl.resolve_left (by omega)))
    · by_contra! ha
      exact hk.not_ge (Holds.cap (s := ⟨⟨t.x.hi+1,s.x.hi⟩,s.y⟩)
        ⟨by simp only [Span.Holds];omega,hy⟩ hr hn (hu.resolve_left (by omega)))
  refine ⟨hx,?_⟩
  have hy := h.2
  unfold Span.Holds at hy ⊢
  constructor
  · by_contra! ha
    exact hk.not_ge (Holds.cap (s := ⟨t.x,⟨s.y.lo,t.y.lo-1⟩⟩)
      ⟨hx,by simp only [Span.Holds];omega⟩ hr hn (hv.resolve_left (by omega)))
  · by_contra! ha
    exact hk.not_ge (Holds.cap (s := ⟨t.x,⟨t.y.hi+1,s.y.hi⟩⟩)
      ⟨hx,by simp only [Span.Holds];omega⟩ hr hn (hw.resolve_left (by omega)))

end Box

structure Graded (j : Job) {p : Bool} (F : Triangle p j.L) (n : Counts) : Prop where
  mesh : j.mesh.Valid
  price : 0 < j.p
  a : CountsAt j.mesh F.a n.a
  b : CountsAt j.mesh F.b n.b
  c : CountsAt j.mesh F.c n.c

structure State where
  s : Frame
  v : Bounds
  M : ℕ
  credit : ℕ

def State.viable (t : State) (L : ℕ) := t.v.valid && t.s.viable L t.M

def State.impossible (t : State) (j : Job) (p : Bool) :=
  j.impossible p t.s t.v t.credit

structure State.Has (t : State) {j : Job} {p : Bool} (F : Triangle p j.L) (n : Counts) (C : ℝ) : Prop where
  frame : t.s.Contains F
  bounds : t.v.Has n
  max : F.x+F.y+F.z ≤ t.M
  credit : t.credit ≤ C

namespace State
variable {j : Job} {p : Bool} {F : Triangle p j.L} {n : Counts} {C : ℝ}
    {t : State}

theorem Has.viable (h : t.Has (j := j) F n C) : t.viable j.L = true := by
  simp only [State.viable,h.bounds.valid,h.frame.viable h.max,Bool.and_self]

theorem Has.possible (h : t.Has (j := j) F n C) (g : Graded j F n) (f : Fails j F n C)
    (ht : t.impossible j p = true) : False :=
  impossible_sound g.price h.frame h.bounds h.credit f ht

def change (t : State) (i : ℕ) (b : Box) (w : Span) : State :=
  if i == 0 then { t with s.a := b, v.x := w } else
  if i == 1 then { t with s.b := b, v.y := w } else
    { t with s.c := b, v.z := w }

def box (t : State) (i : ℕ) := if i == 0 then t.s.a else if i == 1 then t.s.b else t.s.c

def counts (t : State) (i : ℕ) := if i == 0 then t.v.x else if i == 1 then t.v.y else t.v.z

def cell (F : Triangle p j.L) (i : ℕ) := if i == 0 then F.a else if i == 1 then F.b else F.c

def value (n : Counts) (i : ℕ) := if i == 0 then n.a else if i == 1 then n.b else n.c

theorem Has.info (h : t.Has (j := j) F n C) (g : Graded j F n) (i : ℕ) :
    (t.box i).Holds (cell (j := j) F i) ∧
      CountsAt j.mesh (cell (j := j) F i) (value n i) ∧
      (t.counts i).lo ≤ value n i ∧ value n i ≤ (t.counts i).hi := by
  simp only [box,cell,value,counts]
  split
  · exact ⟨h.frame.a,g.a,h.bounds.a,h.bounds.a'⟩
  split
  · exact ⟨h.frame.b,g.b,h.bounds.b,h.bounds.b'⟩
  exact ⟨h.frame.c,g.c,h.bounds.c,h.bounds.c'⟩

theorem Has.change (h : t.Has (j := j) F n C) {i : ℕ} {b : Box} {w : Span}
    (hb : b.Holds (cell (j := j) F i)) (hl : w.lo ≤ value n i) (hu : value n i ≤ w.hi) :
    (t.change i b w).Has (j := j) F n C := by
  simp only [State.change,cell,value] at *
  have H := h.frame
  have G := h.bounds
  split_ifs at * with h₀ h₁
  · exact ⟨⟨hb,H.b,H.c,H.u,H.v,H.w⟩,⟨hl,hu,G.b,G.b',G.c,G.c'⟩,h.max,h.credit⟩
  · exact ⟨⟨H.a,hb,H.c,H.u,H.v,H.w⟩,⟨G.a,G.a',hl,hu,G.c,G.c'⟩,h.max,h.credit⟩
  · exact ⟨⟨H.a,H.b,hb,H.u,H.v,H.w⟩,⟨G.a,G.a',G.b,G.b',hl,hu⟩,h.max,h.credit⟩

end State
end
end GlobalOptimality.Cells
