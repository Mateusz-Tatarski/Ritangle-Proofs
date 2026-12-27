import GlobalOptimality.CellLength
import GlobalOptimality.CellRotation
import GlobalOptimality.NearCore

/-! # Keeping the three edges consistent with the three vertices -/
namespace GlobalOptimality.Cells
open Interior
noncomputable section
set_option maxHeartbeats 600000

abbrev Lattice := ℤ × ℤ

structure Triangle (p : Bool) (L : ℕ) where
  a : Lattice
  b : Lattice
  c : Lattice
  x : ℝ
  y : ℝ
  z : ℝ
  D : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  face : Near L x y z D α β γ
  ab : Box.Length (b-a) (L+z)
  ac : Box.Length (c-a) (L+y)
  bc : Box.Length (c-b) (L+x)
  dir : Alignment p L (b-a) (c-a) (x+y+z)

structure Frame where
  a : Box
  b : Box
  c : Box
  u : Box
  v : Box
  w : Box

namespace Frame

variable {p : Bool} {L : ℕ} {T : Triangle p L}

structure Contains (s : Frame) (T : Triangle p L) : Prop where
  a : s.a.Holds T.a
  b : s.b.Holds T.b
  c : s.c.Holds T.c
  u : s.u.Step (T.b-T.a)
  v : s.v.Step (T.c-T.a)
  w : s.w.Step (T.c-T.b)

def check (s : Frame) := s.a.check && s.b.check && s.c.check &&
  s.u.check && s.v.check && s.w.check

variable {s : Frame} {M : ℕ}

theorem Contains.valid (h : s.Contains T) : s.check = true := by
  simp [check,h.a.valid,h.b.valid,h.c.valid,h.u.valid,h.v.valid,h.w.valid]

theorem Contains.bounds (h : s.Contains T) :
    (s.w.surplus L:ℝ) ≤ T.x ∧ (s.v.surplus L:ℝ) ≤ T.y ∧ (s.u.surplus L:ℝ) ≤ T.z :=
  ⟨T.bc.surplus T.face.x₀ h.w,T.ac.surplus T.face.y₀ h.v,T.ab.surplus T.face.z₀ h.u⟩

def viable (s : Frame) (L M : ℕ) : Bool :=
  s.u.viable L (L+M) && s.v.viable L (L+M) && s.w.viable L (L+M) &&
  s.a.check && s.b.check && s.c.check &&
  decide (s.w.surplus L + s.v.surplus L + s.u.surplus L ≤ M)

theorem Contains.viable (h : s.Contains T) (hm : T.x+T.y+T.z ≤ M) :
    s.viable L M = true := by
  have h₁ := T.face.x₀
  have h₂ := T.face.y₀
  have h₃ := T.face.z₀
  simp only [Frame.viable,Bool.and_eq_true,decide_eq_true_eq]
  have hz : (L:ℝ)+T.z ≤ ↑(L+M) := by push_cast;linarith only [hm,h₁,h₂]
  have hy : (L:ℝ)+T.y ≤ ↑(L+M) := by push_cast;linarith only [hm,h₁,h₃]
  have hx : (L:ℝ)+T.x ≤ ↑(L+M) := by push_cast;linarith only [hm,h₂,h₃]
  have hb := (add_le_add (add_le_add h.bounds.1 h.bounds.2.1) h.bounds.2.2).trans hm
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,h.a.valid⟩,h.b.valid⟩,h.c.valid⟩,?_⟩
  · exact h.u.viable T.ab (le_add_of_nonneg_right h₃) hz
  · exact h.v.viable T.ac (le_add_of_nonneg_right h₂) hy
  · exact h.w.viable T.bc (le_add_of_nonneg_right h₁) hx
  · exact_mod_cast hb

def initDir (s : Frame) (L M l u : ℕ) : Frame :=
  { s with u := s.u.octant L (L+M) l u }

def align (s : Frame) (p : Bool) (L M R : ℕ) : Frame :=
  { s with v := s.u.project s.v p L M R }

theorem Contains.initDir (h : s.Contains T) (hm : T.x+T.y+T.z ≤ M) (l u : ℕ) :
    (s.initDir L M l u).Contains T :=
  ⟨h.a,h.b,h.c,h.u.octant (L := L) (U := L+M) T.ab (le_add_of_nonneg_right T.face.z₀)
    (by push_cast;linarith only [hm,T.face.x₀,T.face.y₀]) T.dir.flat T.dir.diagonal l u,h.v,h.w⟩

theorem Contains.align (h : s.Contains T) (hm : T.x+T.y+T.z ≤ M) (R : ℕ) :
    (s.align p L M R).Contains T :=
  ⟨h.a,h.b,h.c,h.u,T.dir.project (R := R) (by exact_mod_cast T.face.pos) hm h.u h.v,h.w⟩

/-- Intersect a displacement box with the difference of the vertex
boxes, with optional radial cuts. Then propagate it to both vertices. -/
def refine (a b f : Box) (L M d e u l t k : ℕ) : Box × Box × Box :=
  let g := f.cut (a.delta b)
  let j := if u == 0 then g else g.trim L (L+M-d-e) l u k t
  let b' := b.cut (a.forward j)
  (a.cut (b'.backward j),b',j)

private theorem refine_ok {a b f : Box} {x y : Lattice} {z : ℝ} {d e : ℕ}
    (ha : a.Holds x) (hb : b.Holds y) (hf : f.Step (y-x))
    (h : Box.Length (y-x) (L+z)) (hz : 0 ≤ z) (hu : z+d+e ≤ M)
    (u l t k : ℕ) :
    let r := refine a b f L M d e u l t k
    r.1.Holds x ∧ r.2.1.Holds y ∧ r.2.2.Step (y-x) := by
  let g := f.cut (a.delta b)
  let j := if u == 0 then g else g.trim L (L+M-d-e) l u k t
  have hg := hf.cut (ha.delta hb hf)
  have hj : j.Step (y-x) := by
    unfold j
    split
    · exact hg
    apply hg.trim h (by linarith)
    have hn : d+e ≤ M := by exact_mod_cast (show (d:ℝ)+e ≤ M by linarith)
    rw [Nat.sub_sub,Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hb' := hb.cut (ha.forward hj hb)
  exact ⟨ha.cut (hb'.backward hj ha),hb',hj⟩

def ab (s : Frame) (L M u l t k : ℕ) : Frame :=
  let r := refine s.a s.b s.u L M (s.w.surplus L) (s.v.surplus L) u l t k
  {s with a := r.1, b := r.2.1, u := r.2.2}

def ac (s : Frame) (L M u l t k : ℕ) : Frame :=
  let r := refine s.a s.c s.v L M (s.w.surplus L) (s.u.surplus L) u l t k
  {s with a := r.1, c := r.2.1, v := r.2.2}

def bc (s : Frame) (L M u l t k : ℕ) : Frame :=
  let r := refine s.b s.c s.w L M (s.v.surplus L) (s.u.surplus L) u l t k
  {s with b := r.1, c := r.2.1, w := r.2.2}

theorem Contains.ab (h : s.Contains T) (hm : T.x+T.y+T.z ≤ M) (u l t k : ℕ) :
    (s.ab L M u l t k).Contains T := by
  have h' := refine_ok (d := s.w.surplus L) (e := s.v.surplus L)
    h.a h.b h.u T.ab T.face.z₀ (M := M) (by linarith [h.bounds.1,h.bounds.2.1]) u l t k
  exact ⟨h'.1,h'.2.1,h.c,h'.2.2,h.v,h.w⟩

theorem Contains.ac (h : s.Contains T) (hm : T.x+T.y+T.z ≤ M) (u l t k : ℕ) :
    (s.ac L M u l t k).Contains T := by
  have h' := refine_ok (d := s.w.surplus L) (e := s.u.surplus L)
    h.a h.c h.v T.ac T.face.y₀ (M := M) (by linarith [h.bounds.1,h.bounds.2.2]) u l t k
  exact ⟨h'.1,h.b,h'.2.1,h.u,h'.2.2,h.w⟩

theorem Contains.bc (h : s.Contains T) (hm : T.x+T.y+T.z ≤ M) (u l t k : ℕ) :
    (s.bc L M u l t k).Contains T := by
  have h' := refine_ok (d := s.v.surplus L) (e := s.u.surplus L)
    h.b h.c h.w T.bc T.face.x₀ (M := M) (by linarith [h.bounds.2.1,h.bounds.2.2]) u l t k
  exact ⟨h.a,h'.1,h'.2.1,h.u,h.v,h'.2.2⟩

end Frame
end
end GlobalOptimality.Cells
