import GlobalOptimality.CellShift
import GlobalOptimality.CellRanges
import GlobalOptimality.CellProjection

/-! # From physical coordinates to the mesh-scale near triangle -/

namespace GlobalOptimality.Cells
open Interior Real
noncomputable section
set_option maxHeartbeats 1000000

def diff (j : Job) (A B : Pt) := (j.factor:ℝ)*sqdist A B-j.L

structure View (j : Job) (t : Plot) (D a b c : ℝ) : Prop where
  turn : sign t.p * Peak.area t.A t.B t.C = D
  near : Near j.L (diff j t.B t.C) (diff j t.A t.C) (diff j t.A t.B) (j.factor*D)
    (a/π) (b/π) (c/π)

variable {j : Job} {t : Plot} {n : Counts} {D a b c r : ℝ}

theorem View.change (h : View j t D a b c) (Q : Chart j.mesh) :
    View j (Q.plot t) D a b c := by
  constructor
  · exact (Q.orient ..).trans h.turn
  simp only [Chart.plot,diff,Q.distance]
  exact h.near

def scaled (j : Job) (A : Pt) : ℂ := ⟨j.mesh.m*A.1,j.mesh.m*A.2⟩

theorem scaled_dist (j : Job) (A B : Pt) :
    (j.L:ℝ)+diff j A B = 1024*dist (scaled j A) (scaled j B)^2 := by
  simp only [diff,sqdist,dist_sq_coordinates,scaled,Job.factor]
  push_cast
  ring

theorem View.area (h : View j t D a b c) :
    j.factor*D = 1024*sign t.p*SupportedPacking.turn (scaled j t.A) (scaled j t.B) (scaled j t.C) := by
  rw [← h.turn]
  simp only [SupportedPacking.turn,SupportedPacking.det,scaled,Complex.sub_re,Complex.sub_im,
    Peak.area,Job.factor]
  push_cast
  ring

namespace Survey

variable (s : Survey j t n)

def Flat := 0 ≤ (s.v-s.u).2 ∧ (s.v-s.u).2 ≤ (s.v-s.u).1

def triangle (h : View j t D a b c) (hf : s.Flat) : Triangle t.p j.L where
  a := s.u
  b := s.v
  c := s.w
  x := diff j t.B t.C
  y := diff j t.A t.C
  z := diff j t.A t.B
  D := j.factor*D
  α := a/π
  β := b/π
  γ := c/π
  face := h.near
  ab := by
    rw [scaled_dist]
    exact Placed.edge (A := scaled j t.A) (B := scaled j t.B) s.a.pos s.b.pos
  ac := by
    rw [scaled_dist]
    exact Placed.edge (A := scaled j t.A) (B := scaled j t.C) s.a.pos s.c.pos
  bc := by
    rw [scaled_dist]
    exact Placed.edge (A := scaled j t.B) (B := scaled j t.C) s.b.pos s.c.pos
  dir := projected h.near (A := scaled j t.A) (B := scaled j t.B) (C := scaled j t.C)
    s.a.pos s.b.pos s.c.pos (scaled_dist ..) (scaled_dist ..) (scaled_dist ..) h.area hf.1 hf.2

theorem on_grid (h : View j t D a b c) (hf : s.Flat) :
    t.On j.mesh (s.triangle h hf) :=
  ⟨s.a.pos,s.b.pos,s.c.pos,s.a.foot,s.b.foot,s.c.foot⟩

theorem graded (h : View j t D a b c) (hf : s.Flat) (hp : 0 < j.p) :
    Graded j (s.triangle h hf) n :=
  ⟨s.valid,hp,s.a.size ▸ counted s.valid t.a s.a.foot,
    s.b.size ▸ counted s.valid t.b s.b.foot,s.c.size ▸ counted s.valid t.c s.c.foot⟩

theorem amount (h : View j t D a b c) (hf : s.Flat) :
    charge j (s.triangle h hf) n = invoice j n s.direction (a/π) (b/π) (c/π) := rfl

end Survey

variable {w : Line} (hw : w.Good r)
include hw

theorem View.small (h : View w.j t D a b c) :
    sqdist t.A t.B ≤ 36^2 ∧ sqdist t.A t.C ≤ 36^2 ∧ sqdist t.B t.C ≤ 36^2 := by
  have hp : (0:ℝ) < w.j.factor := by exact_mod_cast hw.factor
  have hh : (2*r)^2 ≤ 900 := by nlinarith only [hw.size,hw.mesh.positive]
  have hL := hw.scale.trans (mul_le_mul_of_nonneg_left hh hp.le)
  have hu := h.near.short
  have hx := h.near.x₀
  have hy := h.near.y₀
  have hz := h.near.z₀
  unfold diff at hu hx hy hz
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [hL,hu,hx,hy,hz,hp]

end
end GlobalOptimality.Cells
