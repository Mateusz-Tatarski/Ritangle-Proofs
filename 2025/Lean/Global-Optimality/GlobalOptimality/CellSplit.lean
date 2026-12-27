import GlobalOptimality.CellActions

/-! # Binary subdivisions of centre and displacement intervals -/
namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 600000

def Span.half (s : Span) (k : ℕ) (r : Bool) : Span :=
  if r then ⟨k+1,s.hi⟩ else ⟨s.lo,k⟩

theorem Span.halves {s : Span} {x : ℤ} (h : s.Holds x) (k : ℕ) :
    ∃ r, (s.half k r).Holds x := by
  unfold Span.Holds at h
  by_cases hk : x ≤ k
  · exact ⟨false,h.1,hk⟩
  exact ⟨true,by simp only [half,ite_true];omega,h.2⟩

def Box.half (s : Box) (i k : ℕ) (r : Bool) : Box :=
  if i%2 == 0 then ⟨s.x.half k r,s.y⟩ else ⟨s.x,s.y.half k r⟩

theorem Box.Holds.halves {s : Box} {a : Lattice} (h : s.Holds a) (i k : ℕ) :
    ∃ r, (s.half i k r).Holds a := by
  unfold Box.half
  by_cases he : i%2 == 0
  · obtain ⟨r,hr⟩ := Span.halves h.1 k
    exact ⟨r,by rw [ite_eq_left he]; exact ⟨hr,h.2⟩⟩
  obtain ⟨r,hr⟩ := Span.halves h.2 k
  exact ⟨r,by rw [ite_eq_right he];exact ⟨h.1,hr⟩⟩

theorem Box.Step.halves {s : Box} {a : Lattice} (h : s.Step a) (i k : ℕ) :
    ∃ r, (s.half i k r).Step a := by
  have he : s.Holds (a.1+shift,a.2+shift) := h
  exact he.halves i k

namespace State

def half (t : State) (i k : ℕ) (r : Bool) : State :=
  if i < 2 then {t with s.a := t.s.a.half i k r} else
  if i < 4 then {t with s.b := t.s.b.half i k r} else
  if i < 6 then {t with s.c := t.s.c.half i k r} else
  if i < 8 then {t with s.u := t.s.u.half i k r} else
  if i < 10 then {t with s.v := t.s.v.half i k r} else
  if i < 12 then {t with s.w := t.s.w.half i k r} else
  if i == 12 then {t with v.x := t.v.x.half k r} else
  if i == 13 then {t with v.y := t.v.y.half k r} else
    {t with v.z := t.v.z.half k r}

private theorem halves_nat {s : Span} {x : ℕ} (h : s.lo ≤ x) (h' : x ≤ s.hi) (k : ℕ) :
    ∃ r, (s.half k r).lo ≤ x ∧ x ≤ (s.half k r).hi := by
  by_cases hk : x ≤ k
  · exact ⟨false,h,hk⟩
  exact ⟨true,Nat.lt_of_not_ge hk,h'⟩

variable {p : Bool} {j : Job} {F : Triangle p j.L} {n : Counts} {C : ℝ} {t : State}

theorem Has.halves (h : t.Has (j := j) F n C) (i k : ℕ) :
    ∃ r, (t.half i k r).Has (j := j) F n C := by
  have H := h.frame
  have G := h.bounds
  let P (s : State) := s.Has (j := j) F n C
  simp only [State.half]
  by_cases h₁ : i < 2
  · obtain ⟨r,hb⟩ := H.a.halves i k
    exact ⟨r,by rw [ite_eq_left h₁];exact ⟨⟨hb,H.b,H.c,H.u,H.v,H.w⟩,G,h.max,h.credit⟩⟩
  simp only [ite_eq_right h₁]
  by_cases h₂ : i < 4
  · obtain ⟨r,hb⟩ := H.b.halves i k
    exact ⟨r,by rw [ite_eq_left h₂];exact ⟨⟨H.a,hb,H.c,H.u,H.v,H.w⟩,G,h.max,h.credit⟩⟩
  simp only [ite_eq_right h₂]
  by_cases h₃ : i < 6
  · obtain ⟨r,hb⟩ := H.c.halves i k
    exact ⟨r,by rw [ite_eq_left h₃];exact ⟨⟨H.a,H.b,hb,H.u,H.v,H.w⟩,G,h.max,h.credit⟩⟩
  simp only [ite_eq_right h₃]
  by_cases h₄ : i < 8
  · obtain ⟨r,hb⟩ := H.u.halves i k
    exact ⟨r,by rw [ite_eq_left h₄];exact ⟨⟨H.a,H.b,H.c,hb,H.v,H.w⟩,G,h.max,h.credit⟩⟩
  simp only [ite_eq_right h₄]
  by_cases h₅ : i < 10
  · obtain ⟨r,hb⟩ := H.v.halves i k
    exact ⟨r,by rw [ite_eq_left h₅];exact ⟨⟨H.a,H.b,H.c,H.u,hb,H.w⟩,G,h.max,h.credit⟩⟩
  simp only [ite_eq_right h₅]
  by_cases h₆ : i < 12
  · obtain ⟨r,hb⟩ := H.w.halves i k
    exact ⟨r,by rw [ite_eq_left h₆];exact ⟨⟨H.a,H.b,H.c,H.u,H.v,hb⟩,G,h.max,h.credit⟩⟩
  simp only [ite_eq_right h₆]
  by_cases h₇ : i == 12
  · obtain ⟨r,hl,hu⟩ := halves_nat G.a G.a' k
    exact ⟨r,by rw [ite_eq_left h₇];exact ⟨H,⟨hl,hu,G.b,G.b',G.c,G.c'⟩,h.max,h.credit⟩⟩
  simp only [ite_eq_right h₇]
  by_cases h₈ : i == 13
  · obtain ⟨r,hl,hu⟩ := halves_nat G.b G.b' k
    exact ⟨r,by rw [ite_eq_left h₈];exact ⟨H,⟨G.a,G.a',hl,hu,G.c,G.c'⟩,h.max,h.credit⟩⟩
  obtain ⟨r,hl,hu⟩ := halves_nat G.c G.c' k
  exact ⟨r,by rw [ite_eq_right h₈];exact ⟨H,⟨G.a,G.a',G.b,G.b',hl,hu⟩,h.max,h.credit⟩⟩

end State
end
end GlobalOptimality.Cells
