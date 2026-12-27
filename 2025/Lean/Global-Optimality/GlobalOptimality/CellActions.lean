import GlobalOptimality.CellCrop

/-! # Sound steps in a triangle subdivision

The certificate proposes a tighter interval or an upper limit for the
sum of excesses. Whenever the relevant inequality is unproved, the
old state is retained. An unsuccessful refinement can never itself
dispose of a branch.
-/
namespace GlobalOptimality.Cells.State
noncomputable section
set_option maxHeartbeats 600000

def cap (t : State) (j : Job) (i u : ℕ) : State :=
  let b := t.box i
  if b.cap j.mesh u then t.change i b ⟨(t.counts i).lo,u⟩ else t

def floor (t : State) (j : Job) (i l : ℕ) : State :=
  let b := t.box i
  if b.floorTest j.mesh l then t.change i b ⟨l,(t.counts i).hi⟩ else t

def force (t : State) (j : Job) (p : Bool) (i l : ℕ) : State :=
  let b := t.box i
  let s := t.counts i
  if (t.change i b ⟨s.lo,l-1⟩).impossible j p then t.change i b ⟨l,s.hi⟩ else t

def crop (t : State) (j : Job) (i : ℕ) (b : Box) : State :=
  let s := t.counts i
  if s.lo != 0 && (t.box i).cropTest j.mesh (s.lo-1) b then t.change i b s else t

def limit (t : State) (j : Job) (p : Bool) (m : ℕ) : State :=
  if j.trial p t.s t.v t.credit m then { t with M := m } else t

def settle (t : State) : State := { t with v := t.v.close }

def act (t : State) (j : Job) (p : Bool) (i l u k z : ℕ) : State :=
  if i == 0 then { t with s := t.s.ab j.L t.M u l z k } else
  if i == 1 then { t with s := t.s.ac j.L t.M u l z k } else
  if i == 2 then { t with s := t.s.bc j.L t.M u l z k } else
  if i == 3 then { t with s := t.s.initDir j.L t.M l u } else
    { t with s := t.s.align p j.L t.M l }

variable {j : Job} {p : Bool} {F : Triangle p j.L} {n : Counts} {C : ℝ} {t : State}

namespace Has

variable (h : t.Has (j := j) F n C) (g : Graded j F n) (f : Fails j F n C)

include h

theorem settle : t.settle.Has (j := j) F n C := ⟨h.frame,h.bounds.close,h.max,h.credit⟩

theorem act (i l u k z : ℕ) : (t.act j p i l u k z).Has (j := j) F n C := by
  unfold State.act
  split_ifs
  · exact ⟨h.frame.ab h.max u l z k,h.bounds,h.max,h.credit⟩
  · exact ⟨h.frame.ac h.max u l z k,h.bounds,h.max,h.credit⟩
  · exact ⟨h.frame.bc h.max u l z k,h.bounds,h.max,h.credit⟩
  · exact ⟨h.frame.initDir h.max l u,h.bounds,h.max,h.credit⟩
  exact ⟨h.frame.align h.max l,h.bounds,h.max,h.credit⟩

include g

theorem cap (i u : ℕ) : (t.cap j i u).Has (j := j) F n C := by
  obtain ⟨hb,hn,hl,_⟩ := h.info g i
  simp only [State.cap]
  split
  · next ht => exact h.change (i := i) hb hl (hb.cap g.mesh hn ht)
  exact h

theorem floor (i l : ℕ) : (t.floor j i l).Has (j := j) F n C := by
  obtain ⟨hb,hn,_,hu⟩ := h.info g i
  simp only [State.floor]
  split
  · next ht => exact h.change (i := i) hb (hb.floor g.mesh hn ht) hu
  exact h

theorem crop (i : ℕ) (b : Box) : (t.crop j i b).Has (j := j) F n C := by
  obtain ⟨hb,hn,hl,hu⟩ := h.info g i
  simp only [State.crop]
  split
  · next ht =>
    simp only [Bool.and_eq_true,bne_iff_ne] at ht
    exact h.change (i := i) (hb.crop g.mesh hn (by omega) ht.2) hl hu
  exact h

include f

theorem force (i l : ℕ) : (t.force j p i l).Has (j := j) F n C := by
  obtain ⟨hb,_,hl,hu⟩ := h.info g i
  simp only [State.force]
  split
  · next ht =>
    refine h.change (i := i) (w := ⟨l,(t.counts i).hi⟩) hb ?_ hu
    dsimp
    by_contra! hn
    have h' := h.change (i := i) (w := ⟨(t.counts i).lo,l-1⟩) hb hl (by dsimp;omega)
    exact h'.possible g f ht
  exact h

theorem limit (m : ℕ) : (t.limit j p m).Has (j := j) F n C := by
  unfold State.limit
  split
  · next ht => exact ⟨h.frame,h.bounds,(trial_sound g.price h.frame h.bounds h.credit f ht).le,h.credit⟩
  exact h

end Has
end
end GlobalOptimality.Cells.State
