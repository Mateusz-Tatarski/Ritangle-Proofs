import GlobalOptimality.CellLonely

/-! # Relating tests on the mesh to the actual triangle -/
namespace GlobalOptimality.Cells
open MeshWords Finset
noncomputable section
set_option maxHeartbeats 700000

structure Plot where
  p : Bool
  A : Pt
  B : Pt
  C : Pt
  a : Finset Lattice
  b : Finset Lattice
  c : Finset Lattice

namespace Plot
variable (t : Plot)

def inside (z : Lattice) := Inside t.p t.A t.B t.C z
def granted (z : Lattice) := z ∈ t.a ∨ z ∈ t.b ∨ z ∈ t.c
def missed (z : Lattice) := t.inside z ∧ ¬t.granted z
def sharedCount := overlap t.a t.b t.c
def lonely (r : ℝ) := Lonely t.A t.B t.C r
def deep (z : Lattice) := ∀ u, Adj z u → t.inside u
def good (T : Finset Lattice) (z : Lattice) :=
  ∀ u, Adj z u → t.inside u ∧ (t.granted u ∨ u ∈ T)

structure Fits (s : Frame) (r : Raster) : Prop where
  box : s.Covers r.m t.A t.B t.C
  a : ∀ u : Pixel, s.a.granted r u = true → u.site ∈ t.a
  b : ∀ u : Pixel, s.b.granted r u = true → u.site ∈ t.b
  c : ∀ u : Pixel, s.c.granted r u = true → u.site ∈ t.c
  a' : ∀ u : Pixel, s.a.absent r u = true → u.site ∉ t.a
  b' : ∀ u : Pixel, s.b.absent r u = true → u.site ∉ t.b
  c' : ∀ u : Pixel, s.c.absent r u = true → u.site ∉ t.c

def placed (m : ℕ) (z : Lattice) (A : Pt) :=
  z.1 ≤ m*A.1 ∧ m*A.1 ≤ z.1+1 ∧ z.2 ≤ m*A.2 ∧ m*A.2 ≤ z.2+1

structure On (r : Raster) {L : ℕ} (F : Triangle t.p L) : Prop where
  A : placed r.m F.a t.A
  B : placed r.m F.b t.B
  C : placed r.m F.c t.C
  a : Foot r F.a t.a
  b : Foot r F.b t.b
  c : Foot r F.c t.c

theorem placed.covers {m : ℕ} {z : Lattice} {A : Pt} {a : Box} (h : placed m z A)
    (ha : a.Holds z) : a.Covers m A := by
  have h₀ : (a.x.lo:ℝ) ≤ z.1 := by exact_mod_cast ha.1.1
  have h₁ : (z.1:ℝ) ≤ a.x.hi := by exact_mod_cast ha.1.2
  have h₂ : (a.y.lo:ℝ) ≤ z.2 := by exact_mod_cast ha.2.1
  have h₃ : (z.2:ℝ) ≤ a.y.hi := by exact_mod_cast ha.2.2
  exact ⟨⟨h₀.trans h.1,h.2.1.trans (by linarith)⟩,⟨h₂.trans h.2.2.1,h.2.2.2.trans (by linarith)⟩⟩

variable {t} {s : Frame} {r : Raster} {L : ℕ} {F : Triangle t.p L}

theorem On.fits (h : t.On r F) (hs : s.Contains F) : t.Fits s r where
  box := ⟨h.A.covers hs.a,h.B.covers hs.b,h.C.covers hs.c⟩
  a := fun _ hu => (h.a _).mpr (hs.a.granted hu)
  b := fun _ hu => (h.b _).mpr (hs.b.granted hu)
  c := fun _ hu => (h.c _).mpr (hs.c.granted hu)
  a' := fun _ hu hm => hs.a.absent hu ((h.a _).mp hm)
  b' := fun _ hu hm => hs.b.absent hu ((h.b _).mp hm)
  c' := fun _ hu hm => hs.c.absent hu ((h.c _).mp hm)

end Plot

def Frame.missed (s : Frame) (r : Raster) (p : Bool) (k : ℕ) : Bool :=
  let u := Pixel.read k
  s.a.absent r u && s.b.absent r u && s.c.absent r u && s.inside p r.m u.site

def Frame.granted (s : Frame) (r : Raster) (z : Lattice) : Bool :=
  let u : Pixel := ⟨z.1.toNat,z.2.toNat⟩
  decide (0 ≤ z.1 ∧ 0 ≤ z.2) && (s.a.granted r u || s.b.granted r u || s.c.granted r u)

def Frame.deep (s : Frame) (r : Raster) (p : Bool) (z : Lattice) : Bool :=
  four fun v d => s.inside p r.m (hop z v d)

def Frame.good (s : Frame) (r : Raster) (p : Bool) (n w : ℕ) (z : Lattice) : Bool :=
  four fun v d =>
    let u := hop z v d
    s.inside p r.m u && (s.granted r u || (Marks.values n w).any (fun k => decode k == u))

namespace Plot.Fits
variable {t : Plot} {s : Frame} {r : Raster} (h : t.Fits s r)
include h

theorem missed {k : ℕ} (hu : s.missed r t.p k = true) : t.missed (decode k) := by
  simp only [Frame.missed,Bool.and_eq_true] at hu
  refine ⟨h.box.inside hu.2,?_⟩
  rintro (h₁|h₂|h₃)
  · exact h.a' _ hu.1.1.1 h₁
  · exact h.b' _ hu.1.1.2 h₂
  exact h.c' _ hu.1.2 h₃

theorem granted {z : Lattice} (hu : s.granted r z = true) : t.granted z := by
  simp only [Frame.granted,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hu
  let u : Pixel := ⟨z.1.toNat,z.2.toNat⟩
  have hz : u.site = z := by simp [u,Pixel.site,hu.1.1,hu.1.2]
  rw [← hz]
  rcases hu.2 with (h₁|h₂)|h₃
  · exact Or.inl (h.a _ h₁)
  · exact Or.inr (Or.inl (h.b _ h₂))
  exact Or.inr (Or.inr (h.c _ h₃))

theorem deep {z : Lattice} (hu : s.deep r t.p z = true) : t.deep z := by
  rintro y ⟨v,d,rfl⟩
  exact h.box.inside (four.all hu v d)

theorem good {n w : ℕ} {z : Lattice} (hu : s.good r t.p n w z = true) :
    t.good (Marks.set n w) z := by
  rintro y ⟨v,d,rfl⟩
  have hw := four.all hu v d
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at hw
  refine ⟨h.box.inside hw.1,?_⟩
  rcases hw.2 with ha | ⟨k,hk,he⟩
  · exact Or.inl (h.granted ha)
  exact Or.inr (mem_image.mpr ⟨k,List.mem_toFinset.mpr hk,he⟩)

end Plot.Fits
end
end GlobalOptimality.Cells
