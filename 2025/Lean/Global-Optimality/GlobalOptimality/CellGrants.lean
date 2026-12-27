import GlobalOptimality.CellTrace

/-! # Lower bounds from shared grants

Only exhibited sites count. The checker requires the site numbers
for each individual edge to be strictly increasing, and verifies
membership for every possible mesh square of both endpoints.
-/
namespace GlobalOptimality.Cells
open MeshWords Finset
noncomputable section
set_option maxHeartbeats 500000

structure Pixel where
  x : ℕ
  y : ℕ

def Pixel.site (u : Pixel) : Lattice := (u.x,u.y)
def Pixel.read (w : ℕ) : Pixel := ⟨w%256,(w >>> 8)%256⟩
def decode (w : ℕ) : Lattice := (Pixel.read w).site

theorem decode_injective {x y : ℕ} (hx : x < 65536) (hy : y < 65536)
    (he : decode x = decode y) : x = y := by
  simp only [decode,Pixel.site,Pixel.read,Prod.mk.injEq,Int.natCast_inj,
    Nat.shiftRight_eq_div_pow] at he
  omega

def Span.most (s : Span) (m x : ℕ) := max (s.hi-m*x) (m*x-s.lo-1)
def Span.least (s : Span) (m x : ℕ) := max (s.lo-m*x) (m*x-s.hi-1)

theorem Span.Holds.most {s : Span} {a : ℤ} (h : s.Holds a) (m x : ℕ) :
    Raster.gap m a x ≤ s.most m x := by
  unfold Span.most Raster.gap
  unfold Span.Holds at h
  rw [← Int.natCast_mul]
  omega

theorem Span.Holds.least {s : Span} {a : ℤ} (h : s.Holds a) (m x : ℕ) :
    s.least m x ≤ Raster.gap m a x := by
  unfold Span.least Raster.gap
  unfold Span.Holds at h
  rw [← Int.natCast_mul]
  omega

def Box.granted (b : Box) (r : Raster) (u : Pixel) : Bool :=
  let x := b.x.most r.m u.x
  let y := b.y.most r.m u.y
  decide (x*x+y*y ≤ r.q)

def Box.absent (b : Box) (r : Raster) (u : Pixel) : Bool :=
  let x := b.x.least r.m u.x
  let y := b.y.least r.m u.y
  decide (r.q < x*x+y*y)

theorem Box.Holds.granted {b : Box} {a : Lattice} (h : b.Holds a) {r : Raster} {u : Pixel}
    (ht : b.granted r u = true) : r.has a u.site := by
  have hx := h.1.most r.m u.x
  have hy := h.2.most r.m u.y
  simp only [Box.granted,decide_eq_true_eq] at ht
  simp only [Raster.has,sq]
  exact (add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul hy hy)).trans ht

theorem Box.Holds.absent {b : Box} {a : Lattice} (h : b.Holds a) {r : Raster} {u : Pixel}
    (ht : b.absent r u = true) : ¬r.has a u.site := by
  have hx := h.1.least r.m u.x
  have hy := h.2.least r.m u.y
  simp only [Box.absent,decide_eq_true_eq] at ht
  simp only [Raster.has,sq,not_le]
  exact ht.trans_le (add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul hy hy))

namespace Marks

def code (w : ℕ) := w%65536

def ok (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, w, l =>
    decide (l ≤ code w) && f (code w) && ok f n (w >>> 16) (code w+1)

def values : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, w => code w :: values n (w >>> 16)

def set (n w : ℕ) := (values n w).toFinset.image decode

variable {f : ℕ → Bool} {n w l : ℕ}

theorem all (h : ok f n w l = true) : ∀ u ∈ values n w, l ≤ u ∧ u < 65536 ∧ f u = true := by
  induction n generalizing w l with
  | zero => simp [values]
  | succ n ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [values,List.forall_mem_cons]
    refine ⟨⟨h.1.1,Nat.mod_lt _ (by decide),h.1.2⟩,?_⟩
    intro u hu
    obtain ⟨hl,h'⟩ := ih h.2 u hu
    exact ⟨by omega,h'⟩

theorem nodup (h : ok f n w l = true) : (values n w).Nodup := by
  induction n generalizing w l with
  | zero => simp [values]
  | succ n ih =>
    simp only [ok,Bool.and_eq_true] at h
    rw [values,List.nodup_cons]
    exact ⟨fun hm => (Nat.lt_irrefl _ (all h.2 _ hm).1),ih h.2⟩

theorem length (n w : ℕ) : (values n w).length = n := by
  induction n generalizing w <;> simp [values, *]

theorem card (h : ok f n w l = true) : (set n w).card = n := by
  unfold set
  rw [card_image_of_injOn,List.toFinset_card_of_nodup (nodup h),length]
  intro x hx y hy he
  exact decode_injective (all h _ (List.mem_toFinset.mp hx)).2.1
    (all h _ (List.mem_toFinset.mp hy)).2.1 he

theorem membership (h : ok f n w l = true) {z : Lattice} (hz : z ∈ set n w) :
    ∃ u, f u = true ∧ decode u = z := by
  obtain ⟨u,hu,he⟩ := mem_image.mp hz
  exact ⟨u,(all h u (List.mem_toFinset.mp hu)).2.2,he⟩

end Marks

def jointly (r : Raster) (a b : Box) (w : ℕ) :=
  let n := w%16
  let f := fun u => a.granted r (Pixel.read u) && b.granted r (Pixel.read u)
  if Marks.ok f n (w >>> 4) 0 then n else 0

def nextList (w : ℕ) := w >>> (4+16*(w%16))

def shared (r : Raster) (s : Frame) (w : ℕ) : ℕ :=
  jointly r s.a s.b w + jointly r s.b s.c (nextList w) +
    jointly r s.a s.c (nextList (nextList w))

def tail (w : ℕ) := nextList (nextList (nextList w))

def Foot (r : Raster) (a : Lattice) (A : Finset Lattice) : Prop :=
  ∀ u, u ∈ A ↔ r.has a u

theorem jointly_le {r : Raster} {a b : Lattice} {A B : Finset Lattice}
    {x y : Box} (h₁ : x.Holds a) (h₂ : y.Holds b)
    (ha : Foot r a A) (hb : Foot r b B) (w : ℕ) :
    jointly r x y w ≤ (A ∩ B).card := by
  simp only [jointly]
  split
  · next h =>
    rw [← Marks.card h]
    apply card_le_card
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Marks.membership h hz
    simp only [Bool.and_eq_true] at hu
    exact mem_inter.mpr ⟨(ha _).mpr (h₁.granted hu.1),(hb _).mpr (h₂.granted hu.2)⟩
  exact Nat.zero_le _

def overlap (A B C : Finset Lattice) : ℕ := (A ∩ B).card + (B ∩ C).card + (A ∩ C).card

theorem shared_le {r : Raster} {p : Bool} {L : ℕ} {F : Triangle p L} {s : Frame}
    {A B C : Finset Lattice} (h : s.Contains F)
    (ha : Foot r F.a A) (hb : Foot r F.b B) (hc : Foot r F.c C) (w : ℕ) :
    shared r s w ≤ overlap A B C :=
  add_le_add (add_le_add (jointly_le h.a h.b ha hb _) (jointly_le h.b h.c hb hc _))
    (jointly_le h.a h.c ha hc _)

end
end GlobalOptimality.Cells
