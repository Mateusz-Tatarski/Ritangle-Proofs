import GlobalOptimality.CellSurvey

/-! # Changes of lattice coordinates

The site map and cell map differ at a reflection because the anchor
of a closed cell is always its lower left corner. A reflection also
reverses the orientation used for the transfer on each directed edge. -/

namespace GlobalOptimality.Cells
open MeshWords
noncomputable section
set_option maxHeartbeats 700000

structure Chart (r : Raster) where
  move : Pt → Pt
  onto : Function.Surjective move
  site : Lattice ≃ Lattice
  cell : Lattice → Lattice
  sense : Bool → Bool
  map_site : ∀ z, move (point z) = point (site z)
  distance : ∀ A B, sqdist (move A) (move B) = sqdist A B
  orient : ∀ p A B C, sign (sense p)*Peak.area (move A) (move B) (move C) =
    sign p*Peak.area A B C
  place : ∀ {u A}, Plot.placed r.m u A → Plot.placed r.m (cell u) (move A)
  cover : ∀ u z, r.has (cell u) (site z) ↔ r.has u z
  edge : ∀ (T : Tariff) p u v x y, sign (sense p)*T.edge (cell v-cell u) x y =
    sign p*T.edge (v-u) x y
  reverse : ∀ p, sense (!p) = !(sense p)

namespace Chart

variable {r : Raster}

def refl (r : Raster) : Chart r where
  move := id
  onto x := ⟨x,rfl⟩
  site := Equiv.refl _
  cell := id
  sense := id
  map_site _ := rfl
  distance _ _ := rfl
  orient _ _ _ _ := rfl
  place h := h
  cover _ _ := Iff.rfl
  edge _ _ _ _ _ _ := rfl
  reverse _ := rfl

def thenDo (P Q : Chart r) : Chart r where
  move A := Q.move (P.move A)
  onto := Q.onto.comp P.onto
  site := P.site.trans Q.site
  cell a := Q.cell (P.cell a)
  sense p := Q.sense (P.sense p)
  map_site z := by rw [P.map_site,Q.map_site];rfl
  distance A B := by rw [Q.distance,P.distance]
  orient p A B C := by rw [Q.orient,P.orient]
  place h := Q.place (P.place h)
  cover u z := (Q.cover _ _).trans (P.cover _ _)
  edge T p u v x y := by rw [Q.edge,P.edge]
  reverse p := by rw [P.reverse,Q.reverse]

def swap (r : Raster) : Chart r where
  move A := A.swap
  onto x := ⟨x.swap,rfl⟩
  site := ⟨Prod.swap,Prod.swap,fun _ => rfl,fun _ => rfl⟩
  cell a := a.swap
  sense p := !p
  map_site _ := rfl
  distance A B := by simp [sqdist,add_comm]
  orient p A B C := by simp only [sign_neg,Peak.area,Prod.fst_swap,Prod.snd_swap];ring
  place h := ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  cover u z := by simp [Raster.has,add_comm]
  edge T p u v x y := by
    rw [show v.swap-u.swap=(v-u).swap by rfl,T.swap_edge,sign_neg,neg_mul_neg]
  reverse _ := rfl

def flip (r : Raster) : Chart r where
  move A := (A.1,-A.2)
  onto x := ⟨(x.1,-x.2),by simp⟩
  site := ⟨Ray.flip,Ray.flip,by intro z;simp [Ray.flip],by intro z;simp [Ray.flip]⟩
  cell a := (a.1,-a.2-1)
  sense p := !p
  map_site z := by simp [point,Ray.flip]
  distance A B := by simp only [sqdist];ring
  orient p A B C := by simp only [sign_neg,Peak.area];ring
  place := by
    intro u A h
    simp only [Plot.placed,Int.cast_sub,Int.cast_neg,Int.cast_one]
    exact ⟨h.1,h.2.1,by linarith only [h.2.2.2],by linarith only [h.2.2.1]⟩
  cover u z := by simp [Raster.has,Ray.flip,Raster.gap_flip]
  edge T p u v x y := by
    have h : (v.1,-v.2-1)-(u.1,-u.2-1)=Ray.flip (v-u) := by
      ext <;> simp [Ray.flip]; ring
    rw [h,T.flip_edge,sign_neg,neg_mul_neg]
  reverse _ := rfl

def shiftBy (r : Raster) (z : Lattice) : Chart r where
  move A := (A.1+z.1,A.2+z.2)
  onto x := ⟨(x.1-z.1,x.2-z.2),by simp⟩
  site := ⟨fun a => a+z,fun a => a-z,fun _ => add_sub_cancel_right ..,fun _ => sub_add_cancel ..⟩
  cell a := shifted r.m a z
  sense := id
  map_site a := by simp [point]
  distance A B := by simp [sqdist]
  orient p A B C := by simp [Peak.area]
  place := by
    intro u A h
    simp only [Plot.placed,shifted,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add]
    exact ⟨by linarith only [h.1],by linarith only [h.2.1],
      by linarith only [h.2.2.1],by linarith only [h.2.2.2]⟩
  cover u a := Raster.has_shift r u a z
  edge T p u v x y := by
    rw [show shifted r.m v z-shifted r.m u z = v-u by ext <;> simp [shifted]];rfl
  reverse _ := rfl

end Chart
namespace Chart
variable {r : Raster}

private theorem vertical (r : Raster) (u v : Lattice) :
    ∃ Q : Chart r, (Q.cell v-Q.cell u).1 = (v-u).1 ∧
      (Q.cell v-Q.cell u).2 = |(v-u).2| := by
  rcases le_total 0 (v-u).2 with h | h
  · exact ⟨refl r,rfl,(abs_of_nonneg h).symm⟩
  refine ⟨flip r,rfl,?_⟩
  rw [abs_of_nonpos h]
  simp only [flip,Prod.snd_sub]
  ring

theorem octant (r : Raster) (u v : Lattice) :
    ∃ Q : Chart r, 0 ≤ (Q.cell v-Q.cell u).2 ∧ (Q.cell v-Q.cell u).2 ≤ (Q.cell v-Q.cell u).1 := by
  obtain ⟨P,hp,hp'⟩ := vertical r u v
  obtain ⟨Q,hq,hq'⟩ := vertical r (P.cell u).swap (P.cell v).swap
  let W := (P.thenDo (swap r)).thenDo Q
  have h₁ : 0 ≤ (W.cell v-W.cell u).1 := hq.trans hp' ▸ abs_nonneg _
  have h₂ : 0 ≤ (W.cell v-W.cell u).2 := le_trans (abs_nonneg _) hq'.symm.le
  rcases le_total (W.cell v-W.cell u).2 (W.cell v-W.cell u).1 with h|h
  · exact ⟨W,h₂,h⟩
  exact ⟨W.thenDo (swap r),h₁,h⟩

def Normal (m l : ℕ) (a b : Lattice) :=
  (Box.mk ⟨l,l+m-1⟩ ⟨l,l+m-1⟩).Holds a ∧ 0 ≤ (b-a).2 ∧ (b-a).2 ≤ (b-a).1

private theorem fix (m l : ℕ) (hm : 0 < m) (a : ℤ) :
    ∃ t : ℤ, (Span.mk l (l+m-1)).Holds (a+m*t) := by
  refine ⟨-((a-l)/m),?_⟩
  have hp : (0:ℤ) < m := by exact_mod_cast hm
  have h₀ := Int.emod_nonneg (a-l) hp.ne'
  have h₁ := Int.emod_lt_of_pos (a-l) hp
  rw [Int.emod_def] at h₀ h₁
  simp only [Span.Holds,mul_neg]
  omega

theorem normal (hr : r.Valid) (l : ℕ) (u v : Lattice) :
    ∃ Q : Chart r, Normal r.m l (Q.cell u) (Q.cell v) := by
  obtain ⟨P,h₁,h₂⟩ := octant r u v
  obtain ⟨x,hx⟩ := fix r.m l hr.pos (P.cell u).1
  obtain ⟨y,hy⟩ := fix r.m l hr.pos (P.cell u).2
  let Q := P.thenDo (shiftBy r (x,y))
  have he : Q.cell v-Q.cell u = P.cell v-P.cell u := by
    ext <;> simp [Q,thenDo,shiftBy,shifted]
  refine ⟨Q,⟨hx,hy⟩,?_⟩
  rw [he]
  exact ⟨h₁,h₂⟩

end Chart

end
end GlobalOptimality.Cells
