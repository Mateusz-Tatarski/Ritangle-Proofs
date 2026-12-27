import Solution.PointBound
import Solution.Weights

/-! # A covering of the possible box sizes -/
namespace Ritangle2021.Proof

def contained (a b : P) : Prop := a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z

theorem extend_fit {a b : P} (h : contained a b) {t : Ball} (ht : fit a t) : fit b t := by
  unfold contained at h
  unfold fit at *
  omega

def rooms : List P := [
  ⟨11,20,27⟩, ⟨13,13,32⟩, ⟨13,16,25⟩, ⟨13,19,22⟩,
  ⟨14,17,21⟩, ⟨15,15,23⟩, ⟨15,18,19⟩, ⟨16,16,20⟩,
  ⟨17,17,18⟩, ⟨5,25,49⟩, ⟨9,12,46⟩, ⟨9,23,31⟩]

def roomTest (u v : ℕ) : Bool :=
  decide (u = 0 ∨ v < u ∨ 51 < u+v+v) ||
    rooms.any (fun b => decide (u ≤ b.x ∧ v ≤ b.y ∧ 51-u-v ≤ b.z))

theorem room_exists {b : P} (hx : 0 < b.x) (hu : b.x ≤ b.y) (hv : b.y ≤ b.z)
    (ht : b.x+b.y+b.z = 51) : ∃ c ∈ rooms, contained b c := by
  have h : (List.range 18).all (fun u => (List.range 26).all (roomTest u)) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp h b.x (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 b.y (List.mem_range.mpr (by omega))
  simp only [roomTest,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h2
  obtain ⟨c,hc,hc'⟩ := h2.resolve_left (by omega)
  exact ⟨c,hc,hc'.1,hc'.2.1,by omega⟩

theorem room_cert {c : P} (hc : c ∈ rooms) : ∃ w, checkField c 0 7 1610 w = true := by
  simp only [rooms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,box0_ok⟩
  · exact ⟨_,box1_ok⟩
  · exact ⟨_,box2_ok⟩
  · exact ⟨_,box3_ok⟩
  · exact ⟨_,box4_ok⟩
  · exact ⟨_,box5_ok⟩
  · exact ⟨_,box6_ok⟩
  · exact ⟨_,box7_ok⟩
  · exact ⟨_,box8_ok⟩
  · exact ⟨_,box9_ok⟩
  · exact ⟨_,box10_ok⟩
  · exact ⟨_,box11_ok⟩

theorem small {b : P} (hx : 0 < b.x) (hu : b.x ≤ b.y) (hv : b.y ≤ b.z)
    (ht : b.x+b.y+b.z = 51) {l : List Ball} (hf : ∀ a ∈ l, fit b a)
    (hr : ∀ a ∈ l, a.r ≤ 7) (hs : l.Pairwise sep) : score l ≤ 1610 := by
  obtain ⟨c,hc,he⟩ := room_exists hx hu hv ht
  obtain ⟨w,hw⟩ := room_cert hc
  exact field_bound hw (by decide) (fun a ha => extend_fit he (hf a ha))
    hr (fun _ _ => rfl) hs

end Ritangle2021.Proof
