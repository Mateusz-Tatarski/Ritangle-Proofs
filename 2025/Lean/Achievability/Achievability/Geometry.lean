module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-! # Geometry
The microscopic disc packing and its partition into blocks of thirty grid sites.
-/

@[expose] public section

namespace Achievability

def point (x y : ℝ) : ℂ := ⟨x, y⟩

theorem dist_point_sq (x y u v : ℝ) :
    dist (point x y) (point u v) ^ 2 = (x-u)^2 + (y-v)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  change (x-u)*(x-u)+(y-v)*(y-v) = _
  ring

noncomputable def smallRadius : ℝ := Real.sqrt 34 / 2

noncomputable def micro (a b : ℤ) : ℂ := point (6*a + 3*b + 1/2) (5*b + 1/2)

def grid (a b : ℤ) : ℂ := point a b

theorem smallRadius_pos : 0 < smallRadius := by
  unfold smallRadius
  positivity

theorem smallRadius_sq : smallRadius ^ 2 = 17/2 := by
  unfold smallRadius
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 34 by norm_num)]

private theorem micro_vector (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    34 ≤ (6*a+3*b)^2+(5*b)^2 := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · by_cases he : b = -1
    · subst b
      by_cases ha : a ≤ 0
      · nlinarith
      · have : 1 ≤ a := by omega
        nlinarith
    · have : b ≤ -2 := by omega
      nlinarith
  · have ha : a ≠ 0 := h.resolve_right (by simp)
    rcases lt_or_gt_of_ne ha with ha | ha
    · have : a ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ a := by omega
      nlinarith
  · by_cases he : b = 1
    · subst b
      by_cases ha : a < 0
      · have : a ≤ -1 := by omega
        nlinarith
      · have : 0 ≤ a := by omega
        nlinarith
    · have : 2 ≤ b := by omega
      nlinarith

theorem micro_separation (a b c d : ℤ) (h : a ≠ c ∨ b ≠ d) :
    2*smallRadius ≤ dist (micro a b) (micro c d) := by
  have hv := micro_vector (a-c) (b-d) (by simpa [sub_ne_zero] using h)
  have hv' : (34:ℝ) ≤ (6*((a:ℝ)-c)+3*((b:ℝ)-d))^2+(5*((b:ℝ)-d))^2 := by
    exact_mod_cast hv
  have hd := dist_point_sq (6*(a:ℝ)+3*b+1/2) (5*(b:ℝ)+1/2)
      (6*(c:ℝ)+3*d+1/2) (5*(d:ℝ)+1/2)
  change dist (micro a b) (micro c d)^2 = _ at hd
  rw [show (6*(a:ℝ)+3*b+1/2-(6*(c:ℝ)+3*d+1/2)) =
      6*((a:ℝ)-c)+3*((b:ℝ)-d) by ring,
    show (5*(b:ℝ)+1/2-(5*(d:ℝ)+1/2)) = 5*((b:ℝ)-d) by ring] at hd
  nlinarith [smallRadius_sq, smallRadius_pos, dist_nonneg (x := micro a b) (y := micro c d)]


/-- The thirty sites assigned to the disc at (1/2,1/2), as in equation (2.2)
of the paper. -/
def block : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2) 3 ×ˢ Finset.Icc (-1) 2) ∪
  (Finset.Icc (-1) 1 ×ˢ ({-2, 3} : Finset ℤ))

theorem block_card : block.card = 30 := by decide

theorem mem_block {f : ℤ × ℤ} :
    f ∈ block ↔
      (-2 ≤ f.1 ∧ f.1 ≤ 3 ∧ -1 ≤ f.2 ∧ f.2 ≤ 2) ∨
      (-1 ≤ f.1 ∧ f.1 ≤ 1 ∧ (f.2 = -2 ∨ f.2 = 3)) := by
  simp [block, Finset.mem_product, and_assoc]

/-- Translate the base block by a microscopic lattice vector. -/
def blockSite (q f : ℤ × ℤ) : ℤ × ℤ :=
  (6*q.1 + 3*q.2 + f.1, 5*q.2 + f.2)

theorem block_site_dist (q f : ℤ × ℤ) (hf : f ∈ block) :
    dist (grid (blockSite q f).1 (blockSite q f).2) (micro q.1 q.2) ≤ smallRadius := by
  have hsq : dist (grid (blockSite q f).1 (blockSite q f).2) (micro q.1 q.2)^2 =
      ((f.1:ℝ)-1/2)^2+((f.2:ℝ)-1/2)^2 := by
    unfold grid micro
    rw [dist_point_sq]
    dsimp [blockSite]
    push_cast
    ring
  rcases f with ⟨x,y⟩
  have h : ((x:ℝ)-1/2)^2+((y:ℝ)-1/2)^2 ≤ 17/2 := by
    rcases mem_block.mp hf with ⟨hx,hx',hy,hy'⟩ | ⟨hx,hx',hy | hy⟩
    · interval_cases x <;> interval_cases y <;> norm_num
    · change y = -2 at hy
      subst y
      interval_cases x <;> norm_num
    · change y = 3 at hy
      subst y
      interval_cases x <;> norm_num
  nlinarith [smallRadius_sq, smallRadius_pos,
    dist_nonneg (x := grid (blockSite q (x,y)).1 (blockSite q (x,y)).2)
      (y := micro q.1 q.2)]

/-- The translates of the base block cover all integer sites. -/
theorem block_exists (z : ℤ × ℤ) : ∃ q f : ℤ × ℤ, f ∈ block ∧ z = blockSite q f := by
  let j := (z.2+2)/5
  let v := (z.2+2)%5-2
  let i := (z.1-3*j+2)/6
  let w := (z.1-3*j+2)%6-2
  have hv : -2 ≤ v ∧ v ≤ 2 := by
    dsimp [v]
    omega
  have hw : -2 ≤ w ∧ w ≤ 3 := by
    dsimp [w]
    have h := Int.emod_nonneg (z.1-3*j+2) (by decide : (6:ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos (z.1-3*j+2) (by decide : (0:ℤ) < 6)
    omega
  have hx : z.1 = 6*i+3*j+w := by
    dsimp [i,w]
    omega
  have hy : z.2 = 5*j+v := by
    dsimp [j,v]
    omega
  by_cases h : v = -2
  · by_cases h₁ : -1 ≤ w ∧ w ≤ 1
    · exact ⟨(i,j),(w,v),mem_block.mpr (Or.inr ⟨h₁.1,h₁.2,Or.inl h⟩),
        Prod.ext hx hy⟩
    · by_cases h₂ : w = -2
      · refine ⟨(i,j-1),(w+3,3),mem_block.mpr (Or.inr ⟨by omega,by omega,Or.inr rfl⟩),?_⟩
        apply Prod.ext <;> dsimp [blockSite] <;> omega
      · refine ⟨(i+1,j-1),(w-3,3),mem_block.mpr (Or.inr ⟨by omega,by omega,Or.inr rfl⟩),?_⟩
        apply Prod.ext <;> dsimp [blockSite] <;> omega
  · exact ⟨(i,j),(w,v),mem_block.mpr (Or.inl ⟨hw.1,hw.2,by omega,hv.2⟩),
      Prod.ext hx hy⟩

/-- Distinct translates are disjoint, including the shared tangency sites. -/
theorem block_unique {q q' f f' : ℤ × ℤ} (hf : f ∈ block) (hf' : f' ∈ block)
    (h : blockSite q f = blockSite q' f') : q = q' ∧ f = f' := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [blockSite] at hx hy
  have hf₁ := mem_block.mp hf
  have hf₂ := mem_block.mp hf'
  have h₁ : q.2 = q'.2 := by
    rcases hf₁ with h₁ | h₁ <;> rcases hf₂ with h₂ | h₂ <;> omega
  have h₂ : q.1 = q'.1 := by
    rcases hf₁ with h₁' | h₁' <;> rcases hf₂ with h₂' | h₂' <;> omega
  exact ⟨Prod.ext h₂ h₁, Prod.ext (by omega) (by omega)⟩

theorem micro_covers (x y : ℤ) : ∃ a b : ℤ, dist (grid x y) (micro a b) ≤ smallRadius := by
  obtain ⟨q,f,hf,he⟩ := block_exists (x,y)
  have hc := block_site_dist q f hf
  rw [← he] at hc
  exact ⟨q.1,q.2,hc⟩

end Achievability

end
