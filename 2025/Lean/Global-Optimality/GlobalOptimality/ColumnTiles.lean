import GlobalOptimality.ColumnGeometry

/-! # A rational test on a sector of the first exterior row -/

namespace GlobalOptimality.Columns
open Real
noncomputable section

/-- A range of normalized abscissas where two specified lower bounds
on the owner radii suffice to prohibit a change of owner. -/
def Across (L a b lo hi : ℝ) : Prop :=
  ∀ u v h k D : ℝ, lo ≤ u → u ≤ hi → 0 ≤ u → 0.73 ≤ v → u^2+v^2 = 1 →
    Shape L u v h k D →
    ∃ e f w E F W : ℝ, h ≤ e ∧ k ≤ f ∧ D ≤ w ∧ Test L a b e f w E F W

theorem Across.join {L a b lo mid hi : ℝ} (p : Across L a b lo mid)
    (q : Across L a b mid hi) : Across L a b lo hi := by
  intro u v h k D hu hu'
  rcases le_total u mid with hm|hm
  · exact p u v h k D hu hm
  · exact q u v h k D hm hu'

theorem Across.weaken {L a b lo hi lo' hi' : ℝ} (p : Across L a b lo hi)
    (h : lo ≤ lo') (h' : hi' ≤ hi) : Across L a b lo' hi' :=
  fun u v x y d hu hu' => p u v x y d (h.trans hu) (hu'.trans h')

theorem Across.same {L R a b lo hi X p q : ℝ} {x y z t : ℂ}
    (T : Across L a b lo hi) (hL : 49 ≤ L) (hR : L ≤ R) (hr : R ≤ 75)
    (edge : Edge R X x y) (hl : lo*R ≤ max 0 X) (hh : max 0 X ≤ hi*R)
    (hz : R+p ≤ ‖z‖) (ht : R+q ≤ ‖t‖) (hxz : dist x z ≤ p) (hyt : dist y t ≤ q)
    (ha : a ≤ p) (hb : b ≤ q) (hsep : p+q ≤ dist z t) : False := by
  obtain ⟨u,v,hu,_,hv,hq,hX,hs⟩ := edge.shape hL hR
  have hp : 0 < R := by linarith
  obtain ⟨e,f,w,E,F,W,he,hf,hw,h⟩ := T _ _ _ _ _
    (le_of_mul_le_mul_right (hl.trans_eq hX.symm) hp)
    (le_of_mul_le_mul_right (hX.trans_le hh) hp) hu hv hq hs
  exact h.same hR hr edge.high.1 edge.high.2 (by linarith) (by linarith) hw hz ht hxz hyt ha hb hsep

structure Stamp where
  w : ℚ
  E : ℚ
  F : ℚ
  W : ℚ

def Stamp.ok (P : Stamp) (L a b e f d : ℚ) : Bool :=
  decide (0 < L ∧ 0 ≤ a ∧ 0 ≤ b ∧ e ≤ a ∧ f ≤ b ∧ e + 2/5 ≤ b ∧ f + 2/5 ≤ a ∧
    a^2 ≤ 150*(a-e) ∧ b^2 ≤ 150*(b-f) ∧
    0 ≤ P.E ∧ 0 ≤ P.F ∧ 0 ≤ P.W ∧ 0 ≤ P.w ∧ d ≤ P.w^2 ∧
    (1+b/L)*(e*(2*a-e)) ≤ (1+e/75)*P.E^2 ∧
    (1+a/L)*(f*(2*b-f)) ≤ (1+f/75)*P.F^2 ∧
    (1+a/L)*(1+b/L)*P.w^2 ≤ P.W^2 ∧
    (4*a*b)*(1+(a+b)/L) ≤ 4/5*L ∧ (P.W+P.E+P.F)^2 < 4*a*b)

set_option maxHeartbeats 600000 in
theorem Stamp.sound {P : Stamp} {L a b e f d : ℚ} (h : P.ok L a b e f d = true) :
    (0:ℝ) ≤ P.w ∧ (d:ℝ) ≤ (P.w:ℝ)^2 ∧ Test L a b e f P.w P.E P.F P.W := by
  unfold ok at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,h₁₈,h₁₉⟩ := of_decide_eq_true h
  refine ⟨?_,?_,?_,⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals
    try rw [show (0.4:ℝ) = 2/5 by norm_num]
    try rw [show (0.8:ℝ) = 4/5 by norm_num]
    norm_cast
  · have hh : (↑(e+2/5) : ℝ) ≤ b := Rat.cast_le.mpr h₆
    push_cast at hh
    exact hh
  · have hh : (↑(f+2/5) : ℝ) ≤ a := Rat.cast_le.mpr h₇
    push_cast at hh
    exact hh
  · have hh : (↑(4*a*b*(1+(a+b)/L)) : ℝ) ≤ ↑((4/5:ℚ)*L) := Rat.cast_le.mpr h₁₈
    push_cast at hh ⊢
    exact hh

structure Tile where
  right : ℚ
  low : ℚ
  high : ℚ
  straight : Stamp
  diagonal : Stamp

def Tile.ok (T : Tile) (L a b l : ℚ) : Bool :=
  decide (49 ≤ L ∧ 0 ≤ l ∧ l ≤ T.right ∧ 0 ≤ T.low ∧ 0 ≤ T.high ∧
          T.low^2 + T.right^2 ≤ 1 ∧ 1 ≤ T.high^2 + l^2 ∧ 1 ≤ (T.low-T.right)*L) &&
    T.straight.ok L a b (T.high-l) T.high (1-(l*L/(L+1))^2) &&
    T.diagonal.ok L a b (T.high+T.right^2/(2*L)) (T.right+T.high^2/(2*L))
      (2-(((T.low-T.right)*L-1)/(L+1))^2)

private theorem tile_bound {L a b l r z t : ℝ} {P Q : Stamp}
    (h : 49 ≤ L ∧ 0 ≤ l ∧ l ≤ r ∧ 0 ≤ z ∧ 0 ≤ t ∧ z^2 + r^2 ≤ 1 ∧
          1 ≤ t^2 + l^2 ∧ 1 ≤ (z-r)*L)
    (hp : (0:ℝ) ≤ P.w ∧ 1-(l*L/(L+1))^2 ≤ (P.w:ℝ)^2 ∧ Test L a b (t-l) t P.w P.E P.F P.W)
    (hq : (0:ℝ) ≤ Q.w ∧ 2-(((z-r)*L-1)/(L+1))^2 ≤ (Q.w:ℝ)^2 ∧
      Test L a b (t+r^2/(2*L)) (r+t^2/(2*L)) Q.w Q.E Q.F Q.W) : Across L a b l r := by
  intro u v h₀ k D hl hr hu hv hsq hs
  obtain ⟨hL,hl',_,hz,ht,h₁,h₂,h₃⟩ := h
  have hL' : 0 < L := by linarith
  have hz' : z ≤ v := by nlinarith [pow_le_pow_left₀ hu hr 2]
  have ht' : v ≤ t := by nlinarith [pow_le_pow_left₀ hl' hl 2]
  rcases hs with ⟨hh,hk,hD⟩ | ⟨hh,hk,hD⟩
  · refine ⟨_,_,_,_,_,_,by linarith,by linarith,?_,hp.2.2⟩
    apply le_of_sq_le_sq _ hp.1
    refine hD.trans (le_trans ?_ hp.2.1)
    exact sub_le_sub_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl hL'.le) (by positivity)) 2) _
  · refine ⟨_,_,_,_,_,_,hh.trans (add_le_add ht' ?_),hk.trans (add_le_add hr ?_),?_,hq.2.2⟩
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu hr 2) (by positivity)
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) ht' 2) (by positivity)
    · apply le_of_sq_le_sq _ hq.1
      refine hD.trans (le_trans ?_ hq.2.1)
      exact sub_le_sub_left (pow_le_pow_left₀
        (div_nonneg (sub_nonneg.mpr h₃) (by positivity))
        (div_le_div_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_right
          (sub_le_sub hz' hr) hL'.le) le_rfl) (by positivity)) 2) _

set_option maxHeartbeats 600000 in
theorem Tile.sound {T : Tile} {L a b l : ℚ} (h : T.ok L a b l = true) : Across L a b l T.right := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := Stamp.sound h.1.2
  have h₂ := Stamp.sound h.2
  push_cast at h₁ h₂
  exact tile_bound (z := T.low) (t := T.high) (by exact_mod_cast h.1.1) h₁ h₂

def tiles (L a b stop : ℚ) : ℚ → List Tile → Bool
  | l, [] => decide (stop < l)
  | l, T :: ts => T.ok L a b l && tiles L a b stop T.right ts

theorem tiles_sound {L a b lo hi : ℚ} {ts : List Tile} (h : tiles L a b hi lo ts = true) :
    Across L a b lo hi := by
  induction ts generalizing lo with
  | nil =>
    simp only [tiles,decide_eq_true_eq] at h
    intro u v h₀ k D hl hr hu hv hsq hs
    have he : (hi:ℝ) < lo := by exact_mod_cast h
    linarith
  | cons T ts ih =>
    simp only [tiles,Bool.and_eq_true] at h
    exact (Tile.sound h.1).join (ih h.2)

end
end GlobalOptimality.Columns
