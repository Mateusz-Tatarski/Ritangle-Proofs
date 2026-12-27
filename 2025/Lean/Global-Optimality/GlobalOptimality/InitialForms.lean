import GlobalOptimality.InitialCaps

/-! # Incompatibility of two bounds with a variable large radius

A quadratic is strictly positive on a closed interval if its three
degree-two Bernstein coefficients there are strictly positive.
-/

namespace GlobalOptimality.Initial
noncomputable section

structure Form where
  a : ℚ
  u : ℚ
  v : ℚ
  w : ℚ

def poly (u v w x : ℝ) := u*x^2+v*x+w

def positive (l h u v w : ℚ) : Bool :=
  decide (0 < u*l^2+v*l+w ∧ 0 < u*h^2+v*h+w ∧ 0 < u*l*h+v*(h+l)/2+w)

theorem positive_sound {l h u v w : ℚ} {x : ℝ} (hc : positive l h u v w = true)
    (hl : (l:ℝ) ≤ x) (hh : x ≤ h) : 0 < poly u v w x := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hc
  have ha' : 0 < poly u v w l := by unfold poly; exact_mod_cast ha
  have hb' : 0 < poly u v w h := by unfold poly; exact_mod_cast hb
  have hc' : 0 < (u:ℝ)*l*h+v*((h:ℝ)+l)/2+w := by
    have p := (Rat.cast_lt (K := ℝ)).mpr hc
    push_cast at p
    exact p
  rcases hl.eq_or_lt with rfl | h₁
  · exact ha'
  rcases hh.eq_or_lt with he | h₂
  · rwa [he]
  have h₃ := sub_pos.mpr (h₁.trans h₂)
  have p := mul_pos (sq_pos_of_pos (sub_pos.mpr h₂)) ha'
  have q := mul_pos (sq_pos_of_pos (sub_pos.mpr h₁)) hb'
  have r := mul_pos (mul_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)) hc'
  apply pos_of_mul_pos_right _ (sq_nonneg ((h:ℝ)-l))
  unfold poly at p q ⊢
  linarith only [p,q,r]

def Form.holds (f : Form) (R X : ℝ) : Prop :=
  (f.a:ℝ) ≤ poly f.u f.v f.w R*X

def Form.clash (f g : Form) (l h : ℚ) : Bool :=
  decide (0 < f.a) && positive l h (-g.u) (-g.v) (-g.w) &&
  positive l h (g.a*f.u-f.a*g.u) (g.a*f.v-f.a*g.v) (g.a*f.w-f.a*g.w)

theorem Form.incompatible {f g : Form} {l h : ℚ} {R X : ℝ}
    (hc : f.clash g l h = true) (hl : (l:ℝ) ≤ R) (hh : R ≤ h) (hx : 0 ≤ X)
    (hf : f.holds R X) (hg : g.holds R X) : False := by
  simp only [clash,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ha : 0 < (f.a:ℝ) := by exact_mod_cast hc.1.1
  unfold holds at hf hg
  have hb := pos_of_mul_pos_left (ha.trans_le hf) hx
  have h₁ := positive_sound hc.1.2 hl hh
  have h₂ := positive_sound hc.2 hl hh
  unfold poly at h₁ h₂
  push_cast at h₁ h₂
  have hn : poly g.u g.v g.w R < 0 := by unfold poly; linarith only [h₁]
  have p := mul_le_mul_of_nonpos_right hf hn.le
  have q := mul_le_mul_of_nonneg_right hg hb.le
  unfold poly at p q
  linarith only [p,q,h₂]

end
end GlobalOptimality.Initial
