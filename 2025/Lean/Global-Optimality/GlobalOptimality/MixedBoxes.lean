import GlobalOptimality.MixedPolynomial

/-! # Rational interval certificates for the transverse width test -/

namespace GlobalOptimality.Mixed
noncomputable section
set_option maxHeartbeats 1200000

structure Shape where
  b : ℚ
  x : ℚ
  m : ℚ
  k : ℚ
  e : ℚ
  z : ℚ
  T : ℚ
  W : ℚ

namespace Shape

def valid (s : Shape) : Bool :=
  decide (0.885 ≤ s.x ∧ s.x ≤ 1 ∧ 0.885 ≤ s.m ∧ s.m ≤ 1 ∧
    0.17 ≤ s.e ∧ s.e ≤ 0.18 ∧ 0 ≤ s.z ∧ s.z ≤ 1 ∧ 0 ≤ s.T ∧ s.T ≤ 1 ∧
    s.W ≤ 3.81 ∧ 0 < s.k ∧ s.k ≤ 1.733)

structure InBox (s : Shape) (W v q : ℝ) : Prop where
  ok : s.valid = true
  wl : 3.46 ≤ W
  wh : W ≤ s.W
  vl : 0 ≤ v
  vh : v ≤ 2/15
  ql : 0 ≤ q
  qh : q ≤ 2

def pay (s : Shape) (W v t q : ℝ) := G (s.x:ℝ) s.m s.e s.z s.T W v t q

def test (s : Shape) (t q u v W : ℚ) : Bool :=
  let f := fun a => G s.x s.m s.e s.z s.T W a t q
  decide (0 ≤ f u ∧ 0 ≤ f v ∧ f u + f v ≤ 4*f ((u+v)/2))

def endpoints (s : Shape) (t q u v : ℚ) : Bool :=
  s.test t q u v 3.46 && s.test t q u v s.W

variable {s : Shape} {W v q : ℝ}

theorem InBox.ranges (h : s.InBox W v q) : Ranges s.x s.m s.e s.z s.T W v := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,_⟩ := of_decide_eq_true h.ok
  have hh : (s.W:ℝ) ≤ 3.81 := by
    have := (Rat.cast_le (K := ℝ)).mpr l
    norm_num at this ⊢
    exact this
  refine ⟨?_,by exact_mod_cast b,?_,by exact_mod_cast d,?_,?_,by exact_mod_cast g,
    by exact_mod_cast i,by exact_mod_cast j,by exact_mod_cast k,h.wl,h.wh.trans hh,h.vl,h.vh⟩
  all_goals first | exact (by simpa using (Rat.cast_le (K := ℝ)).mpr a)
                  | exact (by simpa using (Rat.cast_le (K := ℝ)).mpr c)
                  | exact (by simpa using (Rat.cast_le (K := ℝ)).mpr e)
                  | exact (by simpa using (Rat.cast_le (K := ℝ)).mpr f)

private theorem castG {x m e z T W v t q : ℚ} :
    (↑(G x m e z T W v t q):ℝ) = G (x:ℝ) m e z T W v t q := by
  unfold G
  push_cast
  rfl

private theorem test_sound {t l a b w : ℚ} (ht : s.test t l a b w = true)
    (ha : (a:ℝ) ≤ v) (hb : v ≤ b) : 0 ≤ s.pay w v t l := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true ht
  have h₁' := (Rat.cast_le (K := ℝ)).mpr h₁
  have h₂' := (Rat.cast_le (K := ℝ)).mpr h₂
  have h₃' := (Rat.cast_le (K := ℝ)).mpr h₃
  simp only [Rat.cast_add,Rat.cast_zero,Rat.cast_mul,Rat.cast_ofNat,castG,
    Rat.cast_div] at h₁' h₂' h₃'
  apply quadratic (f := fun u => s.pay w u t l) ha hb h₁' h₂' h₃'
  unfold pay G
  ring

theorem endpoints_sound (h : s.InBox W v q) {t l a b : ℚ}
    (ht : s.endpoints t l a b = true) (ha : (a:ℝ) ≤ v) (hb : v ≤ b) :
    0 ≤ s.pay W v t l := by
  simp only [endpoints,Bool.and_eq_true] at ht
  obtain ⟨h₁,h₂⟩ := ht
  have hw : ((3.46:ℚ):ℝ) ≤ W := by norm_num; linarith [h.wl]
  apply affine hw h.wh (test_sound h₁ ha hb) (test_sound h₂ ha hb)
  · unfold pay G; ring
  · intro he; rw [he]

inductive Split where
  | height (w : ℚ) (left right : Split)
  | ratio (w : ℚ) (left right : Split)
  | use (l : ℚ)

def check (s : Shape) : ℚ → ℚ → ℚ → ℚ → Split → Bool
  | a,b,u,w,.height z i j => s.check a z u w i && s.check z b u w j
  | a,b,u,w,.ratio z i j => s.check a b u z i && s.check a b z w j
  | a,b,u,w,.use l =>
    decide (0 ≤ a ∧ 0.4 ≤ l ∧ l ≤ 2 ∧
      (l^2+b^2 ≤ s.m^2 ∨ (0 ≤ gap s.b s.x s.k a l u ∧ 0 ≤ gap s.b s.x s.k a l w))) &&
    s.endpoints a l u w && s.endpoints a 2 u w

private theorem lower (h : s.InBox W v q) {t a l : ℝ}
    (_hl : l ≤ 2) (ha : 0 ≤ a) (hat : a ≤ t)
    (hg : gap (s.b:ℝ) s.x s.k t q v ≤ 0)
    (hc : 0 ≤ gap (s.b:ℝ) s.x s.k a l v) : l ≤ q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₀,h₁⟩ := of_decide_eq_true h.ok
  have hk : 0 < (s.k:ℝ) := by exact_mod_cast h₀
  have hk' := (Rat.cast_le (K := ℝ)).mpr h₁
  norm_num at hk'
  by_contra! hq
  have hx : 0 < (s.x:ℝ) := by linarith [h.ranges.x₀]
  have hv := h.vl
  have hq' := h.ql
  have hp : 0 < 1+v*s.x-(s.k:ℝ)*q*v := by
    have h₁' := mul_le_mul hk' h.qh h.ql (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right h₁' hv
    linarith [mul_nonneg hv hx.le,h.vh]
  have hh := mul_nonneg (sub_nonneg.mpr hat) hp.le
  have hd := mul_nonneg hv (sub_nonneg.mpr (pow_le_pow_left₀ hq' hq.le 2))
  have hkq := mul_pos (sub_pos.mpr hq) (show 0 < (s.k:ℝ)*(1+v*(s.x+a)) by positivity)
  unfold gap at hg hc
  linarith only [hh,hd,hkq,hg,hc]

theorem sound (h : s.InBox W v q) {a b u w : ℚ} {i : Split} {t : ℝ}
    (hc : s.check a b u w i = true)
    (ha : (a:ℝ) ≤ t) (hb : t ≤ b) (hu : (u:ℝ) ≤ v) (hw : v ≤ w)
    (hm : (s.m:ℝ)^2 ≤ q^2+t^2) (hg : gap (s.b:ℝ) s.x s.k t q v ≤ 0) :
    0 ≤ s.pay W v t q := by
  induction i generalizing a b u w with
  | height z i j ih jh =>
    simp only [check,Bool.and_eq_true] at hc
    rcases le_total t (z:ℝ) with hz|hz
    · exact ih hc.1 ha hz hu hw
    exact jh hc.2 hz hb hu hw
  | ratio z i j ih jh =>
    simp only [check,Bool.and_eq_true] at hc
    rcases le_total v (z:ℝ) with hz|hz
    · exact ih hc.1 ha hb hu hz
    exact jh hc.2 ha hb hz hw
  | use l =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hp,hl,hl',hs⟩,h₁⟩,h₂⟩ := hc
    have hp' : 0 ≤ (a:ℝ) := by exact_mod_cast hp
    have hl₀ : 0.4 ≤ (l:ℝ) := (Rat.cast_le (K := ℝ)).mpr hl
    have hl₁ : (l:ℝ) ≤ 2 := by exact_mod_cast hl'
    have hlq : (l:ℝ) ≤ q := by
      rcases hs with hs|⟨hs,hs'⟩
      · have hs₁ : (l:ℝ)^2+(b:ℝ)^2 ≤ (s.m:ℝ)^2 := by exact_mod_cast hs
        apply le_of_sq_le_sq _ h.ql
        linarith only [hs₁,hm,pow_le_pow_left₀ (hp'.trans ha) hb 2]
      apply lower h hl₁ hp' ha hg
      have e₁ := (Rat.cast_le (K := ℝ)).mpr hs
      have e₂ := (Rat.cast_le (K := ℝ)).mpr hs'
      unfold gap at e₁ e₂ ⊢
      push_cast at e₁ e₂
      apply affine hu hw e₁ e₂
      · ring
      · intro e; rw [e]
    have h₃ := h.ranges.concave hp' (by linarith) hlq h.qh
      (endpoints_sound h h₁ hu hw) (by simpa [pay] using endpoints_sound h h₂ hu hw)
    unfold pay
    exact (add_nonneg h₃ (sub_nonneg.mpr ha)).trans
      (h.ranges.increase (hl₀.trans hlq) h.qh ha)

end Shape
end
end GlobalOptimality.Mixed
