import GlobalOptimality.InitialGrowth
import GlobalOptimality.InitialForms
import GlobalOptimality.InitialEnvelope
import GlobalOptimality.ColumnTariffs
import GlobalOptimality.CollarBound

/-! # A small language of inequalities in 322 K

The large radius stays as a real variable. Each instruction supplies
one valid inequality, with the hypotheses checked on the whole cell.
-/

namespace GlobalOptimality.Initial
open Real Finset
noncomputable section

def micro (z : ℕ) : ℚ := z/1000000

structure Region where
  l : ℚ
  h : ℚ
  e : ℚ
  k : ℚ
  n : ℚ
  b : ℚ
  B : ℚ
  r : ℚ
  q : ℚ

namespace Region

structure Covers (p : Region) {A : Arrangement} (C : Classes A) : Prop where
  score : 322 ≤ A.score
  upper : C.R ≤ 75
  lo : (p.l:ℝ) ≤ C.R
  hi : C.R ≤ p.h
  small₁ : (p.b:ℝ) ≤ C.s
  small₂ : C.s < p.B
  mid₁ : (p.r:ℝ) ≤ C.r
  mid₂ : C.r^2 < p.q
  small : SiteCap C.s p.k
  middle : SiteCap C.r p.n
  large : SiteCap C.R (major p.e C.R)
  order : (p.k:ℝ) ≤ p.n

def area (p : Region) (a v z c : ℚ) : Form :=
  ⟨a*(322-p.k)-322*c*(p.n-p.k), lowerPi*(a-(p.n-p.k)), -lowerPi*v*(p.n-p.k),
    a*(p.e-p.k)-lowerPi*z*(p.n-p.k)⟩

def base (p : Region) (slope offset : ℚ) : Form :=
  ⟨322-p.n,lowerPi,-slope*(p.n-p.k),p.e-p.n+offset*(p.n-p.k)⟩

def gain (p : Region) : ℚ := if 12*p.r ≤ p.l then 22/100 else 16/100

def fits (p : Region) (w : Columns.Tariff) : Bool := decide
  (w ∈ Columns.tariffs ∧ w.lower ≤ p.l ∧ w.small₁ ≤ 1000*p.b ∧ 1000*p.B ≤ w.small₂ ∧
    w.middle₁ ≤ 1000*p.r ∧ 1000000*p.q ≤ (w.middle₂:ℚ)^2)

def grows (p : Region) (u t w c : ℚ) : Bool :=
  decide (0 < u ∧ u ≤ p.l+w ∧ u ≤ p.r+t) &&
  shift p.r p.b t && shift p.l p.b w &&
  forbiddenTriple h₀ p.r p.l p.b && forbiddenTriple h₀ p.l p.l p.b &&
  (decide (u ≤ p.r) || forbiddenTriple h₀ p.r p.r p.b) && testF (u/(p.h+w)) c

end Region

inductive Rule where
  | basic
  | boundary (t : Columns.Tariff)
  | forced
  | density
  | effective
  | plain (c : ℕ)
  | grown (u t w c : ℕ)
  | collar

namespace Rule

def test (p : Region) : Rule → Bool
  | .basic | .density => true
  | .boundary t => p.fits t
  | .forced => forbiddenTriple h₀ p.l p.b p.b
  | .effective => forbiddenTriple h₀ p.l p.l p.b && shift p.l p.b (707108/1000000)
  | .plain c => decide (0 < p.r) && testF (p.r/p.h) (micro c)
  | .grown u t w c => p.grows (micro u) (micro t) (micro w) (micro c)
  | .collar => decide (0 < p.r ∧ 8*p.r ≤ p.l)

def form (p : Region) : Rule → Form
  | .basic => p.base 0 0
  | .boundary t => p.base (t.slope/1000) (t.offset/1000)
  | .forced => ⟨0,0,0,-1⟩
  | .density => ⟨-322,-lowerD,0,0⟩
  | .effective => ⟨-322,-lowerD,-2*lowerD*p.b,lowerD*(2*p.b*h₀+h₀^2)⟩
  | .plain c => p.area (lowerPi*p.r^2) 0 0 (micro c)
  | .grown u _ w c => p.area (lowerPi*(micro u)^2) (2*micro w) ((micro w)^2) (micro c)
  | .collar => p.area (lowerD*p.r^2) (p.gain*p.r) 0 1

end Rule

namespace Region
variable {p : Region} {A : Arrangement} {C : Classes A}

private theorem lower_d : (lowerD:ℝ) ≤ 2*√3 := by
  norm_num [lowerD]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]

private theorem lower_pi : (lowerPi:ℝ) ≤ π := by
  norm_num [lowerPi]
  linarith [pi_gt_d6]

private theorem base_sound (h : p.Covers C) {m d : ℚ}
    (hs : ((m:ℝ)*C.R-d)*C.K ≤ C.S) : (p.base m d).holds C.R (322*C.K) := by
  have hc := C.scalar h.small h.middle h.large h.order h.score hs
  unfold major at hc
  unfold base Form.holds poly
  norm_num [lowerPi]
  linarith only [hc]

private theorem mark_sound (h : p.Covers C) {t : Columns.Tariff} (ht : p.fits t = true) :
    (Rule.form p (.boundary t)).holds C.R (322*C.K) := by
  obtain ⟨hm,hR,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true ht
  have hR' : (t.lower:ℝ) ≤ p.l := by exact_mod_cast hR
  have ha : (t.small₁:ℝ) ≤ 1000*p.b := by exact_mod_cast h₁
  have hb : 1000*(p.B:ℝ) ≤ t.small₂ := by exact_mod_cast h₂
  have hc : (t.middle₁:ℝ) ≤ 1000*p.r := by exact_mod_cast h₃
  have hd : 1000000*(p.q:ℝ) ≤ (t.middle₂:ℝ)^2 := by exact_mod_cast h₄
  have hx : 1000*C.r < t.middle₂ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [hd,h.mid₂]
  have hs := Columns.certified t hm C h.upper
    ⟨hR'.trans h.lo,by linarith [h.small₁],by linarith [h.small₂],by linarith [h.mid₁],hx⟩
  apply base_sound h
  unfold Columns.Tariff.price at hs
  push_cast
  linarith only [hs]

private theorem density_sound (_h : p.Covers C) :
    (Rule.form p .density).holds C.R (322*C.K) := by
  have hpack := C.packing
  rw [Classes.Q,le_div_iff₀ (by positivity)] at hpack
  have hh : 2*√3*C.R^2*C.K ≤ 1 := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith only [hpack]
  unfold Rule.form Form.holds poly
  push_cast
  linarith only [hh,mul_le_mul_of_nonneg_right lower_d (mul_nonneg (sq_nonneg C.R) C.nonneg.2.2)]

private theorem effective_sound (h : p.Covers C) (ht : Rule.test p .effective = true) :
    (Rule.form p .effective).holds C.R (322*C.K) := by
  simp only [Rule.test,Bool.and_eq_true] at ht
  obtain ⟨h₁,h₂⟩ := shift_bound h.lo ht.2
  have hg := h₁.trans_le h₂
  have he : (grownRadius C.R p.b h₀)^2 =
      (C.R+(p.b:ℝ))^2-((p.b:ℝ)+h₀)^2 := by
    unfold grownRadius at hg ⊢
    apply Real.sq_sqrt
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn.le] at hg
    have hh : 0 < (h₀:ℝ) := by norm_num [h₀]
    linarith [C.hR]
  have hp := C.effective_large h.lo h.small₁ ht.1 (by
    simpa only [h₀,Rat.cast_div,Rat.cast_ofNat] using hg)
  have hb := mul_le_mul_of_nonneg_right lower_d
    (mul_nonneg (sq_nonneg (grownRadius C.R p.b h₀)) C.nonneg.2.2)
  have H : (lowerD:ℝ)*(grownRadius C.R p.b h₀)^2*C.K ≤ 1 := by
    simp only [h₀,Rat.cast_div,Rat.cast_ofNat] at hb ⊢
    linarith only [hp,hb]
  rw [he] at H
  unfold Rule.form Form.holds poly
  push_cast
  linarith only [H]

private theorem area_sound (h : p.Covers C) {a v z c : ℚ} (ha : 0 ≤ (a:ℝ))
    (hb : (a:ℝ)*C.J + (lowerPi:ℝ)*(C.R^2+v*C.R+z)*C.K ≤ (c:ℝ)) :
    (p.area a v z c).holds C.R (322*C.K) := by
  have hs := C.scalar_area h.small h.middle h.large h.order h.score ha hb
  unfold area Form.holds poly
  unfold major at hs
  push_cast
  have he : (lowerPi:ℝ) = 3.141592 := by norm_num [lowerPi]
  rw [he] at hs ⊢
  linarith only [hs]

private theorem two_sound (h : p.Covers C) {u w c : ℚ}
    (hu : 0 < (u:ℝ)) (hv : (u:ℝ) ≤ C.R+w)
    (hf : testF (u/(p.h+w)) c = true)
    (hb : π*(u:ℝ)^2*C.J + π*(C.R+w)^2*C.K ≤ florian ((u:ℝ)/(C.R+w))) :
    (p.area (lowerPi*u^2) (2*w) (w^2) c).holds C.R (322*C.K) := by
  have hp := hu.trans_le hv
  have hh : florian ((u:ℝ)/(C.R+w)) ≤ (c:ℝ) := by
    apply testF_sound hf _ ((div_le_one hp).mpr hv)
    push_cast
    exact div_le_div₀ hu.le le_rfl hp (add_le_add_left h.hi _)
  apply area_sound h
  · norm_num [lowerPi]
    positivity
  push_cast
  have hm := mul_le_mul_of_nonneg_right lower_pi
    (mul_nonneg (sq_nonneg (u:ℝ)) C.nonneg.2.1)
  have hL := mul_le_mul_of_nonneg_right lower_pi
    (mul_nonneg (sq_nonneg (C.R+(w:ℝ))) C.nonneg.2.2)
  linarith only [hb,hh,hm,hL]

private theorem plain_sound (h : p.Covers C) {c : ℕ} (ht : Rule.test p (.plain c) = true) :
    (Rule.form p (.plain c)).holds C.R (322*C.K) := by
  simp only [Rule.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hu : 0 < (p.r:ℝ) := by exact_mod_cast ht.1
  have h₁ : (p.r:ℝ) ≤ C.R+(↑(0:ℚ):ℝ) := by simpa using h.mid₁.trans C.hrR.le
  have H := two_sound (u := p.r) (w := 0) (c := micro c) h hu h₁
    (by simpa using ht.2) (by simpa using plain_packing C hu h.mid₁)
  simpa [Rule.form] using H

private theorem grown_sound (h : p.Covers C) {u t w c : ℚ} (ht : p.grows u t w c = true) :
    (p.area (lowerPi*u^2) (2*w) (w^2) c).holds C.R (322*C.K) := by
  simp only [grows,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨hu,hv,hU⟩,hr⟩,hR⟩,htr⟩,htR⟩,hm⟩,hf⟩ := ht
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : (u:ℝ) ≤ (p.l:ℝ)+w := by exact_mod_cast hv
  have hU' : (u:ℝ) ≤ (p.r:ℝ)+t := by exact_mod_cast hU
  have huv := hv'.trans (add_le_add_left h.lo _)
  apply two_sound h hu' huv hf
  apply shifted_packing C hu' huv h.mid₁ h.lo h.small₁ htr htR hr hR
    (hU'.trans (add_le_add_left h.mid₁ _)) le_rfl
  exact hm.imp_left fun h' => (Rat.cast_le.mpr h').trans h.mid₁

private theorem collar_sound (h : p.Covers C) (ht : Rule.test p .collar = true) :
    (Rule.form p .collar).holds C.R (322*C.K) := by
  obtain ⟨ha,hb⟩ := of_decide_eq_true ht
  have h₀ : 0 < (p.r:ℝ) := by exact_mod_cast ha
  have h₁ : 8*(p.r:ℝ) ≤ p.l := by exact_mod_cast hb
  have h₂ := h₁.trans h.lo
  have hR := C.hR
  have hp := A.collar_reduced Collar.two_large C.middle C.large C.middle_large h₀ h₂
    (fun _ hi => h.mid₁.trans_eq (mem_filter.mp hi).2.symm)
    (fun _ hi => le_of_eq (mem_filter.mp hi).2.symm)
  let g : ℝ := if 12*(p.r:ℝ) ≤ C.R then 0.22 else 0.16
  have eq : (if 12*(p.r:ℝ) ≤ C.R then 0.22*(p.r:ℝ)/C.R else 0.16*(p.r:ℝ)/C.R) =
      g*(p.r:ℝ)/C.R := by unfold g; split_ifs <;> rfl
  rw [eq] at hp
  change 2*√3*(p.r:ℝ)^2*C.J+(1+g*p.r/C.R)*(π*C.R^2*C.K) ≤ 1 at hp
  rw [show (1+g*(p.r:ℝ)/C.R)*(π*C.R^2*C.K) =
      π*(C.R^2+g*p.r*C.R)*C.K by field_simp] at hp
  have hg : 0 ≤ (p.gain:ℝ) ∧ (p.gain:ℝ) ≤ g := by
    unfold gain g
    split_ifs with h₃ h₄ <;> norm_num
    have hh : 12*(p.r:ℝ) ≤ p.l := by exact_mod_cast h₃
    linarith [h.lo]
  apply area_sound h
  · norm_num [lowerD]
    positivity
  push_cast
  have hm := mul_le_mul_of_nonneg_right lower_d
    (mul_nonneg (sq_nonneg (p.r:ℝ)) C.nonneg.2.1)
  have hL := mul_le_mul_of_nonneg_right lower_pi
    (mul_nonneg (add_nonneg (sq_nonneg C.R)
      (mul_nonneg (mul_nonneg hg.1 h₀.le) hR.le)) C.nonneg.2.2)
  have hh := mul_le_mul_of_nonneg_right hg.2
    (mul_nonneg (mul_nonneg (mul_nonneg pi_pos.le h₀.le) hR.le) C.nonneg.2.2)
  linarith only [hp,hL,hm,hh]

theorem sound (h : p.Covers C) {a : Rule} (ht : a.test p = true) :
    (a.form p).holds C.R (322*C.K) := by
  cases a with
  | basic => exact base_sound h (by simpa using C.nonneg.1)
  | boundary _ => exact mark_sound h ht
  | forced => simp [Rule.form,Form.holds,forced_zero C h.lo h.small₁ ht]
  | density => exact density_sound h
  | effective => exact effective_sound h ht
  | plain _ => exact plain_sound h ht
  | grown u t w c =>
    exact grown_sound (u := micro u) (t := micro t) (w := micro w)
      (c := micro c) h ht
  | collar => exact collar_sound h ht

def refute (p : Region) (a b : Rule) : Bool :=
  a.test p && b.test p && (a.form p).clash (b.form p) p.l p.h

theorem refute_sound (h : p.Covers C) {a b : Rule} (ht : p.refute a b = true) : False := by
  simp only [refute,Bool.and_eq_true] at ht
  exact Form.incompatible ht.2 h.lo h.hi (mul_nonneg (by norm_num) C.nonneg.2.2)
    (sound h ht.1.1) (sound h ht.1.2)

end Region
end
end GlobalOptimality.Initial
