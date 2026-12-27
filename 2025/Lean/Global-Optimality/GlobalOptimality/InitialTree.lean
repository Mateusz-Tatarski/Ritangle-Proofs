import GlobalOptimality.InitialRules
import GlobalOptimality.InitialTail

/-! # Exhaustive case certificates for the preliminary comparison

Every internal node splits either 16384 r² or R. A leaf proves a
lower bound for r and then gives two incompatible inequalities, or
uses r < R directly. The middle upper endpoint always refers to a
previously verified mesh bound.
-/

namespace GlobalOptimality.Initial
noncomputable section

inductive Tree where
  | mid (i : ℕ) (left right : Tree)
  | big (z : ℕ) (left right : Tree)
  | empty
  | leaf (d : ℕ) (a b : Rule)

def region (s : Small) (o : Outer) (f : Fence) (l h d : ℕ) : Region :=
  ⟨micro (max l d), micro h, micro o.extra, s.k, max s.k f.cap,
    s.low/1000, s.high/1000, micro d, f.stop/16384⟩

def Tree.check (s : Small) (o : Outer) : ℕ → Fence → ℕ → ℕ → Tree → Bool
  | q, f, l, h, .mid i a b =>
    a.check s o q (fence i) l h && b.check s o (fence i).stop f l h
  | q, f, l, h, .big z a b =>
    a.check s o q f l z && b.check s o q f z h
  | q, _, _, h, .empty => decide (16384*h^2 ≤ q*1000000^2)
  | q, f, l, h, .leaf d a b =>
    decide (16384*d^2 ≤ q*1000000^2) && (region s o f l h d).refute a b

private theorem micro_cast (d : ℕ) : (micro d:ℝ) = (d:ℝ)/1000000 := by
  unfold micro
  push_cast
  rfl

private theorem floor_valid {q d : ℕ} {x : ℝ} (hx : 0 < x)
    (hq : (q:ℝ) ≤ 16384*x^2) (hd : 16384*d^2 ≤ q*1000000^2) :
    (micro d:ℝ) ≤ x := by
  rw [micro_cast]
  have ht : 16384*(d:ℝ)^2 ≤ (q:ℝ)*1000000^2 := by exact_mod_cast hd
  apply le_of_sq_le_sq _ hx.le
  linarith

variable {A : Arrangement} {C : Classes A} {s : Small} {o : Outer}

structure Cell (s : Small) (o : Outer) {A : Arrangement} (C : Classes A) : Prop where
  score : 322 ≤ A.score
  upper : C.R ≤ 75
  small₁ : (s.low:ℝ) ≤ 1000*C.s
  small₂ : 1000*C.s < s.high
  small : SiteCap C.s s.k
  large : SiteCap C.R (major (o.extra/1000000) C.R)

private theorem make_region {q l h d : ℕ} {f : Fence} (H : Cell s o C)
    (hf : f.valid) (hq : (q:ℝ) ≤ 16384*C.r^2) (hu : 16384*C.r^2 < f.stop)
    (hl : (micro l:ℝ) ≤ C.R) (hh : C.R ≤ micro h)
    (hd : 16384*d^2 ≤ q*1000000^2) :
    (region s o f l h d).Covers C := by
  have hr := floor_valid C.hs' hq hd
  have h₁ : (s.k:ℝ) ≤ max (s.k:ℝ) f.cap := le_max_left _ _
  have h₂ : (f.cap:ℝ) ≤ max (s.k:ℝ) f.cap := le_max_right _ _
  have hm := (hf C.r hu).mono le_rfl h₂
  constructor
  · exact H.score
  · exact H.upper
  · simp only [region,micro_cast,Nat.cast_max]
    rw [micro_cast] at hr hl
    rcases le_total (l:ℝ) (d:ℝ) with h|h
    · rw [max_eq_right h]; exact hr.trans C.hrR.le
    rw [max_eq_left h]; exact hl
  · exact hh
  · simp only [region,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    linarith [H.small₁]
  · simp only [region,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    linarith [H.small₂]
  · exact hr
  · simp only [region,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    linarith
  · simpa only [region,Rat.cast_natCast] using H.small
  · simpa only [region,Rat.cast_natCast,Rat.cast_max,Nat.cast_max] using hm
  · simpa only [region,micro_cast] using H.large
  · simpa only [region,Rat.cast_natCast,Rat.cast_max,Nat.cast_max] using h₁

theorem Tree.sound (H : Cell s o C) {q l h : ℕ} {f : Fence} {t : Tree}
    (ht : t.check s o q f l h = true) (hf : f.valid)
    (hq : (q:ℝ) ≤ 16384*C.r^2) (hu : 16384*C.r^2 < f.stop)
    (hl : (micro l:ℝ) ≤ C.R) (hh : C.R ≤ micro h) : False := by
  induction t generalizing q f l h with
  | mid i a b ih ih' =>
    simp only [check,Bool.and_eq_true] at ht
    rcases lt_or_ge (16384*C.r^2) ((fence i).stop:ℝ) with h|h
    · exact ih ht.1 (fence_valid i) hq h hl hh
    exact ih' ht.2 hf h hu hl hh
  | big z a b ih ih' =>
    simp only [check,Bool.and_eq_true] at ht
    rcases le_total C.R (micro z:ℝ) with h|h
    · exact ih ht.1 hf hq hu hl h
    exact ih' ht.2 hf hq hu h hh
  | empty =>
    simp only [check,decide_eq_true_eq] at ht
    exact C.hrR.not_ge (hh.trans (floor_valid C.hs' hq ht))
  | leaf d a b =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact Region.refute_sound (make_region H hf hq hu hl hh ht.1) ht.2

def Tree.ok (s : Small) (o : Outer) (l h : ℕ) (t : Tree) : Bool :=
  decide (l^2 ≤ o.start*1000000^2 ∧ o.stop*1000000^2 ≤ h^2) &&
    t.check s o 0 (fence 458) l h

def Resolved (s : Small) (o : Outer) : Prop :=
  ∀ {A : Arrangement} (C : Classes A), Cell s o C → C.r < 14 →
    (o.start:ℝ) ≤ C.R^2 → C.R^2 ≤ o.stop → False

theorem resolve {l h : ℕ} {t : Tree} (ht : t.ok s o l h = true) : Resolved s o := by
  intro A C H hr hlo hhi
  simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hs : (l:ℝ)^2 ≤ o.start*1000000^2 := by exact_mod_cast ht.1.1
  have he : (o.stop:ℝ)*1000000^2 ≤ (h:ℝ)^2 := by exact_mod_cast ht.1.2
  have hp := C.hs'
  have hu : (fence 458).stop = 16384*14^2 := by decide +kernel
  apply Tree.sound H ht.2 (fence_valid 458)
  · norm_num; positivity
  · rw [hu]
    norm_num
    nlinarith
  · rw [micro_cast]
    apply le_of_sq_le_sq _ C.hR.le
    linarith
  · rw [micro_cast]
    apply le_of_sq_le_sq _ (by positivity)
    linarith

end
end GlobalOptimality.Initial
