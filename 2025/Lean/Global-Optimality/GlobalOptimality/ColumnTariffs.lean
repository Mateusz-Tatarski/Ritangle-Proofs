import GlobalOptimality.ColumnDensity

/-! # Certified linear boundary counts for the initial reduction

Each entry gives a lower bound (slope * R - offset)/1000 on S/K,
stated by multiplication so the empty large class causes no exception.
The four smaller endpoints of the s and r intervals are in thousandths.
-/

namespace GlobalOptimality.Columns
noncomputable section

structure Tariff where
  lower : ℕ
  small₁ : ℕ
  small₂ : ℕ
  middle₁ : ℕ
  middle₂ : ℕ
  slope : ℕ
  offset : ℕ
  deriving DecidableEq

def Tariff.applies (w : Tariff) (s r R : ℝ) : Prop :=
  w.lower ≤ R ∧ w.small₁ ≤ 1000*s ∧ 1000*s < w.small₂ ∧
    w.middle₁ ≤ 1000*r ∧ 1000*r < w.middle₂

def Tariff.price (w : Tariff) (R : ℝ) := (w.slope*R-w.offset)/1000

def Correct (w : Tariff) : Prop := ∀ {A : Arrangement} (C : Classes A),
  C.R ≤ 75 → w.applies C.s C.r C.R → w.price C.R*C.K ≤ C.S

private theorem margin {A : Arrangement} (C : Classes A)
    {L B lo hi : ℝ} {oct : Bool} (hl : L ≤ C.R) (hs : C.s < B)
    (hp : 0 < L) (h₁ : -hi ≤ lo) (h₂ : lo ≤ hi) (h₃ : hi ≤ 0.68)
    (h₄ : oct = true → B ≤ lo*L) (h₅ : 2*B^2 < ((0.733-hi)*L)^2) :
    Margins C.R C.s lo hi oct := by
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · intro ho
    have h₆ := h₄ ho
    have hlo : 0 ≤ lo := by
      by_contra! h
      linarith [mul_neg_of_neg_of_pos h hp,C.hs]
    exact hs.trans_le (h₆.trans (mul_le_mul_of_nonneg_left hl hlo))
  · have h₆ : 0 ≤ 0.733-hi := by linarith
    linarith only [h₅,pow_le_pow_left₀ C.hs.le hs.le 2,
      pow_le_pow_left₀ (mul_nonneg h₆ hp.le) (mul_le_mul_of_nonneg_left hl h₆) 2]

private theorem pay_0 : Correct ⟨58, 0, 1000, 2915, 3360, 342, 9430⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  exact bare C hl hR (by linarith) (by linarith) (by linarith) (by linarith)

private theorem pay_1 : Correct ⟨58, 1000, 1578, 2915, 5000, 302, 1556⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inl ⟨hl,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 3 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine plain C hc (by linarith) hR (by linarith) (q := 0.68) ?_ (by decide) hn hm
    (by linarith) (by norm_num; linarith)
  exact margin (L := 58) (B := 1578/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_2 : Correct ⟨49, 1250, 1834, 2915, 5000, 272, 1400⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine plain C hc (by linarith) hR (by linarith) (q := 0.68) ?_ (by decide) hn hm
    (by linarith) (by norm_num; linarith)
  exact margin (L := 49) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_3 : Correct ⟨67, 1408, 1578, 4380, 5000, 534, 9334⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 3 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s9a
    Bounds.s9a_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 67) (B := 1578/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_4 : Correct ⟨60, 1408, 1578, 4470, 5000, 546, 9334⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 3 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s9b
    Bounds.s9b_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 60) (B := 1578/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_5 : Correct ⟨58, 1408, 1578, 4740, 6625, 640, 10667⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 3 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s9c
    Bounds.s9c_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 58) (B := 1578/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_6 : Correct ⟨58, 1408, 1578, 5090, 6625, 773, 10667⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 3 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s9d
    Bounds.s9d_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 58) (B := 1578/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_7 : Correct ⟨58, 1408, 1578, 5350, 6625, 813, 10667⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 3 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s9e
    Bounds.s9e_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 58) (B := 1578/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_8 : Correct ⟨58, 1408, 1578, 5700, 6625, 853, 10667⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 3 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s9f
    Bounds.s9f_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 58) (B := 1578/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_9 : Correct ⟨51, 1578, 1834, 3800, 5000, 350, 7000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12a
    Bounds.s12a_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_10 : Correct ⟨51, 1578, 1834, 4030, 5000, 440, 7000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12b
    Bounds.s12b_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_11 : Correct ⟨51, 1578, 1834, 4220, 5000, 505, 7000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12c
    Bounds.s12c_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_12 : Correct ⟨51, 1578, 1834, 4380, 5000, 570, 7000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 6 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12d
    Bounds.s12d_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_13 : Correct ⟨51, 1578, 1834, 4600, 6625, 615, 8000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12e
    Bounds.s12e_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_14 : Correct ⟨51, 1578, 1834, 4740, 6625, 638, 8000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12f
    Bounds.s12f_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_15 : Correct ⟨51, 1578, 1834, 4850, 6625, 640, 8000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12g
    Bounds.s12g_rev ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_16 : Correct ⟨51, 1578, 1834, 5050, 7500, 680, 500⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 8 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine complete C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s12h
    Bounds.s12h_rev (q := 0.68) ?_ (by norm_num; linarith) (by decide) hn hm
    (by linarith) (by norm_num; linarith)
  exact margin (L := 51) (B := 1834/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_17 : Correct ⟨49, 1834, 2500, 3800, 6625, 600, 8000⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 7 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine directed C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s14a
    (Bounds.s14a_rev.weaken le_rfl (show (0.66:ℝ) ≤ 0.665 by norm_num)) ?_ (by norm_num) (by decide) hn hm (by linarith) (by norm_num; linarith)
  exact margin (L := 49) (B := 2500/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pay_18 : Correct ⟨49, 1834, 2500, 4030, 7500, 660, 500⟩ := by
  intro A C hR h
  norm_num [Tariff.applies,Tariff.price] at h ⊢
  obtain ⟨hl,hs,hs',hr,hr'⟩ := h
  have hs₀ := C.hs
  have hc := clear C (.inr ⟨by linarith,by linarith⟩)
  have hm : LengthCap C.r 8 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  have hn : LengthCap C.s 4 := Or.inr ⟨by linarith,by norm_num; linarith⟩
  refine complete C hc hR (by norm_num) hl (by linarith) (by linarith) Bounds.s14b
    Bounds.s14b_rev (q := 0.66) ?_ (by norm_num; linarith) (by decide) hn hm
    (by linarith) (by norm_num; linarith)
  exact margin (L := 49) (B := 2500/1000) C (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def tariffs : List Tariff := [
  ⟨58, 0, 1000, 2915, 3360, 342, 9430⟩,
  ⟨58, 1000, 1578, 2915, 5000, 302, 1556⟩,
  ⟨49, 1250, 1834, 2915, 5000, 272, 1400⟩,
  ⟨67, 1408, 1578, 4380, 5000, 534, 9334⟩,
  ⟨60, 1408, 1578, 4470, 5000, 546, 9334⟩,
  ⟨58, 1408, 1578, 4740, 6625, 640, 10667⟩,
  ⟨58, 1408, 1578, 5090, 6625, 773, 10667⟩,
  ⟨58, 1408, 1578, 5350, 6625, 813, 10667⟩,
  ⟨58, 1408, 1578, 5700, 6625, 853, 10667⟩,
  ⟨51, 1578, 1834, 3800, 5000, 350, 7000⟩,
  ⟨51, 1578, 1834, 4030, 5000, 440, 7000⟩,
  ⟨51, 1578, 1834, 4220, 5000, 505, 7000⟩,
  ⟨51, 1578, 1834, 4380, 5000, 570, 7000⟩,
  ⟨51, 1578, 1834, 4600, 6625, 615, 8000⟩,
  ⟨51, 1578, 1834, 4740, 6625, 638, 8000⟩,
  ⟨51, 1578, 1834, 4850, 6625, 640, 8000⟩,
  ⟨51, 1578, 1834, 5050, 7500, 680, 500⟩,
  ⟨49, 1834, 2500, 3800, 6625, 600, 8000⟩,
  ⟨49, 1834, 2500, 4030, 7500, 660, 500⟩]

theorem certified (t : Tariff) (h : t ∈ tariffs) : Correct t := by
  simp only [tariffs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pay_0
  · exact pay_1
  · exact pay_2
  · exact pay_3
  · exact pay_4
  · exact pay_5
  · exact pay_6
  · exact pay_7
  · exact pay_8
  · exact pay_9
  · exact pay_10
  · exact pay_11
  · exact pay_12
  · exact pay_13
  · exact pay_14
  · exact pay_15
  · exact pay_16
  · exact pay_17
  · exact pay_18

end
end GlobalOptimality.Columns
