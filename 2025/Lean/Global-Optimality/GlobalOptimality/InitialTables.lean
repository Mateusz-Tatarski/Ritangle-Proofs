import GlobalOptimality.InitialProfile

/-! # Finite certificate for the initial radius test

A box specifies integer endpoints for the squared radii and the
smallest radius. Each test gives one linear constraint on X = 322 K.
A pair of incompatible constraints certifies that the box is empty.
-/

namespace GlobalOptimality.Initial

open Real
noncomputable section

structure Cut where
  a : ℚ
  b : ℚ

def Cut.holds (c : Cut) (x : ℝ) : Prop := (c.a : ℝ) ≤ (c.b : ℝ)*x

def Cut.clash (c d : Cut) : Bool :=
  decide (c.b = 0 ∧ 0 < c.a ∨ 0 < c.b ∧ d.b < 0 ∧ c.a*d.b < d.a*c.b)

private theorem Cut.incompatible {c d : Cut} {x : ℝ}
    (h : c.clash d = true) (hc : c.holds x) (hd : d.holds x) : False := by
  unfold Cut.holds at hc hd
  rcases of_decide_eq_true h with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
  · rw [h₁] at hc
    have : 0 < (c.a:ℝ) := by exact_mod_cast h₂
    norm_num at hc
    linarith
  · have h₁' : 0 < (c.b:ℝ) := by exact_mod_cast h₁
    have h₂' : (d.b:ℝ) < 0 := by exact_mod_cast h₂
    have h₃' : (c.a:ℝ)*d.b < (d.a:ℝ)*c.b := by exact_mod_cast h₃
    linarith [mul_le_mul_of_nonneg_right hd h₁'.le, mul_le_mul_of_nonpos_right hc h₂'.le]

def inconsistent (cs : List Cut) : Bool := cs.any fun c => cs.any c.clash

private theorem inconsistent_sound {cs : List Cut} {x : ℝ} (h : inconsistent cs = true)
    (hx : ∀ c ∈ cs, c.holds x) : False := by
  obtain ⟨c,hc,h'⟩ := List.any_eq_true.mp h
  obtain ⟨d,hd,h''⟩ := List.any_eq_true.mp h'
  exact Cut.incompatible h'' (hx c hc) (hx d hd)

def lowerPi : ℚ := 3141592 / 1000000
def lowerD : ℚ := 3464101 / 1000000

private theorem pi_bound : (lowerPi:ℝ) ≤ π := by
  norm_num [lowerPi]
  linarith [Real.pi_gt_d20]

private theorem d_bound : (lowerD:ℝ) ≤ 2*√3 := by
  norm_num [lowerD]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith [Real.sqrt_nonneg 3]

/-- The external scalar table is indexed by the ratio rounded down
to a multiple of 1/4096. -/
def FlorianUpper (F : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i ≤ 4096 → ∀ x : ℝ, 0 < x → (i:ℝ)/4096 ≤ x → x ≤ 1 →
    florian x ≤ (F i:ℝ)/1000000

structure Box where
  sLo : ℕ
  sHi : ℕ
  rLo : ℕ
  rHi : ℕ
  RLo : ℕ
  RHi : ℕ
  k : ℕ
  n : ℕ
  N : ℕ
  row : Option BoundaryRow
  middleFloor : ℕ
  largeFloor : ℕ
  middleGrown : ℕ
  largeGrown : ℕ

namespace Box

def q (b : Box) : ℚ := b.rLo/16384
def T (b : Box) : ℚ := max b.RLo b.rLo / (16384:ℚ)
def small (b : Box) : ℚ := b.sLo/1000
def middle (b : Box) : ℚ := b.middleFloor/1000
def large (b : Box) : ℚ := b.largeFloor/1000
def u (b : Box) : ℚ := b.middleGrown/1000
def v (b : Box) : ℚ := b.largeGrown/1000

def budget (b : Box) : ℕ := (b.row.map BoundaryRow.p).getD 0

def Covers (b : Box) (s r R : ℕ) : Prop :=
  b.sLo ≤ s ∧ s < b.sHi ∧ b.rLo ≤ r ∧ r < b.rHi ∧ b.RLo ≤ R ∧ R < b.RHi

def Contains (b : Box) (s r R : ℝ) : Prop :=
  b.sLo ≤ 1000*s ∧ 1000*s < b.sHi ∧ b.rLo ≤ 16384*r^2 ∧ 16384*r^2 < b.rHi ∧
    b.RLo ≤ 16384*R^2 ∧ 16384*R^2 < b.RHi

private theorem contains {b : Box} {s r R : ℝ}
    (hs : 0 < s)
    (h : b.Covers ⌊1000*s⌋₊ ⌊16384*r^2⌋₊ ⌊16384*R^2⌋₊) : b.Contains s r R := by
  have lo {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : m ≤ ⌊x⌋₊) : m ≤ x :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le hx)
  have hi {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : ⌊x⌋₊ < m) : x < m :=
    (Nat.floor_lt hx).mp hm
  exact ⟨lo (by positivity) h.1,hi (by positivity) h.2.1,lo (by positivity) h.2.2.1,
    hi (by positivity) h.2.2.2.1,lo (by positivity) h.2.2.2.2.1,hi (by positivity) h.2.2.2.2.2⟩

def countTest (b : Box) : Bool :=
  decide (b.k ≤ b.n ∧ b.sHi ≤ 3800 ∧ b.rHi ≤ 75^2*16384 ∧ b.RHi ≤ 75^2*16384) &&
  MeshCount.check 128 4 ((b.sHi^2*16384+999999) / 1000000) b.k &&
  (if b.rHi ≤ 139264 ∧ 28 ≤ b.n then true
   else if b.rHi ≤ 196*16384 then MeshCount.check 128 14 b.rHi b.n
   else MeshCount.check 64 75 ((b.rHi+3)/4) b.n) &&
  MeshCount.check 64 75 ((b.RHi+3)/4) b.N

def rowTest (b : Box) : Bool :=
  match b.row with
  | none => true
  | some w => decide (w.lowS ≤ b.sLo ∧ b.sHi ≤ w.highS ∧ (w.lowS = 0 → b.sHi ≤ 1000) ∧
      16384*w.lowR^2 ≤ b.RLo ∧ b.RHi ≤ 16384*w.highR^2 ∧
      16384*w.lowM^2 ≤ 1000000*b.rLo ∧ 1000000*b.rHi ≤ 16384*w.highM^2 ∧
      (b.sHi+w.height)^2*16384 ≤ 154^2*b.RLo)

def primal (b : Box) : Cut :=
  ⟨322-b.n, b.N-(b.n:ℚ)-b.budget*((b.n:ℚ)-b.k)⟩

def area (b : Box) (a w c : ℚ) : Cut :=
  ⟨a*(322-b.k)-322*c*((b.n:ℚ)-b.k), a*((b.N:ℚ)-b.k)-w*((b.n:ℚ)-b.k)⟩


private theorem scaled_cap {x : ℝ} {n m B q : ℕ}
    (hm : 0 < m) (h : MeshCount.check m B q n = true) (hx : x ≤ B)
    (h₁ : (m:ℝ)^2*x^2 < q) : SiteCap x n := by
  intro c
  exact_mod_cast MeshCount.check_sound (c := c) hm h hx h₁

private theorem upper_cap {x : ℝ} {n q : ℕ}
    (h : MeshCount.check 64 75 ((q+3)/4) n = true)
    (hq : q ≤ 75^2*16384) (hx : 16384*x^2 < q) : SiteCap x n := by
  have h₁ : (q:ℝ) ≤ 4*(((q+3)/4:ℕ):ℝ) := by exact_mod_cast (show q ≤ 4*((q+3)/4) by omega)
  have h₂ : (q:ℝ) ≤ 75^2*16384 := by exact_mod_cast hq
  apply scaled_cap (by decide) h
  · norm_num
    nlinarith only [hx,h₂]
  · norm_num
    linarith only [hx,h₁]

private theorem count_sound {b : Box} {s r R : ℝ} (hs : 0 < s) (h : b.Contains s r R)
    (hc : b.countTest = true) : SiteCap s b.k ∧ SiteCap r b.n ∧ SiteCap R b.N ∧
    (b.k:ℝ) ≤ b.n := by
  simp only [countTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hkn,hs₀,hr₀,hR₀⟩,hk⟩,hn⟩,hN⟩ := hc
  refine ⟨?_,?_,upper_cap hN hR₀ h.2.2.2.2.2,by exact_mod_cast hkn⟩
  · apply scaled_cap (by decide) hk
    · have hs₁ : (b.sHi:ℝ) ≤ 3800 := by exact_mod_cast hs₀
      norm_num
      linarith [h.2.1]
    · have hs₁ : (b.sHi:ℝ)^2*16384 ≤ 1000000*(((b.sHi^2*16384+999999)/1000000:ℕ):ℝ) := by
        exact_mod_cast (show b.sHi^2*16384 ≤ 1000000*((b.sHi^2*16384+999999)/1000000) by omega)
      have hs₂ := pow_lt_pow_left₀ h.2.1 (by positivity) (by decide : 2 ≠ 0)
      norm_num
      nlinarith only [hs₁,hs₂]
  · split_ifs at hn with h₁ h₂
    · have h₃ : (b.rHi:ℝ) ≤ 139264 := by exact_mod_cast h₁.1
      exact (SiteCap.under_critical (by linarith [h.2.2.2.1])).mono le_rfl (by exact_mod_cast h₁.2)
    · have h₃ : (b.rHi:ℝ) ≤ 196*16384 := by exact_mod_cast h₂
      apply scaled_cap (by decide) hn
      · norm_num
        nlinarith only [h.2.2.2.1,h₃]
      · norm_num
        exact h.2.2.2.1
    · exact upper_cap hn hr₀ h.2.2.2.1

def reach (b : Box) (s R : ℝ) : ℝ :=
  match b.row with
  | none => 0
  | some w => R+s+(w.height:ℝ)/1000

private theorem row_sound {b : Box} {s r R : ℝ} (_hs : 0 < s) (hr : 0 < r) (hR : 0 < R)
    (h : b.Contains s r R) (ht : b.rowTest = true)
    (hm : ∀ w, b.row = some w → w ∈ boundaryRows) :
    b.reach s R ≤ 1.154*R ∧ ((b.budget:ℝ) = 0 ∨ ∃ w ∈ boundaryRows, w.applies s r R ∧
      (b.budget:ℝ) ≤ w.p ∧ R+s+(w.height:ℝ)/1000 ≤ b.reach s R) := by
  cases hb : b.row with
  | none => exact ⟨by simp [reach,hb]; positivity,Or.inl (by simp [budget,hb])⟩
  | some w =>
    simp only [rowTest,hb,decide_eq_true_eq] at ht
    obtain ⟨hs₁,hs₂,hs₃,hR₁,hR₂,hr₁,hr₂,hd⟩ := ht
    have h₁ : 16384*(w.lowR:ℝ)^2 ≤ b.RLo := by exact_mod_cast hR₁
    have h₂ : (b.RHi:ℝ) ≤ 16384*(w.highR:ℝ)^2 := by exact_mod_cast hR₂
    have h₃ : 16384*(w.lowM:ℝ)^2 ≤ 1000000*b.rLo := by exact_mod_cast hr₁
    have h₄ : 1000000*(b.rHi:ℝ) ≤ 16384*(w.highM:ℝ)^2 := by exact_mod_cast hr₂
    have h₅ : ((b.sHi:ℝ)+w.height)^2*16384 ≤ 154^2*b.RLo := by exact_mod_cast hd
    have h₆ : (b.sHi:ℝ)+w.height ≤ 154*R := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [h.2.2.2.2.1]
    refine ⟨by simp only [reach,hb]; linarith [h.2.1],Or.inr ⟨w,hm w hb,?_,by simp [budget,hb],
      by simp [reach,hb]⟩⟩
    refine ⟨?_,?_,(Nat.cast_le.mpr hs₁).trans h.1,h.2.1.le.trans (Nat.cast_le.mpr hs₂),?_,?_,?_⟩
    · exact le_of_sq_le_sq (by linarith [h.2.2.2.2.1]) hR.le
    · exact le_of_sq_le_sq (by linarith [h.2.2.2.2.2]) (by positivity)
    · intro hz
      have h₇ : (b.sHi:ℝ) ≤ 1000 := by exact_mod_cast hs₃ hz
      linarith [h.2.1]
    · exact le_of_sq_le_sq (by nlinarith [h.2.2.1]) (by positivity)
    · exact le_of_sq_le_sq (by nlinarith [h.2.2.2.1]) (by positivity)


def ifValid (check : Bool) (c : Cut) : Cut := if check then c else ⟨0,0⟩

private theorem ifValid_sound {x : ℝ} {check : Bool} {c : Cut}
    (h : check = true → c.holds x) : (ifValid check c).holds x := by
  cases hc : check
  · simp [ifValid,Cut.holds]
  · simpa [ifValid,hc] using h hc

def lowerTest (b : Box) : Bool :=
  decide (b.middle^2 ≤ b.q ∧ b.large^2 ≤ b.T)

def forced (b : Box) : Cut :=
  ifValid (forbiddenTriple h₀ b.large b.small b.small) ⟨0,-1⟩

def packing (b : Box) : Cut := ⟨-322,-(lowerD*b.T)⟩

def growTest (a b : ℚ) : Bool :=
  decide (0 < a ∧ h₀ < b ∧ (a+h₀)^2 < (a+b)^2-(b+h₀)^2)

def effective (b : Box) : Cut :=
  ifValid (forbiddenTriple h₀ b.large b.large b.small && growTest b.large b.small &&
    decide (b.v^2 ≤ (b.large+b.small)^2-(b.small+h₀)^2)) ⟨-322,-(lowerD*b.v^2)⟩

def regular (b : Box) (F : ℕ → ℕ) : Cut :=
  let i := Nat.sqrt (4096^2*b.rLo / max b.RLo b.rLo)
  ifValid (decide (0 < b.rLo ∧ i ≤ 4096 ∧ (i:ℚ)^2*b.T ≤ 4096^2*b.q))
    (b.area (lowerPi*b.q) (lowerPi*b.T) (F i / (1000000:ℚ)))

def grown (b : Box) (F : ℕ → ℕ) : Cut :=
  let i := 4096*b.middleGrown / b.largeGrown
  ifValid (forbiddenTriple h₀ b.middle b.large b.small &&
    forbiddenTriple h₀ b.large b.large b.small &&
    growTest b.middle b.small && growTest b.large b.small &&
    decide (0 < b.u ∧ b.u ≤ b.v ∧ b.u^2 ≤ (b.middle+b.small)^2-(b.small+h₀)^2 ∧
      b.v^2 ≤ (b.large+b.small)^2-(b.small+h₀)^2 ∧ i ≤ 4096 ∧ (i:ℚ)*b.v ≤ 4096*b.u) &&
    (decide (b.u ≤ b.middle) || forbiddenTriple h₀ b.middle b.middle b.small))
    (b.area (lowerPi*b.u^2) (lowerPi*b.v^2) (F i / (1000000:ℚ)))

def gain (b : Box) : ℚ := if 144*b.q ≤ b.T then 0.22 else 0.16

def collar (b : Box) : Cut :=
  ifValid (decide (0 < b.q ∧ 64*b.q ≤ b.T))
    (b.area (lowerD*b.q) (lowerPi*b.T + b.gain*lowerPi*b.middle*b.large) 1)

def cuts (b : Box) (F : ℕ → ℕ) : List Cut :=
  [⟨0,1⟩,⟨-1,-1⟩,b.primal,b.forced,b.packing,b.effective,b.regular F,b.grown F,b.collar]

def check (b : Box) (F : ℕ → ℕ) : Bool :=
  b.countTest && b.rowTest && b.lowerTest && inconsistent (b.cuts F)

private theorem area_sound {b : Box} {a w c : ℚ} {X A W C δ : ℝ}
    (hk : (b.k:ℝ) ≤ b.n) (hx : 0 ≤ X) (hδ : 0 ≤ δ)
    (ha : (a:ℝ) = δ*A) (hw : (w:ℝ) ≤ δ*W) (hc : δ*C ≤ (c:ℝ))
    (h : AreaCut b.k b.n b.N X A W C) : (b.area a w c).holds X := by
  have h₁ : 0 ≤ (b.n:ℝ)-b.k := sub_nonneg.mpr hk
  unfold AreaCut at h
  unfold Cut.holds area
  push_cast
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_left h hδ, mul_le_mul_of_nonneg_right hw (mul_nonneg h₁ hx),
    mul_le_mul_of_nonneg_right hc h₁]


private theorem grow_sound {a b : ℚ} (h : growTest a b = true) :
    (a:ℝ)+h₀ < grownRadius a b h₀ := by
  obtain ⟨ha,hb,hq⟩ := of_decide_eq_true h
  unfold grownRadius
  apply Real.lt_sqrt_of_sq_lt
  exact_mod_cast hq

private theorem growth_cap {a b v : ℚ} (h : v^2 ≤ (a+b)^2-(b+h₀)^2) :
    (v:ℝ) ≤ grownRadius a b h₀ := Real.le_sqrt_of_sq_le (by exact_mod_cast h)

private theorem growth_upper {a b : ℚ} {R : ℝ}
    (h : growTest a b = true) (hR : (a:ℝ) ≤ R) :
    R+h₀ < grownRadius R b h₀ ∧ grownRadius a b h₀ ≤ grownRadius R b h₀ := by
  obtain ⟨ha,hb,hq⟩ := of_decide_eq_true h
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : (h₀:ℝ) < b := by exact_mod_cast hb
  have hc : 0 < (b:ℝ) := by linarith [show 0 < (h₀:ℝ) by norm_num [h₀]]
  have hq' : ((a:ℝ)+h₀)^2 < ((a:ℝ)+b)^2-((b:ℝ)+h₀)^2 := by exact_mod_cast hq
  unfold grownRadius
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    nlinarith only [hq',mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hb'.le)]
  · exact Real.sqrt_le_sqrt (by nlinarith only [hR,ha',hc])

private theorem q_nonneg (b : Box) : 0 ≤ (b.q:ℝ) := by unfold q; positivity
private theorem T_nonneg (b : Box) : 0 ≤ (b.T:ℝ) := by unfold T; positivity
private theorem q_le_T (b : Box) : b.q ≤ b.T := by
  unfold q T
  gcongr
  exact le_max_right _ _

private theorem rad_bounds {b : Box} {s r R : ℝ} (hs : 0 < s) (hr : s < r)
    (hR : r < R) (h : b.Contains s r R) (hl : b.lowerTest = true) :
    (b.small:ℝ) ≤ s ∧ (b.q:ℝ) ≤ r^2 ∧ (b.T:ℝ) ≤ R^2 ∧
      (b.middle:ℝ) ≤ r ∧ (b.large:ℝ) ≤ R := by
  have hr' := hs.trans hr
  have hR' := hr'.trans hR
  have hq : (b.q:ℝ) ≤ r^2 := by
    unfold q
    push_cast
    linarith [h.2.2.1]
  have hT : (b.T:ℝ) ≤ R^2 := by
    unfold T
    rw [Rat.cast_div,Rat.cast_natCast,Nat.cast_max,Rat.cast_ofNat]
    apply div_le_iff₀ (by norm_num) |>.mpr
    exact max_le (by linarith [h.2.2.2.2.1]) (by linarith [h.2.2.1,pow_le_pow_left₀ hr'.le hR.le 2])
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true hl
  refine ⟨?_,hq,hT,le_of_sq_le_sq ?_ hr'.le,le_of_sq_le_sq ?_ hR'.le⟩
  · unfold small
    push_cast
    linarith [h.1]
  · exact le_trans (by exact_mod_cast h₁) hq
  · exact le_trans (by exact_mod_cast h₂) hT


private theorem florian_cut {b : Box} {X u v : ℝ} {q t : ℚ} {F : ℕ → ℕ} {i : ℕ}
    (hF : FlorianUpper F) (hi : i ≤ 4096) (hk : (b.k:ℝ) ≤ b.n) (hx : 0 ≤ X)
    (hu : 0 < u) (huv : u ≤ v) (h₁ : (q:ℝ) = u^2) (h₂ : (t:ℝ) = v^2)
    (h₃ : (i:ℝ)/4096 ≤ u/v)
    (h : AreaCut b.k b.n b.N X (π*u^2) (π*v^2) (florian (u/v))) :
    (b.area (lowerPi*q) (lowerPi*t) (F i/(1000000:ℚ))).holds X := by
  have hv := hu.trans_le huv
  have hπ : 0 < (lowerPi:ℝ) := by norm_num [lowerPi]
  have hδ : 0 ≤ (lowerPi:ℝ)/π := by positivity
  have hδ' : (lowerPi:ℝ)/π ≤ 1 := (div_le_one Real.pi_pos).mpr pi_bound
  have hF' := hF i hi (u/v) (by positivity) h₃ ((div_le_one hv).mpr huv)
  apply area_sound hk hx hδ _ _ _ h
  · rw [Rat.cast_mul,h₁]
    field_simp
  · rw [Rat.cast_mul,h₂]
    field_simp
    exact le_rfl
  · push_cast
    exact (mul_le_mul_of_nonneg_left hF' hδ).trans (mul_le_of_le_one_left (by positivity) hδ')

private theorem regular_sound {b : Box} {s r R X : ℝ} {F : ℕ → ℕ}
    (hf : FlorianUpper F) (hk : (b.k:ℝ) ≤ b.n) (hx : 0 ≤ X)
    (hq : (b.q:ℝ) ≤ r^2) (hT : (b.T:ℝ) ≤ R^2) (hr : 0 < r) (hR : 0 < R)
    (ht : AreaTests s r R b.k b.n b.N X) : (b.regular F).holds X := by
  unfold regular
  apply ifValid_sound
  intro h
  obtain ⟨h₁,hi,h₃⟩ := of_decide_eq_true h
  have hq' : 0 < (b.q:ℝ) := by unfold q; positivity
  have hT' : 0 < (b.T:ℝ) := hq'.trans_le (by exact_mod_cast b.q_le_T)
  let u := √(b.q:ℝ)
  let v := √(b.T:ℝ)
  have hu : 0 < u := Real.sqrt_pos.mpr hq'
  have hv : 0 < v := Real.sqrt_pos.mpr hT'
  have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast b.q_le_T)
  have hu' : u^2 = (b.q:ℝ) := Real.sq_sqrt hq'.le
  have hv' : v^2 = (b.T:ℝ) := Real.sq_sqrt hT'.le
  apply florian_cut hf hi hk hx hu huv hu'.symm hv'.symm _ (ht.regular u v hu huv
    (le_of_sq_le_sq (hu'.trans_le hq) hr.le) (le_of_sq_le_sq (hv'.trans_le hT) hR.le))
  rw [div_le_div_iff₀ (by norm_num) hv]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,hu',hv']
  rw [mul_comm (b.q:ℝ)]
  exact_mod_cast h₃

private theorem grown_sound {b : Box} {s r R X : ℝ} {F : ℕ → ℕ}
    (hf : FlorianUpper F) (hk : (b.k:ℝ) ≤ b.n) (hx : 0 ≤ X)
    (hs : (b.small:ℝ) ≤ s) (hr : (b.middle:ℝ) ≤ r) (hR : (b.large:ℝ) ≤ R)
    (ht : AreaTests s r R b.k b.n b.N X) : (b.grown F).holds X := by
  unfold grown
  apply ifValid_sound
  intro h
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hg⟩,hg'⟩,hu,huv,hu',hv',hi,hq⟩,hmid⟩ := h
  have hu₀ : 0 < (b.u:ℝ) := by exact_mod_cast hu
  have huv₀ : (b.u:ℝ) ≤ b.v := by exact_mod_cast huv
  have hv₀ : 0 < (b.v:ℝ) := hu₀.trans_le huv₀
  have h' : Growth s r R b.u b.v := by
    refine ⟨b.middle,b.large,b.small,hr,hR,hs,ha,hb,grow_sound hg,grow_sound hg',
      growth_cap hu',growth_cap hv',?_⟩
    exact hmid.imp (fun h => (show (b.u:ℝ) ≤ b.middle by exact_mod_cast h).trans hr) id
  apply florian_cut hf hi hk hx hu₀ huv₀ (by push_cast; rfl) (by push_cast; rfl) _
    (ht.grown _ _ hu₀ huv₀ h')
  rw [div_le_div_iff₀ (by norm_num) hv₀]
  rw [mul_comm (b.u:ℝ)]
  exact_mod_cast hq


private theorem scale_bound :
    (lowerPi:ℝ) ≤ ((lowerD:ℝ)/(2*√3))*π := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have ht : √(3:ℝ) ≤ 1.73205081 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  norm_num [lowerD,lowerPi]
  linarith [Real.pi_gt_d20]

private theorem collar_sound {b : Box} {s r R X : ℝ}
    (hk : (b.k:ℝ) ≤ b.n) (hx : 0 ≤ X)
    (hq : (b.q:ℝ) ≤ r^2) (hT : (b.T:ℝ) ≤ R^2) (hr : 0 < r) (hR : 0 < R)
    (hl : b.lowerTest = true) (ht : AreaTests s r R b.k b.n b.N X) : b.collar.holds X := by
  unfold collar
  apply ifValid_sound
  intro h
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  have hq' : 0 < (b.q:ℝ) := by exact_mod_cast h₁
  have hT' : 0 < (b.T:ℝ) := hq'.trans_le (by exact_mod_cast b.q_le_T)
  let u := √(b.q:ℝ)
  let v := √(b.T:ℝ)
  have hu : 0 < u := Real.sqrt_pos.mpr hq'
  have hv : 0 < v := Real.sqrt_pos.mpr hT'
  have hu' : u^2 = (b.q:ℝ) := Real.sq_sqrt hq'.le
  have hv' : v^2 = (b.T:ℝ) := Real.sq_sqrt hT'.le
  have huv : 8*u ≤ v := by
    apply le_of_sq_le_sq _ hv.le
    rw [mul_pow,hu',hv',show (8:ℝ)^2 = 64 by norm_num]
    exact_mod_cast h₂
  have hg : (b.gain:ℝ) = if 12*u ≤ v then 0.22 else 0.16 := by
    have hcond : 144*b.q ≤ b.T ↔ 12*u ≤ v := by
      rw [← sq_le_sq₀ (by positivity) hv.le,mul_pow,hu',hv',show (12:ℝ)^2 = 144 by norm_num]
      exact_mod_cast Iff.rfl
    unfold gain
    simp only [hcond]
    split <;> norm_num
  have hg' : (if 12*u ≤ v then 0.22*u/v else 0.16*u/v) = (b.gain:ℝ)*u/v := by
    rw [hg]
    split <;> rfl
  have hgain : 0 ≤ (b.gain:ℝ) := by rw [hg]; split <;> norm_num
  have hπ : 0 < (lowerPi:ℝ) := by norm_num [lowerPi]
  have hd : 0 < (lowerD:ℝ) := by norm_num [lowerD]
  have hδ : 0 ≤ (lowerD:ℝ)/(2*√3) := by positivity
  have hδ' : (lowerD:ℝ)/(2*√3) ≤ 1 := (div_le_one (by positivity)).mpr d_bound
  apply area_sound hk hx hδ _ _ _ (ht.collar u v hu huv
    (le_of_sq_le_sq (hu'.trans_le hq) hr.le) (le_of_sq_le_sq (hv'.trans_le hT) hR.le))
  · rw [Rat.cast_mul,← hu']
    field_simp
  · push_cast
    have hmid : (b.middle:ℝ) ≤ u :=
      le_of_sq_le_sq (by rw [hu']; exact_mod_cast (of_decide_eq_true hl).1) hu.le
    have hbig : (b.large:ℝ) ≤ v :=
      le_of_sq_le_sq (by rw [hv']; exact_mod_cast (of_decide_eq_true hl).2) hv.le
    have hmid' : 0 ≤ (b.middle:ℝ) := by unfold middle; positivity
    have hbig' : 0 ≤ (b.large:ℝ) := by unfold large; positivity
    rw [← hv',hg']
    calc
      _ ≤ (lowerPi:ℝ)*v^2+(b.gain:ℝ)*lowerPi*u*v := by gcongr
      _ = (lowerPi:ℝ)*(v^2+(b.gain:ℝ)*u*v) := by ring
      _ ≤ ((lowerD:ℝ)/(2*√3))*π*(v^2+(b.gain:ℝ)*u*v) :=
        mul_le_mul_of_nonneg_right scale_bound (by positivity)
      _ = _ := by field_simp
  · rw [Rat.cast_one,mul_one]
    exact hδ'


private theorem effective_sound {b : Box} {s R X : ℝ}
    (hs : (b.small:ℝ) ≤ s) (hR : (b.large:ℝ) ≤ R) (hx : 0 ≤ X)
    (ht : ∀ a c : ℚ, (a:ℝ) ≤ R → (c:ℝ) ≤ s →
      forbiddenTriple (707107/1000000) a a c = true →
      R+707107/1000000 < grownRadius R c (707107/1000000) →
      2*√3*(grownRadius R c (707107/1000000))^2*X ≤ 322) :
    b.effective.holds X := by
  unfold effective
  apply ifValid_sound
  intro h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hg⟩,hv⟩ := h
  obtain ⟨h₁,h₂⟩ := growth_upper hg hR
  have hp := ht b.large b.small hR hs ha (by simpa only [h₀,Rat.cast_div,Rat.cast_ofNat] using h₁)
  have hv' := (growth_cap hv).trans h₂
  have hv₀ : 0 ≤ (b.v:ℝ) := by unfold v; positivity
  have hD : 0 ≤ (lowerD:ℝ) := by norm_num [lowerD]
  unfold Cut.holds
  push_cast
  have h₃ : (lowerD:ℝ)*(b.v:ℝ)^2*X ≤ 2*√3*(grownRadius R b.small h₀)^2*X := by gcongr; exact d_bound
  simp only [h₀,Rat.cast_div,Rat.cast_ofNat] at h₃
  linarith only [hp,h₃]

private theorem cuts_sound {b : Box} {s r R X : ℝ} {F : ℕ → ℕ}
    (hf : FlorianUpper F) (hk : (b.k:ℝ) ≤ b.n) (hs : 0 < s) (hr : s < r) (hR : r < R)
    (hc : b.Contains s r R) (hl : b.lowerTest = true)
    (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hp : 322-(b.n:ℝ) ≤ (b.N-(b.n:ℝ)-b.budget*((b.n:ℝ)-b.k))*X)
    (hpack : 2*√3*R^2*X ≤ 322)
    (he : ∀ a c : ℚ, (a:ℝ) ≤ R → (c:ℝ) ≤ s →
      forbiddenTriple (707107/1000000) a a c = true →
      R+707107/1000000 < grownRadius R c (707107/1000000) →
      2*√3*(grownRadius R c (707107/1000000))^2*X ≤ 322)
    (ht : AreaTests s r R b.k b.n b.N X) : ∀ c ∈ b.cuts F, c.holds X := by
  obtain ⟨hs₀,hq,hT,hr₀,hR₀⟩ := rad_bounds hs hr hR hc hl
  have hr' := hs.trans hr
  have hR' := hr'.trans hR
  intro c hc'
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc'
  rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [Cut.holds] using hx
  · simp [Cut.holds]
    linarith
  · simpa only [primal,Cut.holds,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_mul] using hp
  · unfold forced
    apply ifValid_sound
    intro h
    simp [Cut.holds,ht.forced b.large b.small hR₀ hs₀ h]
  · have hD : 0 ≤ (lowerD:ℝ) := by norm_num [lowerD]
    have h₁ := b.T_nonneg
    have h₂ : (lowerD:ℝ)*(b.T:ℝ)*X ≤ 2*√3*R^2*X := by gcongr; exact d_bound
    unfold packing Cut.holds
    push_cast
    linarith only [hpack,h₂]
  · exact effective_sound hs₀ hR₀ hx he
  · exact regular_sound hf hk hx hq hT hr' hR' ht
  · exact grown_sound hf hk hx hs₀ hr₀ hR₀ ht
  · exact collar_sound hk hx hq hT hr' hR' hl ht


theorem sound {b : Box} {s r R : ℝ} {F : ℕ → ℕ}
    (hf : FlorianUpper F) (hs : 0 < s) (hr : s < r) (hR : r < R) (hc : b.Contains s r R)
    (hm : ∀ w, b.row = some w → w ∈ boundaryRows) (hb : b.check F = true) :
    ∃ t : Profile s r R, t.p = 0 ∨ ∃ w ∈ boundaryRows, w.applies s r R ∧
      t.p ≤ w.p ∧ R+s+(w.height:ℝ)/1000 ≤ t.D := by
  simp only [check,Bool.and_eq_true] at hb
  obtain ⟨⟨⟨hcap,hrow⟩,hl⟩,hbad⟩ := hb
  obtain ⟨hk,hn,hN,hkn⟩ := count_sound hs hc hcap
  obtain ⟨ha,hp⟩ := row_sound hs (hs.trans hr) ((hs.trans hr).trans hR) hc hrow hm
  refine ⟨⟨b.k,b.n,b.N,b.budget,b.reach s R,hk,hn,hN,hkn,ha,by positivity,?_⟩,hp⟩
  intro X hx hx' hpr hpack he ht
  exact inconsistent_sound hbad (cuts_sound hf hkn hs hr hR hc hl hx hx' hpr hpack he ht)

end Box

/-- The integer grid only needs the cells that can contain an ordered
triple of radii. The upper endpoints of all boxes are excluded. -/
def CoversGrid (boxes : List Box) : Prop :=
  ∀ s r R : ℕ, s < 3800 → r ≤ R → 100*16384 ≤ R → R < 75^2*16384 →
    s^2*16384 ≤ (r+1)*1000000 →
    ∃ b ∈ boxes, b.Covers s r R

structure TableChecks : Prop where
  data : ∃ (F : ℕ → ℕ) (boxes : List Box), FlorianUpper F ∧
    CoversGrid boxes ∧ ∀ b ∈ boxes, b.check F = true ∧ ∀ w, b.row = some w → w ∈ boundaryRows

theorem tables_of_checks (tests : TableChecks) : Tables := by
  intro s r R hs hr hR h₀ h₁ h₂ _ _ _ _
  obtain ⟨F,boxes,hf,hcover,hchecks⟩ := tests.data
  have hr' := hs.trans hr
  have hR' := hr'.trans hR
  have hs' : ⌊1000*s⌋₊ < 3800 := (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith)
  have hq : ⌊16384*r^2⌋₊ ≤ ⌊16384*R^2⌋₊ :=
    Nat.floor_mono (by gcongr)
  have hR₀ : 100*16384 ≤ ⌊16384*R^2⌋₊ := Nat.le_floor (by norm_num; nlinarith)
  have hR₁ : ⌊16384*R^2⌋₊ < 75^2*16384 :=
    (Nat.floor_lt (by positivity)).mpr (by norm_num; nlinarith)
  have hq' : ⌊1000*s⌋₊^2*16384 ≤ (⌊16384*r^2⌋₊+1)*1000000 := by
    have h₃ : (⌊1000*s⌋₊:ℝ) ≤ 1000*s := Nat.floor_le (by positivity)
    have h₄ : 16384*r^2 < (⌊16384*r^2⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
    have h₅ := pow_le_pow_left₀ (by positivity) h₃ 2
    have h₆ := pow_le_pow_left₀ hs.le hr.le 2
    exact_mod_cast (show (⌊1000*s⌋₊:ℝ)^2*16384 ≤ ((⌊16384*r^2⌋₊:ℝ)+1)*1000000 by
      nlinarith only [h₄,h₅,h₆])
  obtain ⟨b,hb,hbc⟩ := hcover _ _ _ hs' hq hR₀ hR₁ hq'
  obtain ⟨hc,hm⟩ := hchecks b hb
  exact b.sound hf hs hr hR (Box.contains hs hbc) hm hc

end
end GlobalOptimality.Initial
