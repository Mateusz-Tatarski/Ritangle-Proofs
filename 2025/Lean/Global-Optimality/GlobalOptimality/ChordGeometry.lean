import GlobalOptimality.FourIndices
import GlobalOptimality.Directions

/-! # Transfer of numerical chord and direction checks to an arrangement

The numerical hypotheses use only radii, the normalized centre and
the four ordered indices. Every lattice point in the checks is lifted
to a site of the given arrangement.
-/

namespace GlobalOptimality
namespace FourIndices

open FourDirections StraightRows FourChords

variable {A : Arrangement} {C : Candidate A}
variable {I : Indices (A.radius C.largest) (A.radius C.smallest)}

def OnGrid (n : ℝ) (p : ℂ) : Prop :=
  (∃ k : ℤ, p.re-n = k) ∧ (∃ j : ℤ, p.im-n = j)

private theorem Placement.site (P : Placement C I) {p : ℂ} (hp : OnGrid I.n p) :
    ∃ e : DiscAddress P.B, dist (p - point I.x I.y)
      (e.position - P.B.centre P.D.largest) ≤ e.size := by
  obtain ⟨⟨k,hk⟩,⟨j,hj⟩⟩ := hp
  obtain ⟨m,hm⟩ := P.grid_m
  obtain ⟨l,hl⟩ := P.grid_l
  obtain ⟨e,he⟩ := P.B.covered_by_address (k+m) (j+l)
  have h : p - point I.x I.y = grid (k+m) (j+l) - P.B.centre P.D.largest := by
    apply Complex.ext
    · simp [grid,point,P.centre_x]; linarith
    · simp [grid,point,P.centre_y]; linarith
  exact ⟨e,by rw [h,dist_sub_right]; exact he⟩

private theorem Placement.owner_cap (P : Placement C I) (H : Band C)
    {e : DiscAddress P.B} {x : ℂ}
    (hx : A.radius C.largest < ‖x‖) (hx' : ‖x‖ ≤ A.radius C.largest+1.38)
    (hc : dist x (e.position - P.B.centre P.D.largest) ≤ e.size) :
    e.size = A.radius C.smallest ∨ e.size = A.radius C.middle := by
  let d : DiscAddress P.B := ⟨P.D.largest,0,0⟩
  have hd : d.position = P.B.centre P.D.largest := by simp [d, DiscAddress.position]
  have hdr : d.size = A.radius C.largest := P.radius
  have hne : d ≠ e := by
    intro he
    rw [← he,hd,sub_self,dist_zero_right,hdr] at hc
    exact hx.not_ge hc
  rcases P.D.sizes e.index with h | h | h
  · exact Or.inl (h.trans P.small)
  · exact Or.inr (h.trans P.middle)
  · have hR := H.lower
    have hmin (i : Fin P.B.orbitCount) : 0.707 ≤ P.B.radius i := by
      have hs : 0.707 ≤ A.radius C.smallest := by
        refine le_trans ?_ H.small
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      rcases P.D.sizes i with hi | hi | hi
      · exact hs.trans_eq (hi.trans P.small).symm
      · exact hs.trans (C.first.le.trans_eq (hi.trans P.middle).symm)
      · exact hs.trans ((C.first.trans C.second).le.trans_eq (hi.trans P.radius).symm)
    have her : e.size = A.radius C.largest := h.trans P.radius
    have hgap := P.B.large_gap (by linarith : 200 ≤ A.radius C.largest) hmin hdr her hne
    have hnorm := norm_le_insert' (e.position - P.B.centre P.D.largest) x
    rw [← dist_eq_norm (e.position - P.B.centre P.D.largest) x,dist_comm _ x] at hnorm
    have hdist : dist d.position e.position ≤ 2*A.radius C.largest+1.38 := by
      rw [hd,dist_comm,dist_eq_norm]
      linarith
    nlinarith [pow_le_pow_left₀ dist_nonneg hdist 2]

/-- Local coordinates and geometric radii for a finite family of sites.
A family can be extended by repeating its endpoints. -/
structure DirectionInput (R r s n x y : ℝ) (T : Table) where
  sites : ℕ → ℂ
  sign : ℝ
  unit : sign^2 = 1
  grid : ∀ i, OnGrid n (sites i)
  exterior : ∀ i, R < ‖(sign:ℂ)*(sites i - point x y)‖
  height : ∀ i, ‖(sign:ℂ)*(sites i - point x y)‖ ≤ R+(T.height i:ℝ)
  high : ∀ i, (T.height i:ℝ) ≤ 0.779
  above : ∀ i, 12 ≤ ((sign:ℂ)*(sites i - point x y)).im
  minimum : 0.78 ≤ s
  maximum : r ≤ 11.5
  minSmall : (T.minimum false:ℝ) ≤ s
  maxSmall : s ≤ (T.maximum false:ℝ)
  minMiddle : (T.minimum true:ℝ) ≤ r
  maxMiddle : r ≤ (T.maximum true:ℝ)
  lower : (T.L:ℝ) ≤ R
  upper : R ≤ (T.U:ℝ)
  order : ∀ i j, i < j → 0 ≤ wedge ((sign:ℂ)*(sites i - point x y)) ((sign:ℂ)*(sites j - point x y))
  gaps : ∀ i j, i < j →
    let D := dist (radialProjection R ((sign:ℂ)*(sites i - point x y))) (radialProjection R ((sign:ℂ)*(sites j - point x y)))
    D ≤ 25 ∧ (T.lo i j:ℝ) ≤ D ∧ D*(1+D^2/(22*R^2)) ≤ (T.hi i j:ℝ) ∧
      (T.lo j i:ℝ) ≤ -(T.hi i j:ℝ) ∧ -(T.lo i j:ℝ) ≤ (T.hi j i:ℝ)
  reflexive : ∀ i, (T.lo i i:ℝ) ≤ 0 ∧ 0 ≤ (T.hi i i:ℝ)

private theorem argument_order {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im)
    (h : 0 ≤ wedge x y) : y.arg ≤ x.arg := by
  by_contra! harg
  have h₁ : -Real.pi < x.arg-y.arg := by
    have hpos : 0 < x.arg := by
      have hsin : 0 < Real.sin x.arg := by
        rw [Complex.sin_arg]
        exact div_pos hx (norm_pos_iff.mpr (by intro he; rw [he] at hx; simp at hx))
      have h₀ := Complex.arg_nonneg_iff.mpr hx.le
      by_contra! h'
      rw [show x.arg = 0 by linarith, Real.sin_zero] at hsin
      exact hsin.false
    linarith [Complex.arg_le_pi y]
  have h₂ := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr harg) h₁
  have h₃ : 0 < ‖x‖ := norm_pos_iff.mpr (by intro he; rw [he] at hx; simp at hx)
  have h₄ : 0 < ‖y‖ := norm_pos_iff.mpr (by intro he; rw [he] at hy; simp at hy)
  have h₅ := mul_neg_of_pos_of_neg (mul_pos h₃ h₄) h₂
  rw [Real.sin_sub] at h₅
  unfold wedge at h
  linarith only [h,h₅,
    congrArg₂ (· * ·) (Complex.norm_mul_sin_arg x) (Complex.norm_mul_cos_arg y),
    congrArg₂ (· * ·) (Complex.norm_mul_cos_arg x) (Complex.norm_mul_sin_arg y)]


theorem Placement.directions (P : Placement C I) (H : Band C)
    {T : Table} (w : DirectionInput (A.radius C.largest) (A.radius C.middle)
        (A.radius C.smallest) I.n I.x I.y T) :
    ∃ v : Data (A.radius C.largest), T.Covers v := by
  let R := A.radius C.largest
  let x (i : ℕ) := (w.sign:ℂ)*(w.sites i - point I.x I.y)
  have hsign : ‖(w.sign:ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_antisymm (le_of_sq_le_sq (by rw [sq_abs,w.unit]; norm_num) (by norm_num))
      (le_of_sq_le_sq (by rw [sq_abs,w.unit]; norm_num) (abs_nonneg _))
  have hnorm (i : ℕ) : ‖x i‖ = ‖w.sites i-point I.x I.y‖ := by dsimp [x]; rw [norm_mul,hsign,one_mul]
  let d : DiscAddress P.B := ⟨P.D.largest,0,0⟩
  have hd : d.position = P.B.centre P.D.largest := by simp [d,DiscAddress.position]
  have hdr : d.size = R := P.radius
  choose e hc using fun i => P.site (w.grid i)
  have hs (i : ℕ) : (e i).size = A.radius C.smallest ∨ (e i).size = A.radius C.middle :=
    P.owner_cap H (by rw [← hnorm]; exact w.exterior i)
      (by rw [← hnorm]; exact (w.height i).trans (by linarith [w.high i])) (hc i)
  have hne (i : ℕ) : d ≠ e i := by
    intro he
    have h := hc i
    rw [← he,hd,sub_self,dist_zero_right,hdr] at h
    exact (w.exterior i).not_ge ((hnorm i).trans_le h)
  have hsep (i : ℕ) : R+(e i).size ≤ ‖(e i).position-P.B.centre P.D.largest‖ := by
    rw [← hdr, ← hd, ← dist_eq_norm, dist_comm]
    exact DiscAddress.separation (hne i)
  have hmin (i : ℕ) : 0.78 ≤ (e i).size := by
    rcases hs i with h | h
    · exact w.minimum.trans_eq h.symm
    · exact (w.minimum.trans C.first.le).trans_eq h.symm
  have hmax (i : ℕ) : (e i).size ≤ 11.5 := by
    rcases hs i with h | h
    · exact h.trans_le (C.first.le.trans w.maximum)
    · exact h.trans_le w.maximum
  let y (i : ℕ) := (w.sign:ℂ)*((e i).position-P.B.centre P.D.largest)
  have hc' (i : ℕ) : dist (x i) (y i) ≤ (e i).size := by
    dsimp [x,y]
    rw [dist_eq_norm,← mul_sub,norm_mul,hsign,one_mul,← dist_eq_norm]
    exact hc i
  let s (i : ℕ) : Local R :=
    { site := x i
      centre := y i
      size := (e i).size
      minimum := hmin i
      maximum := hmax i
      above := (by norm_num : (0:ℝ) ≤ 12).trans (w.above i)
      above' := by
        have h := pow_le_pow_left₀ dist_nonneg (hc' i) 2
        rw [dist_sq_coordinates] at h
        have ha := w.above i
        have hb := hmax i
        have hf := hmin i
        change 0 ≤ (y i).im
        by_contra! hn
        nlinarith [sq_nonneg ((x i).re-(y i).re)]
      exterior := (w.exterior i).le
      height := (w.height i).trans (add_le_add_right (w.high i) _)
      separation := by dsimp [y]; rw [norm_mul,hsign,one_mul]; exact hsep i
      coverage := hc' i }
  let k (i : ℕ) : Bool := decide ((e i).size = A.radius C.middle)
  have hk (i : ℕ) : (s i).size =
      if k i then A.radius C.middle else A.radius C.smallest := by
    unfold k
    rcases hs i with h | h
    · have h' : ¬ (e i).size = A.radius C.middle := by rw [h]; exact C.first.ne
      simp [s,h]
    · simp [h,s]
  have horder (i j : ℕ) (h : i < j) : (x j).arg ≤ (x i).arg :=
    argument_order ((show (0:ℝ) < 12 by norm_num).trans_le (w.above i)) ((show (0:ℝ) < 12 by norm_num).trans_le (w.above j))
      (w.order i j h)
  let v : Data R :=
    { sites := s
      kind := k
      kind_eq := by
        intro i j h
        change y i = y j at h
        dsimp [y] at h
        have hsg : (w.sign:ℂ) ≠ 0 := by intro h; rw [h,norm_zero] at hsign; norm_num at hsign
        have h := mul_left_cancel₀ hsg h
        have he : e i = e j := by
          by_contra h'
          have hsep := DiscAddress.separation h'
          have heq := sub_left_inj.mp h
          rw [heq,dist_self] at hsep
          linarith [hmin i,hmin j]
        simp [k,he]
      separation := by
        intro i j
        by_cases h : e i = e j
        · left; simp [s,y,h]
        right
        change (e i).size + (e j).size ≤ dist (y i) (y j)
        dsimp [y]
        rw [dist_eq_norm,← mul_sub,norm_mul,hsign,one_mul,← dist_eq_norm,dist_sub_right]
        exact DiscAddress.separation h
      order := horder }
  have hgap (i j : ℕ) (h : i < j) :
      (T.lo i j:ℝ) ≤ R*((x i).arg-(x j).arg) ∧ R*((x i).arg-(x j).arg) ≤ (T.hi i j:ℝ) ∧
      (T.lo j i:ℝ) ≤ R*((x j).arg-(x i).arg) ∧ R*((x j).arg-(x i).arg) ≤ (T.hi j i:ℝ) := by
    obtain ⟨hD,hlo,hhi,hlo',hhi'⟩ := w.gaps i j h
    have hx : 0 < ‖x i‖ := (by linarith [H.lower] : 0 < A.radius C.largest).trans (w.exterior i)
    have hy : 0 < ‖x j‖ := (by linarith [H.lower] : 0 < A.radius C.largest).trans (w.exterior j)
    have h₁ := arc_comparison H.lower hx hy (s i).above (s j).above hD
    rw [abs_of_nonneg (sub_nonneg.mpr (horder i j h))] at h₁
    exact ⟨hlo.trans h₁.1,h₁.2.trans hhi,by linarith [h₁.2],by linarith [h₁.1]⟩
  refine ⟨v,⟨w.lower,w.upper,H.lower,?_,?_,w.height,?_,?_⟩⟩
  · intro i
    change (T.minimum (k i):ℝ) ≤ (s i).size
    rw [hk]
    cases k i
    · exact w.minSmall
    · exact w.minMiddle
  · intro i
    change (s i).size ≤ (T.maximum (k i):ℝ)
    rw [hk]
    cases k i
    · exact w.maxSmall
    · exact w.maxMiddle
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hgap i j h).1
    · simp only [sub_self,mul_zero]; exact (w.reflexive i).1
    · exact (hgap j i h).2.2.1
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hgap i j h).2.1
    · simp only [sub_self,mul_zero]; exact (w.reflexive i).2
    · exact (hgap j i h).2.2.2

/-- The numerical directional check speaks only about the selected
coordinates, table and finite substitution trace. -/
def DirectionCheck (R r s : ℝ) (I : Indices R s) : Prop :=
  ∃ (T : Table) (J : State) (z : ℕ) (ps : List Action),
    Nonempty (DirectionInput R r s I.n I.x I.y T) ∧
    (∀ i a, T.initValid J i a = true) ∧ T.verify J z ps = true

theorem Placement.direction_impossible (P : Placement C I) (H : Band C)
    (test : DirectionCheck (A.radius C.largest) (A.radius C.middle) (A.radius C.smallest) I) :
    False := by
  obtain ⟨T,J,z,ps,⟨w⟩,hinit,hverify⟩ := test
  obtain ⟨v,hc⟩ := P.directions H w
  exact Table.verify_sound hc (Table.initSound hc hinit) hverify


/-- One selected lattice line, represented by its coordinates and pitch.
The norm, span and determinant formulas only involve the numerical input. -/
structure LineInput (R n x y : ℝ) where
  sites : ℕ → ℂ
  w : ℝ
  u : ℝ
  v : ℝ
  pitch : 1 ≤ w
  above : 0 < v
  grid : ∀ i, OnGrid n (sites i)
  exterior : ∀ i, R < ‖sites i - point x y‖
  norm_sq : ∀ i, ‖sites i-point x y‖^2 = (u+i*w)^2+v^2
  span : ∀ i j, dist (sites i) (sites j)^2 = (((i:ℝ)-j)*w)^2
  order : ∀ j i, wedge (sites j-point x y) (sites i-point x y) = ((i:ℝ)-j)*w*v

private theorem Placement.line (P : Placement C I) (H : Band C)
    (q : LineInput (A.radius C.largest) I.n I.x I.y) :
    ∃ d : DiscAddress P.B, ∃ r : Line d q.w, d.size = A.radius C.largest ∧
      r.x = q.u ∧ r.y = q.v ∧ (∀ i, r.site i = q.sites i-point I.x I.y) ∧ (∀ i, d.size < ‖r.site i‖) ∧
      (∀ i, A.radius C.smallest ≤ (r.owner i).size) ∧
      (∀ i, ‖r.site i‖-d.size ≤ 1.38 → (r.owner i).size ≤ 14) ∧
      (∀ i, (r.owner i).size < 3.535 → (r.owner i).size ≤ A.radius C.smallest) := by
  let d : DiscAddress P.B := ⟨P.D.largest,0,0⟩
  have hd : d.position = P.B.centre P.D.largest := by simp [d,DiscAddress.position]
  have hdr : d.size = A.radius C.largest := P.radius
  choose e he using fun i => P.site (q.grid i)
  let r : Line d q.w := {
    site := fun i => q.sites i-point I.x I.y
    owner := e
    x := q.u
    y := q.v
    norm_sq := q.norm_sq
    span := fun i j => by rw [dist_sub_right]; exact q.span i j
    direction := q.order
    covers := by intro i; rw [hd]; exact he i }
  refine ⟨d,r,hdr,rfl,rfl,(fun i => rfl),(fun i => hdr.trans_lt (q.exterior i)),?_,?_,?_⟩
  · intro i
    rcases P.D.sizes (e i).index with h | h | h
    · exact (h.trans P.small).symm.le
    · exact C.first.le.trans_eq (h.trans P.middle).symm
    · exact (C.first.trans C.second).le.trans_eq (h.trans P.radius).symm
  · intro i hi
    have hx : ‖q.sites i-point I.x I.y‖ ≤ A.radius C.largest+1.38 := by
      change ‖q.sites i-point I.x I.y‖-d.size ≤ 1.38 at hi
      linarith
    rcases P.owner_cap H (q.exterior i) hx (he i) with h | h
    · exact h.trans_le (C.first.le.trans H.cap)
    · exact h.trans_le H.cap
  · intro i hi
    rcases P.D.sizes (e i).index with h | h | h
    · exact (h.trans P.small).le
    · exact (hi.not_ge (H.middle.trans_eq (h.trans P.middle).symm)).elim
    · exact (hi.not_ge ((H.middle.trans C.second.le).trans_eq (h.trans P.radius).symm)).elim

/-- A numerically certified first-owner exclusion. The first alternative
is the endpoint projection estimate. The second is the midpoint bound. -/
structure StartTest (L w b : ℝ) (h : ℕ → ℝ) where
  stop : ℕ
  radius : ℕ → ℝ
  start : radius 0 ≤ 3.535
  advance : ∀ i < stop, (∃ E F U V, Test L (radius i) b (h i) (h (i+1)) w E F U V) ∧
    (radius (i+1) ≤ radius i ∨
      ∃ X Y : ℝ, h 0 ≤ h (i+1) ∧ 0 ≤ X ∧ 0 ≤ Y ∧ 2*h 0 ≤ X^2 ∧ 2*h (i+1) ≤ Y^2 ∧
        0 < X+Y ∧ radius (i+1)*((1+h (i+1)/L)*(X+Y))^2 ≤ (((i:ℝ)+1)*w)^2-h (i+1)^2)
  last : 14 < radius stop
  endHeight : h stop ≤ 1.38

private theorem first_small {B : Arrangement} {d : DiscAddress B} {L w b : ℝ} {h : ℕ → ℝ}
    (r : Line d w) (T : StartTest L w b h) (_hL : 345 ≤ L) (hr : L ≤ d.size)
    (hw : 0 < w) (hout : ∀ i, d.size < ‖r.site i‖)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (hcap : ∀ i, ‖r.site i‖-d.size ≤ 1.38 → (r.owner i).size ≤ 14)
    (hsite : ∀ i, ‖r.site i‖ ≤ d.size+h i) : (r.owner 0).size < 3.535 := by
  by_contra! h₀
  have hstep (i : ℕ) (hi : i ≤ T.stop) : r.owner 0 = r.owner i ∧ T.radius i ≤ (r.owner i).size := by
    induction i with
    | zero => exact ⟨rfl,T.start.trans h₀⟩
    | succ i ih =>
      obtain ⟨⟨E,F,U,V,t⟩,hg⟩ := T.advance i hi
      have hprev := ih (by omega)
      have heq := r.same t hr i (i+1) (r.adj hw i) (hout _) (hout _) (hsite i) (hsite (i+1))
        hprev.2 (hmin _)
      refine ⟨hprev.1.trans heq,?_⟩
      rcases hg with h | ⟨X,Y,he,hX,hY,hX₂,hY₂,hXY,hcut⟩
      · exact (h.trans hprev.2).trans_eq (congrArg DiscAddress.size heq)
      · exact (r.forward i hr hw hout hmin (hsite 0) (hsite i) (hsite (i+1))
          t he hX hY hX₂ hY₂ hcut hXY hprev).2
  have h := hstep T.stop le_rfl
  exact T.last.not_ge (h.2.trans (hcap _ (by linarith [hsite T.stop,T.endHeight])))


/-- All n steps of a short row have the listed upper heights. A failed
middle step must be excluded by a spacing test involving the preceding
small centres. -/
structure PrefixTest (L w b S : ℝ) (h : ℕ → ℝ) where
  m : ℕ
  z : ℝ
  positive : 0 < z
  z_le : z ≤ b
  midpoint : 2*S*z < w^2/4+z^2
  bound : ∀ i < m, (h i+h (i+1))/2 ≤ z
  steps : ∀ i < m, (∃ E F U V, Test L 3.535 b (h (i+1)) (h i) w E F U V) ∨
    (∃ e E₀ E F D G, GapTest L w 3.535 b (h 0) e (h (i+1)) E₀ E F D G (i+1) ∧
      ∀ j ≤ i, h j ≤ e)
  separation : ∃ e E₀ E F D G, GapTest L w b b (h 0) e (h m) E₀ E F D G m ∧
    ∀ j < m, h j ≤ e

private theorem prefix_impossible {B : Arrangement} {d : DiscAddress B} {L w b S : ℝ} {h : ℕ → ℝ}
    (r : Line d w) (T : PrefixTest L w b S h) (hL : 345 ≤ L) (hr : L ≤ d.size)
    (hw : 0 < w) (hy : 0 < r.y) (hout : ∀ i, d.size < ‖r.site i‖)
    (hmin : ∀ i, b ≤ (r.owner i).size)
    (hclass : ∀ i, (r.owner i).size < 3.535 → (r.owner i).size ≤ S)
    (hsite : ∀ i, ‖r.site i‖ ≤ d.size+h i) (hfirst : (r.owner 0).size < 3.535) : False := by
  have hmid (i : ℕ) (hi : i < T.m) :
      (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤ (d.size+T.z)^2 := by
    have h₁ := r.norm_sq i
    have h₂ := r.norm_sq (i+1)
    have h₃ : 0 ≤ d.size+T.z := by linarith [T.positive]
    have h₄ : 0 ≤ (‖r.site i‖+‖r.site (i+1)‖)/2 := by positivity
    have h₅ := pow_le_pow_left₀ h₄
      (show (‖r.site i‖+‖r.site (i+1)‖)/2 ≤ d.size+T.z by
        linarith [T.bound i hi,hsite i,hsite (i+1)]) 2
    have h₆ := r.span i (i+1)
    have h₇ := dist_norm_norm_le (r.site i) (r.site (i+1))
    rw [Real.dist_eq,← dist_eq_norm] at h₇
    have h₈ := pow_le_pow_left₀ (abs_nonneg _) h₇ 2
    rw [sq_abs,h₆] at h₈
    push_cast at h₂ h₈ ⊢
    linarith only [h₁,h₂,h₅,h₈]
  have hne (i : ℕ) (hi : i < T.m) (hs : (r.owner i).size < 3.535) :
      r.owner i ≠ r.owner (i+1) :=
    r.distinct_owners hout hmin hmid T.positive T.z_le T.midpoint i hi (hclass i hs)
  have hsmall (j : ℕ) (hj : j ≤ T.m) : (r.owner j).size < 3.535 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => exact hfirst
      | succ i =>
        rcases T.steps i hj with ⟨E,F,U,V,t⟩ | ⟨e,E₀,E,F,D,G,t,he⟩
        · exact r.middle_step i hr hw hout hmin (hsite _) (hsite _) t (ih i (by omega) (by omega))
        · by_contra! hmidowner
          exact r.spacing t hL hr hy hout hmin hmidowner (hsite 0)
            (fun j hj => (hsite j).trans (add_le_add_right (he j (by omega)) _)) (hsite (i+1))
            (fun j hj => hne j (by omega) (ih j hj (by omega)))
  obtain ⟨e,E₀,E,F,D,G,t,he⟩ := T.separation
  exact r.spacing t hL hr hy hout hmin (hmin _) (hsite 0)
    (fun j hj => (hsite j).trans (add_le_add_right (he j hj) _)) (hsite T.m)
    (fun j hj => hne j hj (hsmall j hj.le))

structure ChordCheck (R s n x y : ℝ) where
  line : LineInput R n x y
  L : ℝ
  lower : 345 ≤ L
  upper : L ≤ R
  heights : ℕ → ℝ
  height : ∀ i, ‖line.sites i-point x y‖ ≤ R+heights i
  start : StartTest L line.w s heights
  steps : PrefixTest L line.w s s heights

theorem Placement.chord_impossible (P : Placement C I) (H : Band C)
    (w : ChordCheck (A.radius C.largest) (A.radius C.smallest) I.n I.x I.y) : False := by
  obtain ⟨d,r,hd,hx,hy,hsites,hout,hmin,hcap,hclass⟩ := P.line H w.line
  have hr : w.L ≤ d.size := w.upper.trans_eq hd.symm
  have hsite (i : ℕ) : ‖r.site i‖ ≤ d.size+w.heights i := by
    rw [hd,hsites]
    exact w.height i
  have hw : 0 < w.line.w := lt_of_lt_of_le (by norm_num) w.line.pitch
  have hfirst := first_small r w.start w.lower hr hw hout hmin hcap hsite
  exact prefix_impossible r w.steps w.lower hr hw (hy.symm ▸ w.line.above) hout hmin hclass hsite hfirst


/-- A centered row with a finite middle-owner sweep and a small-owner
test on a contiguous subrow. Both parities are allowed. -/
structure UpperCheck (R s n x y : ℝ) where
  line : LineInput R n x y
  L : ℝ
  lower : 345 ≤ L
  upper : L ≤ R
  N : ℕ
  height : ℝ
  bound : ∀ i ≤ N, ‖line.sites i-point x y‖ ≤ R+height
  cap : height ≤ 1.38
  middle : ∃ E F U V, Test L 3.535 s height height line.w E F U V
  mid : ℝ
  mid_pos : 0 < mid
  mid_le : mid ≤ s
  mid_bound : (line.u + (N:ℝ)*line.w/2)^2+line.v^2 ≤ (R+mid)^2
  cut : 28*mid < (N:ℝ)^2*line.w^2/4+mid^2
  offset : ℕ
  size : ℕ
  sub : offset+size ≤ N
  small : ∃ e E D, GapTest L line.w s s e e e E E E D D size ∧
    ∀ i ≤ size, ‖line.sites (i+offset)-point x y‖ ≤ R+e
  smallMid : ℝ
  smallMid_pos : 0 < smallMid
  smallMid_le : smallMid ≤ s
  smallMid_bound : ∀ i < size,
    (line.u + (offset:ℝ)*line.w + ((i:ℝ)+↑(i+1))*line.w/2)^2+line.v^2 ≤ (R+smallMid)^2
  smallCut : 2*s*smallMid < line.w^2/4+smallMid^2

theorem Placement.upper_impossible (P : Placement C I) (H : Band C)
    (w : UpperCheck (A.radius C.largest) (A.radius C.smallest) I.n I.x I.y) : False := by
  obtain ⟨d,r,hd,hx,hy,hsites,hout,hmin,hcap,hclass⟩ := P.line H w.line
  have hr : w.L ≤ d.size := w.upper.trans_eq hd.symm
  have hw : 0 < w.line.w := lt_of_lt_of_le (by norm_num) w.line.pitch
  have hsite (i : ℕ) (hi : i ≤ w.N) : ‖r.site i‖ ≤ d.size+w.height := by
    rw [hd,hsites]
    exact w.bound i hi
  obtain ⟨E,F,U,V,t⟩ := w.middle
  have hsmall (i : ℕ) (hi : i ≤ w.N) : (r.owner i).size ≤ A.radius C.smallest := by
    apply hclass
    by_contra! ha
    have hstep (j l : ℕ) (hj : j ≤ w.N) (hl : l ≤ w.N)
        (hs : dist (r.site j) (r.site l) ≤ w.line.w)
        (he : r.owner i = r.owner j) : r.owner i = r.owner l :=
      he.trans (r.same t hr j l hs (hout j) (hout l) (hsite j hj) (hsite l hl)
        (he ▸ ha) (hmin _))
    have hfwd (j : ℕ) (hj : i+j ≤ w.N) : r.owner i = r.owner (i+j) := by
      induction j with
      | zero => simp
      | succ j ih => exact hstep (i+j) (i+j+1) (by omega) (by omega) (r.adj hw _) (ih (by omega))
    have hback (j : ℕ) (hj : j ≤ i) : r.owner i = r.owner (i-j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        apply hstep (i-j) (i-(j+1)) (by omega) (by omega) _ (ih (by omega))
        rw [dist_comm,show i-j = i-(j+1)+1 by omega]
        exact r.adj hw _
    have h₀ := hback i le_rfl
    have h₁ := hfwd (w.N-i) (by omega)
    rw [Nat.sub_self] at h₀
    rw [Nat.add_sub_of_le hi] at h₁
    have hmid := r.midpoint 0 w.N (hout 0) (h₀.symm.trans h₁) (by
      rw [hx,hy,hd]; norm_num; exact w.mid_bound) w.mid_pos (w.mid_le.trans (hmin 0))
    have hc := hcap 0 (by linarith [hsite 0 (by omega),w.cap])
    norm_num at hmid
    linarith [w.cut,mul_le_mul_of_nonneg_right hc w.mid_pos.le]
  let q := r.shift w.offset
  obtain ⟨e,G,D,gap,hg⟩ := w.small
  have hq (i : ℕ) (hi : i ≤ w.size) : ‖q.site i‖ ≤ d.size+e := by
    change ‖r.site (i+w.offset)‖ ≤ _
    rw [hd,hsites]
    exact hg i hi
  refine q.spacing gap w.lower hr (by change 0 < r.y; rw [hy]; exact w.line.above)
    (fun i => hout _) (fun i => hmin _) (hmin _) (hq 0 (by omega))
    (fun i hi => hq i hi.le) (hq w.size le_rfl) ?_
  have hmid (i : ℕ) (hi : i < w.size) :
      (q.x + ((i:ℝ)+↑(i+1))*w.line.w/2)^2 + q.y^2 ≤ (d.size+w.smallMid)^2 := by
    change (r.x + (w.offset:ℝ)*w.line.w + ((i:ℝ)+↑(i+1))*w.line.w/2)^2 +
      r.y^2 ≤ (d.size+w.smallMid)^2
    rw [hx,hy,hd]
    exact w.smallMid_bound i hi
  intro i hi
  have h := w.sub
  exact q.distinct_owners (fun i => hout _) (fun i => hmin _) hmid w.smallMid_pos
    w.smallMid_le w.smallCut i hi (hsmall (i+w.offset) (by omega))

/-- The finite calculation needed for the radius cut. Its inputs are
solely numerical. Each alternative is a check on specified coordinates,
with no assumption about how an arrangement covers the sites. -/
def FourChordChecks : Prop :=
  ∀ (R r s : ℝ), 345 ≤ R → R ≤ 460 → 3.535 ≤ r → r ≤ 11.5 →
    0.78 < s → s < 0.91 → ∀ I : Indices R s,
      Nonempty (ChordCheck R s I.n I.x I.y) ∨
      Nonempty (UpperCheck R s I.n I.x I.y) ∨ DirectionCheck R r s I

theorem exclude_band (test : FourChordChecks) (C : Candidate A) (H : Band C)
    (hm : A.radius C.middle ≤ 11.5) : False := by
  obtain ⟨I,⟨P⟩⟩ := placed_indices C H
  have hs := (chord_constraints C H.lower H.cap H.upper H.middle H.small H.small'
    ⟨C.largest,0,0⟩ rfl).1
  have hs' := C.small_lt_091 H.lower H.cap H.middle H.small'
  rcases test _ _ _ H.lower H.upper H.middle hm hs hs' I with ⟨w⟩ | ⟨w⟩ | w
  · exact P.chord_impossible H w.some
  · exact P.upper_impossible H w.some
  · exact P.direction_impossible H w

end FourIndices

variable {A : Arrangement}

theorem Candidate.radius_lt_345_of_chordChecks (C : Candidate A)
    (test : FourIndices.FourChordChecks) (hR : A.radius C.largest ≤ 460)
    (ha : 3.535 ≤ A.radius C.middle) (hb : A.radius C.middle ≤ 11.5)
    (hs : 1/Real.sqrt 2 ≤ A.radius C.smallest) (hs' : A.radius C.smallest ≤ 1) :
    A.radius C.largest < 345 := by
  by_contra! h
  exact FourIndices.exclude_band test C ⟨h,hR,ha,by linarith,hs,hs'⟩ hb

end GlobalOptimality
