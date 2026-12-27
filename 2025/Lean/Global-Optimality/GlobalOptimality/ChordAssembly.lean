import GlobalOptimality.ArcEncoding
import GlobalOptimality.ChordNarrow

/-! # Composing the four-index certificates

The coefficient tests are separated from the finite substitutions.
Every split records both children, and every nonempty box must supply
a verified directional obstruction. There are no sample-point tests.
-/

namespace GlobalOptimality.FourIndices.Arc
noncomputable section

def Frame.empty (f : Frame) : Bool :=
  decide (f.U < f.L ∨ f.xh < f.xl ∨ f.yh < f.yl ∨ f.zh < f.zl)

def Frame.within (f g : Frame) : Bool :=
  decide (f.n = g.n ∧ g.L ≤ f.L ∧ f.U ≤ g.U ∧ g.xl ≤ f.xl ∧ f.xh ≤ g.xh ∧
    g.yl ≤ f.yl ∧ f.yh ≤ g.yh ∧ g.zl ≤ f.zl ∧ f.zh < g.zh)

theorem Closed.contradiction {R s : ℝ} {I : Indices R s} {f : Frame} (hf : Closed f I)
    (he : f.empty = true) : False := by
  rcases of_decide_eq_true he with h|h|h|h
  · exact (Rat.cast_lt.mpr h).not_ge (hf.radius.1.trans hf.radius.2)
  · exact (Rat.cast_lt.mpr h).not_ge (hf.x.1.trans hf.x.2)
  · exact (Rat.cast_lt.mpr h).not_ge (hf.y.1.trans hf.y.2)
  exact (Rat.cast_lt.mpr h).not_ge (hf.z.1.trans hf.z.2)

theorem Closed.fits {R s : ℝ} {I : Indices R s} {f g : Frame} (hf : Closed f I)
    (hw : f.within g = true) : Fits g I := by
  obtain ⟨hn,hL,hU,hx,hx',hy,hy',hz,hz'⟩ := of_decide_eq_true hw
  exact ⟨by rw [hf.n_eq,hn],
    ⟨(Rat.cast_le.mpr hL).trans hf.radius.1,hf.radius.2.trans (Rat.cast_le.mpr hU)⟩,
    ⟨(Rat.cast_le.mpr hx).trans hf.x.1,hf.x.2.trans (Rat.cast_le.mpr hx')⟩,
    ⟨(Rat.cast_le.mpr hy).trans hf.y.1,hf.y.2.trans (Rat.cast_le.mpr hy')⟩,
    (Rat.cast_le.mpr hz).trans hf.z.1,hf.z.2.trans_lt (Rat.cast_lt.mpr hz')⟩

/-- A comparison after the index inequalities have been evaluated. -/
def Local (f : Frame) (b S a A : ℚ) : Prop :=
  ∀ {R s r : ℝ} {I : Indices R s}, 0.78 ≤ s → r ≤ 11.5 →
    Fits f I → (b:ℝ) ≤ s → s ≤ (S:ℝ) → (a:ℝ) ≤ r → r ≤ (A:ℝ) →
    DirectionCheck R r s I

variable {f : Frame} {b S a A : ℚ} {N : ℕ} {k : Quad}

def traceTest (f : Frame) (b S a A : ℚ) (t : Trace) : Bool :=
  decide (t.b = b ∧ t.S = S ∧ t.a = a ∧ t.A = A) && t.valid f

theorem localTrace (h ps ds acts : ℕ)
    (hv : traceTest f b S a A (Encoding.trace h ps ds acts) = true) : Local f b S a A := by
  let t := Encoding.trace h ps ds acts
  obtain ⟨ht,hv⟩ := Bool.and_eq_true_iff.mp hv
  have he : t.b = b ∧ t.S = S ∧ t.a = a ∧ t.A = A := of_decide_eq_true ht
  intro R s r I hs hr hf hb hS ha hA
  exact t.sound hf hs hr (he.1.symm ▸ hb) (he.2.1.symm ▸ hS)
    (he.2.2.1.symm ▸ ha) (he.2.2.2.symm ▸ hA) hv

theorem cutR (m : ℚ) (hl : Local f b S a m) (hr : Local f b S m A) : Local f b S a A := by
  intro R s r I hs hR hf hb hS ha hA
  rcases le_total r (m:ℝ) with h|h
  · exact hl hs hR hf hb hS ha h
  exact hr hs hR hf hb hS h hA

theorem cutZ (m : ℚ) (hl : Local {f with zh := m} b S a A)
    (hr : Local {f with zl := m} b S a A) : Local f b S a A := by
  intro R s r I hs hR hf hb hS ha hA
  rcases lt_or_ge I.z (m:ℝ) with h|h
  · exact hl hs hR ⟨hf.n_eq,hf.radius,hf.x,hf.y,hf.z.1,h⟩ hb hS ha hA
  exact hr hs hR ⟨hf.n_eq,hf.radius,hf.x,hf.y,h,hf.z.2⟩ hb hS ha hA

theorem cutX (m : ℚ) (hl : Local {f with xh := m} b S a A)
    (hr : Local {f with xl := m} b S a A) : Local f b S a A := by
  intro R s r I hs hR hf hb hS ha hA
  rcases le_total I.x (m:ℝ) with h|h
  · exact hl hs hR ⟨hf.n_eq,hf.radius,⟨hf.x.1,h⟩,hf.y,hf.z⟩ hb hS ha hA
  exact hr hs hR ⟨hf.n_eq,hf.radius,⟨h,hf.x.2⟩,hf.y,hf.z⟩ hb hS ha hA

theorem cutY (m : ℚ) (hl : Local {f with yh := m} b S a A)
    (hr : Local {f with yl := m} b S a A) : Local f b S a A := by
  intro R s r I hs hR hf hb hS ha hA
  rcases le_total I.y (m:ℝ) with h|h
  · exact hl hs hR ⟨hf.n_eq,hf.radius,hf.x,⟨hf.y.1,h⟩,hf.z⟩ hb hS ha hA
  exact hr hs hR ⟨hf.n_eq,hf.radius,hf.x,⟨h,hf.y.2⟩,hf.z⟩ hb hS ha hA

/-- Certification of a fixed tuple for an entire small-radius interval. -/
def Bound (N : ℕ) (k : Quad) (b S : ℚ) : Prop :=
  ∀ {R s r : ℝ} {I : Indices R s}, 345 ≤ R → R ≤ 460 →
    0.78 ≤ s → 3.535 ≤ r → r ≤ 11.5 →
    HasIndices I N k → (b:ℝ) ≤ s → s ≤ (S:ℝ) → DirectionCheck R r s I

theorem boundEmpty (m : ℕ) (Y : ℚ)
    (hc : (yTest S Y && (narrow N k S Y m).empty) = true) : Bound N k b S := by
  intro R s r I hr hr' hs _ _ h _ hu
  obtain ⟨ht,hf⟩ := Bool.and_eq_true_iff.mp hc
  exact ((narrow_sound h hr hr' hs hu ht m).contradiction hf).elim

theorem boundLocal (m : ℕ) (Y : ℚ) (w : ℕ)
    (hc : (yTest S Y && (narrow N k S Y m).within (Encoding.frame w)) = true)
    (hl : Local (Encoding.frame w) b S 3.535 11.5) : Bound N k b S := by
  intro R s r I hr hr' hs ha hA h hb hu
  obtain ⟨ht,hf⟩ := Bool.and_eq_true_iff.mp hc
  exact hl hs hA ((narrow_sound h hr hr' hs hu ht m).fits hf) hb hu
    (by norm_num; norm_num at ha; exact ha) (by norm_num; norm_num at hA; exact hA)

theorem cutS (m : ℚ) (hl : Bound N k b m) (hr : Bound N k m S) : Bound N k b S := by
  intro R s r I h h' hs ha hA ht hb hu
  rcases le_total s (m:ℝ) with he|he
  · exact hl h h' hs ha hA ht hb he
  exact hr h h' hs ha hA ht he hu

def Row (N : ℕ) : Prop := ∀ k ∈ candidates N, Bound N k 0.78 0.91

theorem of_rows (h : ∀ N : ℕ, 689 ≤ N → N ≤ 919 → Row N) : FourChordChecks := by
  intro R r s hr hr' ha hA hs hu I
  obtain ⟨N,h₁,h₂,q,hq,he⟩ := enumerate I hr hr' hs.le hu.le
  exact Or.inr (Or.inr (h N h₁ h₂ q hq hr hr' hs.le ha hA he
    (by norm_num at hs ⊢; exact hs.le) (by norm_num at hu ⊢; exact hu.le)))

def Segment (N : ℕ) (qs : List Quad) : Prop := ∀ k ∈ qs, Bound N k 0.78 0.91

theorem doneList : Segment N [] := by simp [Segment]

theorem more {qs : List Quad} (h : Bound N k 0.78 0.91) (t : Segment N qs) :
    Segment N (k::qs) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact h
  exact t _ hj

theorem finishRow {qs : List Quad} (t : Segment N qs) (h : candidates N = qs) : Row N :=
  by change Segment N (candidates N); rwa [h]


end
end GlobalOptimality.FourIndices.Arc
