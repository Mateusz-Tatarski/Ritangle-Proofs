import GlobalOptimality.CellSegment
import GlobalOptimality.CellTrapTests

/-! # Enclosure and two-vertex clearance in integer mesh units -/
namespace GlobalOptimality.Cells
open Real
noncomputable section
set_option maxHeartbeats 1000000

variable {j : Job} {t : Plot} {T : State} {m L R S : ℕ} {r : ℝ} {z : Lattice}
    {a b : Box} {x y : Pt}

theorem short_sound {D a b c : ℝ} {n : Counts} {C : ℝ} (v : View j t D a b c)
    (s : Survey j t n) (hn : s.Flat) (h : T.Has (j := j) (s.triangle v hn) n C)
    (g : Gauge j.mesh.m j.L R r) (ht : shortTest j.mesh.m T.M R S = true) :
    t.Short r (S/1000) := by
  have hl := h.max
  change diff j t.B t.C + diff j t.A t.C + diff j t.A t.B ≤ T.M at hl
  have hx := v.near.x₀
  have hy := v.near.y₀
  have hz := v.near.z₀
  have hm := g.pos
  have hp : (0:ℝ) < j.factor := by unfold Job.factor; positivity
  have he : (j.L:ℝ) ≤ j.factor*(4*r^2) := by
    unfold Job.factor; push_cast
    linarith only [g.square]
  have hs : (T.M:ℝ) < j.factor*(8*r*(S/1000)) := by
    have hc : 10000000*(T.M:ℝ) < 8192*R*S*j.mesh.m*j.mesh.m := by
      exact_mod_cast of_decide_eq_true ht
    unfold Job.factor; push_cast
    linarith only [hc,mul_le_mul_of_nonneg_right g.radius
      (show 0 ≤ (S:ℝ)*j.mesh.m*j.mesh.m by positivity)]
  unfold diff at hl hx hy hz
  refine ⟨?_,?_,?_⟩ <;> apply lt_of_mul_lt_mul_left _ hp.le <;>
    linarith only [he,hs,hx,hy,hz,hl]

theorem enclosure_sound {s : Frame} {u : ℕ}
    (h : t.Fits s j.mesh) (g : Gauge j.mesh.m j.L R r)
    (hs : t.Safe r (S/1000)) (hl : t.Short r (S/1000)) (hz : t.missed z)
    (ht : s.enclosed j.mesh.m R S (centre u) = true) : False := by
  let o := centre u
  let m := j.mesh.m
  have hm : (0:ℝ) < m := by exact_mod_cast g.pos
  let q : Pt := (o.1/m,o.2/m)
  have bound {b : Box} {y : Pt} (hy : b.Covers m y)
      (hc : (b.relativeTo o).close m R S = true) :
      sqdist y q < (r+S/1000)^2 := by
    have hu := hy.distance (o := q) (i := o) (mul_div_cancel₀ _ hm.ne') (mul_div_cancel₀ _ hm.ne')
    have hl' : 100000000*((b.relativeTo o).squared:ℝ) <
        (m:ℝ)^2*(R+10*(S:ℝ))^2 := by
      have h' := Int.cast_lt (R := ℝ) |>.mpr (of_decide_eq_true hc)
      push_cast at h'
      exact h'
    have ha := pow_le_pow_left₀ (show (0:ℝ) ≤ R+10*(S:ℝ) by positivity)
      (add_le_add_left g.radius (10*(S:ℝ))) 2
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (m:ℝ))
    linarith only [hu,hl',mul_le_mul_of_nonneg_left ha (sq_nonneg (m:ℝ))]
  simp only [Frame.enclosed,Bool.and_eq_true] at ht
  obtain ⟨y,hy,hh⟩ := hs hl z hz q
  apply hh.not_gt
  rcases hy with rfl|rfl|rfl
  · exact bound h.box.a ht.1.1
  · exact bound h.box.b ht.1.2
  exact bound h.box.c ht.2

theorem separation_sound (g : Gauge m L R r) (ha : a.Covers m x) (hb : b.Covers m y)
    (ht : separatedTest a b m L R S z = true) :
    sqdist x (point z)+sqdist y (point z)+2*(S/1000:ℝ)*√(totalSq x y (point z)) <
      2*r^2+4*r*(S/1000) := by
  let U := a.relativeTo (pin m z)
  let V := b.relativeTo (pin m z)
  let d : ℝ := 20000000*(L:ℝ)+16384*R*S*m*m-40960000000*(U.squared+(V.squared:ℝ))
  have hp : (0:ℝ) < m := by exact_mod_cast g.pos
  simp only [separatedTest,decide_eq_true_eq] at ht
  have hd : 0 < d := by
    have hh := Int.cast_lt (R := ℝ) |>.mpr ht.1
    push_cast at hh;exact hh
  have hh : (81920000*(S:ℝ)*m)^2*(U.plus V).squared < d^2 := by
    have hu := Int.cast_lt (R := ℝ) |>.mpr ht.2
    push_cast at hu;exact hu
  have hv : 81920000*(S:ℝ)*m*(m*√(totalSq x y (point z))) < d := by
    apply lt_of_not_ge
    intro hn
    apply (pow_le_pow_left₀ hd.le hn 2).not_gt
    rw [mul_pow,mul_pow (m:ℝ),sq_sqrt (by unfold totalSq; positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ha.couple hb z) (sq_nonneg _)) hh
  have he := mul_le_mul_of_nonneg_right g.radius (show 0 ≤ (S:ℝ)*m*m by positivity)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (m:ℝ))
  unfold d U V at hv
  linarith only [hv,he,g.square,ha.lattice z,hb.lattice z]

theorem obstruct_sound {s : Frame} (h : t.Fits s j.mesh) (g : Gauge j.mesh.m j.L R r)
    (hp : t.Pair r (S/1000)) (hz : t.missed z) {tag : ℕ}
    (ht : obstruct j s R S tag z = true) : False := by
  unfold obstruct at ht
  split at ht
  · exact (separation_sound g h.box.a h.box.b ht).not_ge
      (hp _ hz _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)))
  split at ht
  · exact (separation_sound g h.box.b h.box.c ht).not_ge
      (hp _ hz _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
  exact (separation_sound g h.box.c h.box.a ht).not_ge
    (hp _ hz _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl))

end
end GlobalOptimality.Cells
