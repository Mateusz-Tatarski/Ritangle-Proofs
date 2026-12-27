import GlobalOptimality.CellRanges
import GlobalOptimality.CellTrapTests

/-! # A second use of the 37-site peak

For the four-site price, comparison with the two-site invoice saves
at least 2670000 units. This covers the change in area coefficient
up to doubled area 40. Above 40 the uniform transfer bound suffices.
-/
namespace GlobalOptimality.Cells.Line
open Real
noncomputable section
set_option maxHeartbeats 900000

private theorem signed_bound {T : Tariff} (h : T.rates.valid = true)
    (p : Bool) (x : Lattice) (m n : ℕ) :
    sign p*T.edge x m n ≤ 2000000 := by
  have ht := abs_le.mp (T.edge_bound h x m n)
  cases p <;> simp [sign] <;> linarith

variable {w : Line} {r : ℝ}

theorem comparison (ht : w.proxy.Good r)
    (hn : w.j.N ≤ 37) (hg : w.j.g = 3000000) (hk : w.j.k = 12000000)
    (hp : 2645000 ≤ w.j.p) : Guide w.j := by
  intro t n l D a b c s G hl hL hf hD
  let t' : Survey w.proxy.j t n := ⟨s.u,s.v,s.w,s.a,s.b,s.c,s.valid,s.high⟩
  have hi := ht.guide t' G hl hL hf hD
  have hv := fractions G.ha G.hb G.hc G.hs
  have hu : (n.a:ℝ)*(a/π)+n.b*(b/π)+n.c*(c/π) ≤ 37 := by
    have h₁ : (n.a:ℝ) ≤ 37 := by exact_mod_cast s.high.trans hn
    have h₂ := (Nat.cast_le (α := ℝ) |>.mpr n.ab).trans h₁
    have h₃ := (Nat.cast_le (α := ℝ) |>.mpr n.bc).trans h₂
    linarith only [hv.sum,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ a/π by linarith [hv.first]),
      mul_le_mul_of_nonneg_right h₂ (show 0 ≤ b/π by linarith [hv.second]),
      mul_le_mul_of_nonneg_right h₃ (show 0 ≤ c/π by linarith [hv.third])]
  have hpd : 2645000*D ≤ w.j.p*D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (G.area ▸ abs_nonneg _)
  let d := s.direction
  change invoice w.proxy.j n d (a/π) (b/π) (c/π) ≤ _ at hi
  unfold invoice at hi ⊢
  rw [hg,hk]
  push_cast
  rcases le_total D 40 with hd|hd
  · simp only [proxy,Nat.cast_ofNat] at hi
    linarith only [hu,hi,hpd,hd,Nat.cast_nonneg (α := ℝ) t.sharedCount]
  have hr : w.j.T.rates.valid = true := ht.tariff
  linarith only [hu,hpd,hd,Nat.cast_nonneg (α := ℝ) t.sharedCount,
    signed_bound hr s.direction.p s.direction.u n.a n.b,
    signed_bound hr s.direction.p s.direction.w n.b n.c,
    signed_bound hr (!s.direction.p) s.direction.v n.a n.c]

theorem approved (ht : w.ready = true) (hr : 0 < r) (hw : w.applies (r^2)) : w.Good r := by
  rcases Bool.or_eq_true_iff.mp ht with h | h
  · exact good h hr hw
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hn,hg,hk,hp⟩,ht⟩ := h
  have hh := good (w := w.proxy) ht hr hw
  exact ⟨hh.mesh,by omega,hh.factor,hh.pos,hh.identity,hh.scale,hh.size,hh.gauge,
    hh.cap,comparison hh hn hg hk hp,hh.tariff,hh.first,hh.last,hh.limit⟩

end
end GlobalOptimality.Cells.Line
