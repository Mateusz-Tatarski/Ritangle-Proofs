import GlobalOptimality.CellView

/-! # Root bounds and transport of a verified near-face estimate -/
namespace GlobalOptimality.Cells
open Real
noncomputable section
set_option maxHeartbeats 900000

private theorem interval {m start : ℕ} {u v : ℤ} {x y : ℝ}
    (hm : 0 < m) (hl : 60*m ≤ start) (hu : start ≤ 66*m)
    (h : (Span.mk start (start+m-1)).Holds u) (h₁ : u ≤ m*x) (h₂ : m*x ≤ u+1)
    (h₃ : v ≤ m*y) (h₄ : m*y ≤ v+1) (hd : (x-y)^2 ≤ 36^2) :
    (Span.mk 0 (128*m)).Holds v := by
  have ha : 60*(m:ℝ) ≤ u := by
    exact_mod_cast (by unfold Span.Holds at h;dsimp at h;omega : 60*(m:ℤ) ≤ u)
  have hb : (u:ℝ)+1 ≤ 67*m := by
    exact_mod_cast (by unfold Span.Holds at h;dsimp at h;omega : u+1 ≤ 67*(m:ℤ))
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : -36 ≤ x-y ∧ x-y ≤ 36 := by constructor <;> nlinarith
  have h₅ := mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg m)
  have h₆ := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg m)
  have ha' : (0:ℝ) ≤ v := by linarith
  have hb' : (v:ℝ) ≤ 128*m := by linarith
  exact ⟨by simp only [Nat.cast_zero]; exact_mod_cast ha',by exact_mod_cast hb'⟩

private theorem both {m start : ℕ} {u v : Lattice} {A B : Pt}
    (hm : 0 < m) (hl : 60*m ≤ start) (hu : start ≤ 66*m)
    (h : (Box.mk ⟨start,start+m-1⟩ ⟨start,start+m-1⟩).Holds u) (ha : Plot.placed m u A)
    (hb : Plot.placed m v B) (hd : sqdist A B ≤ 36^2) :
    (Box.mk ⟨0,128*m⟩ ⟨0,128*m⟩).Holds v := by
  unfold sqdist at hd
  exact ⟨interval hm hl hu h.1 ha.1 ha.2.1 hb.1 hb.2.1 (by linarith [sq_nonneg (A.2-B.2)]),
    interval hm hl hu h.2 ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2 (by linarith [sq_nonneg (A.1-B.1)])⟩

private theorem full_step {m : ℕ} {u v : Lattice} (hm : m ≤ 512)
    (ha : (Box.mk ⟨0,128*m⟩ ⟨0,128*m⟩).Holds u)
    (hb : (Box.mk ⟨0,128*m⟩ ⟨0,128*m⟩).Holds v) :
    (Box.mk ⟨0,2*shift⟩ ⟨0,2*shift⟩).Step (v-u) := by
  simp only [Box.Step,Box.Holds,Span.Step,Span.Holds,shift,Prod.fst_sub,Prod.snd_sub] at *
  omega

namespace Survey

variable {w : Line} {t : Plot} {n : Counts} {D a b c r C : ℝ}
    (s : Survey w.j t n) (hw : w.Good r) (h : View w.j t D a b c)
    (hn : Chart.Normal w.j.mesh.m w.start s.u s.v)
include hw

theorem start (hc : 0 ≤ C) :
    (root w.j w.start).Has (j := w.j) (s.triangle h hn.2) n C := by
  obtain ⟨h₁,h₂,_⟩ := h.small hw
  have hb := both s.valid.pos hw.first hw.last hn.1 s.a.pos s.b.pos h₁
  have hz := both s.valid.pos hw.first hw.last hn.1 s.a.pos s.c.pos h₂
  have ha : (Box.mk ⟨0,128*w.j.mesh.m⟩ ⟨0,128*w.j.mesh.m⟩).Holds s.u := by
    have ht := hw.last
    have hu := hn.1
    simp only [Box.Holds,Span.Holds] at hu ⊢
    omega
  refine ⟨⟨hn.1,hb,hz,full_step hw.limit ha hb,full_step hw.limit ha hz,full_step hw.limit hb hz⟩,
    ⟨Nat.zero_le _,s.high,Nat.zero_le _,n.ab.trans s.high,Nat.zero_le _,n.bc.trans (n.ab.trans s.high)⟩,
    ?_,by simpa [root] using hc⟩
  apply h.near.short.trans
  change 0.28*(w.j.L:ℝ) ≤ ↑((28*w.j.L+99)/100)
  have h₀ : 28*(w.j.L:ℝ) ≤ ↑((28*w.j.L+99)/100)*100 := by
    exact_mod_cast (by omega : 28*w.j.L ≤ (28*w.j.L+99)/100*100)
  linarith only [h₀]

include h hn

theorem price {R : Bool → Reward} (ht : w.Tested R) (hc : 0 ≤ C)
    (hr : Permitted (R t.p) w.j (s.triangle h hn.2) n C) :
    invoice w.j n s.direction (a/π) (b/π) (c/π) ≤ w.j.p*D+C := by
  obtain ⟨u,hu⟩ := ht t.p
  by_contra! hf
  apply Tree.sound (s.graded h hn.2 hw.price) _ hr (s.start hw h hn hc) hu
  change (w.j.p:ℝ)*(w.j.factor*D) < (w.j.factor:ℝ)*(invoice w.j n s.direction (a/π) (b/π) (c/π)-C)
  have hp : (0:ℝ) < w.j.factor := by exact_mod_cast hw.factor
  linarith only [mul_lt_mul_of_pos_left hf hp]

theorem weighted_price (ht : w.Verified)
    (hr : RepairsPaid t r w.j.rebate C) :
    invoice w.j n s.direction (a/π) (b/π) (c/π) ≤
      w.j.p*D+(w.j.g*t.sharedCount+2*C) :=
  s.price hw h hn ht.2 (by have := hr.nonneg; positivity)
    (weighted_permitted (s.on_grid h hn.2) hw.gauge hr n)

end Survey
end
end GlobalOptimality.Cells
