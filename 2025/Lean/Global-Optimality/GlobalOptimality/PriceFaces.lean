import GlobalOptimality.PriceCounts
import GlobalOptimality.CellPriced
import GlobalOptimality.CellAllowance
import GlobalOptimality.PaperGrants

/-! # A common local estimate for ordinary and weighted rows -/
namespace GlobalOptimality.Prices
open Cells Mixed Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {A : Arrangement} {C : Candidate A} {b : Band} {q : Terms} {v : Column}
open FinalDensity
open SupportedPacking hiding Period
variable {X : Finset ℂ} {P : SupportedPacking A (C.relevant ⊕ X)}
    {G : Grants A C.classes.r} {T : Repairs.Transfers (C.relevant ⊕ X)}

def amount (C : Candidate A) {X : Finset ℂ} {P : SupportedPacking A (C.relevant ⊕ X)}
    (b : Prices.Band) (G : Grants A C.classes.r) (f : P.Face) (z : Period) : ℝ :=
  if b.k = 4 then FaceDeduction P G f z else 0

def edge (C : Candidate A) {X : Finset ℂ} (P : SupportedPacking A (C.relevant ⊕ X))
    (v : Column) : P.Incidence → ℝ :=
  let D := C.classes.R+v.d.u*C.classes.r
  shortCharge P C.classes.R D (D^2/C.classes.R^2/√3) v.alpha

structure Plan (C : Candidate A) {X : Finset ℂ}
    (P : SupportedPacking A (C.relevant ⊕ X)) (b : Prices.Band) (q : Terms) (v : Column) where
  G : Grants A C.classes.r
  T : Repairs.Transfers (C.relevant ⊕ X)
  local_bound : ∀ f : P.Face, ∀ z : Period,
    angles C G q.mu 1 b.k C.classes.r v.d.c f z + (∑ i, T.charge (f,i) z) +
      2*(q.mu:ℝ)*(∑ i, edge C P v (f,i)) - Repairs.overlaps C G f z ≤
      2*(q.mu:ℝ)*P.faceArea f+2*amount C b G f z

namespace Window
variable (w : Window C b q v)
include w

theorem positive_loss (G : Grants A C.classes.r) (f : P.Face) (z : Period) :
    0 ≤ amount C b G f z := by
  unfold amount
  split
  · next he => exact deduction_nonnegative (w.setup.four he) _ _ _
  exact le_rfl

theorem plan (M : Model C P v.d) (ha : Allowed C v.d G T q.mu 1 b.k)
    (hi : ∀ f : P.Face, ∀ z : Period, Repairs.middleFace C f →
      angles C G q.mu 1 b.k C.classes.r v.d.c f z + (∑ i, T.charge (f,i) z) -
        Repairs.overlaps C G f z ≤ 2*(q.mu:ℝ)*P.faceArea f+2*amount C b G f z) :
    Nonempty (Plan C P b q v) := by
  refine ⟨⟨G,T,?_⟩⟩
  intro f z
  by_cases hm : Repairs.middleFace C f
  · have hz (i : Fin 3) : edge C P v (f,i) = 0 := by
      have he : kind C (f.corner i) = .mid := mid_iff.mpr (hm i)
      simp [edge,shortCharge,M.is_large,Incidence.first,he]
    simp only [hz,Finset.sum_const_zero,mul_zero,add_zero]
    exact hi f z hm
  have hd := M.with_edges (v := C.classes.r) (c := v.d.c) (u := v.d.u) (α := v.alpha)
    ha le_rfl le_rfl (add_nonneg C.classes.hR.le (mul_nonneg w.nonneg.1 C.classes.hs'.le))
    w.coefficient f z hm
  exact (sub_le_self _ (by unfold Repairs.overlaps; positivity)).trans
    (hd.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (w.positive_loss G f z))))

end Window

def trivialTransfer (ι : Type) : Repairs.Transfers ι :=
  ⟨fun _ _ => 0,by simp,by norm_num⟩

theorem grant_bound {n : ℝ} (hc : SiteCap C.classes.r n)
    (a : Address (C.relevant ⊕ X)) (ha : kind C a = .mid) :
    count C (discGrants A C.classes.hs') a ≤ n := by
  obtain ⟨i,ho,hi⟩ := mid_iff.mp ha
  let d : DiscAddress A := ⟨i,a.2.1,a.2.2⟩
  have he : d.size = C.classes.r := hi
  simpa only [count,grantedAt,ho,Option.elim_some,zero_add,discGrants,he,ite_true,d] using
    hc d.position

namespace Window
variable (w : Window C b q v)
include w

theorem ordinary (M : Model C P v.d)
    (hc : SiteCap C.classes.r (b.k+(q.mu:ℝ)*3.464101*C.classes.r^2)) :
    Nonempty (Plan C P b q v) := by
  let G := discGrants A C.classes.hs'
  let T := trivialTransfer (C.relevant ⊕ X)
  have hcap (a : Address (C.relevant ⊕ X)) (ha : kind C a = .mid) :
      1*count C G a-(b.k:ℝ) ≤ (q.mu:ℝ)*3.464101*C.classes.r^2 := by
    rw [one_mul,sub_le_iff_le_add',add_comm]
    simpa [add_comm,G] using grant_bound hc a ha
  have hW : 3.464102 ≤ (v.d.W:ℝ) := by
    rw [← w.parameters.2.2.2.2.2.2.2.2.2]; exact w.W_bound
  have ha : Allowed C v.d G T q.mu 1 b.k := by
    refine ⟨w.mu_pos,fun a hm => (hcap a hm).trans ?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left
        (show 3.464101 ≤ (v.d.W:ℝ) by linarith only [hW]) (mul_nonneg w.mu_pos.le (sq_nonneg C.classes.r))]
    simp [T,trivialTransfer]
  apply w.plan M ha
  intro f z hm
  have h₁ : ∀ i, kind C (f.corner i) = .mid := fun i => mid_iff.mpr (hm i)
  have hb : angles C G q.mu 1 b.k C.classes.r v.d.c f z ≤ (q.mu:ℝ)*3.464101*C.classes.r^2 := by
    have he : ∑ i, P.cornerAngle (f,i)/π = 1 := by
      rw [← Finset.sum_div]
      exact div_eq_of_eq_mul pi_ne_zero (by rw [one_mul]; exact (M.face f).total)
    refine le_trans (b := ∑ i, P.cornerAngle (f,i)/π * ((q.mu:ℝ)*3.464101*C.classes.r^2))
      (Finset.sum_le_sum fun i _ => ?_) ?_
    · rw [bill_mid (h₁ i)]
      exact mul_le_mul_of_nonneg_left (hcap _ (h₁ i)) (div_nonneg (P.corner_angle_range _).1.le pi_pos.le)
    rw [← Finset.sum_mul,he,one_mul]
  have h₂ : 2*√3*C.classes.r^2 ≤ 2*P.faceArea f := (M.face f).all_middle h₁
  have h₃ : 3.464101 ≤ 2*√3 := by
    have : 1.7320505 ≤ √3 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have h₄ : 3.464101*C.classes.r^2 ≤ 2*P.faceArea f :=
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans h₂
  have h₅ : 0 ≤ Repairs.overlaps C G f z := by unfold Repairs.overlaps; positivity
  simp only [T,Repairs.Transfers.charge,trivialTransfer,Finset.sum_const_zero,add_zero]
  linarith only [hb,mul_le_mul_of_nonneg_left h₄ w.mu_pos.le,h₅,w.positive_loss G f z]

end Window
end
end GlobalOptimality.Prices
