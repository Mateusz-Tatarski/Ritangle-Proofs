import GlobalOptimality.CriticalDensity
import GlobalOptimality.FaceAggregation

/-! # Transfer of near misses to small discs

The grid and the period lattice may be incommensurable. For any
fixed distance bound, all the sites sent out of an n by n window
can be charged inside an expanded window with a fixed border.
-/

namespace GlobalOptimality
open Finset Filter FinalDensity
open scoped Topology

noncomputable section

theorem Arrangement.short_displacement (A : Arrangement) (D : ℝ) :
    ∃ B : ℕ, ∀ (i j : Fin A.orbitCount) (g k : Period),
      dist (A.orbitPosition i g) (A.orbitPosition j k) ≤ D →
      ∀ n, g ∈ window 0 n → k ∈ window B n := by
  let f := fun z : ℂ => |A.firstCoord z|+|A.secondCoord z|
  have hf : Continuous f := by unfold f Arrangement.firstCoord Arrangement.secondCoord; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) D).bddAbove_image hf.continuousOn
  obtain ⟨i₀,_,hi₀⟩ := exists_max_image univ (fun i => f (A.centre i))
    ⟨⟨0, A.orbitCount_pos⟩, mem_univ _⟩
  let M := f (A.centre i₀)
  obtain ⟨B,hB⟩ := exists_nat_gt (C+2*M)
  refine ⟨B, ?_⟩
  intro i j g k hd n hg
  let u := A.orbitPosition i g
  let v := A.orbitPosition j k
  have hu : f (v-u) ≤ C := hC ⟨v-u, by
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hd, rfl⟩
  have h₁ := A.firstCoord_add (v-u) u
  have h₂ := A.secondCoord_add (v-u) u
  rw [sub_add_cancel] at h₁ h₂
  have hcoord (l : Fin A.orbitCount) (p : Period) :
      A.firstCoord (A.orbitPosition l p) = (p.1:ℝ)+A.firstCoord (A.centre l) ∧
      A.secondCoord (A.orbitPosition l p) = (p.2:ℝ)+A.secondCoord (A.centre l) := by
    change A.firstCoord (A.periodPoint p.1 p.2 + A.centre l) = _ ∧
      A.secondCoord (A.periodPoint p.1 p.2 + A.centre l) = _
    rw [A.firstCoord_add, A.firstCoord_periodPoint, A.secondCoord_add, A.secondCoord_periodPoint]
    exact ⟨rfl,rfl⟩
  rw [show v = A.orbitPosition j k from rfl, show u = A.orbitPosition i g from rfl,
    (hcoord j k).1, (hcoord i g).1] at h₁
  rw [show v = A.orbitPosition j k from rfl, show u = A.orbitPosition i g from rfl,
    (hcoord j k).2, (hcoord i g).2] at h₂
  simp only [window, mem_product, mem_Icc, Nat.cast_zero, neg_zero, add_zero] at hg
  have hgi : (0:ℝ) ≤ g.1 ∧ (g.1:ℝ) ≤ n := by exact_mod_cast hg.1
  have hgj : (0:ℝ) ≤ g.2 ∧ (g.2:ℝ) ≤ n := by exact_mod_cast hg.2
  have hi : f (A.centre i) ≤ M := hi₀ _ (mem_univ _)
  have hj : f (A.centre j) ≤ M := hi₀ _ (mem_univ _)
  have hab (z : ℂ) : -f z ≤ A.firstCoord z ∧ A.firstCoord z ≤ f z ∧
      -f z ≤ A.secondCoord z ∧ A.secondCoord z ≤ f z := by
    unfold f
    have a := abs_nonneg (A.firstCoord z)
    have b := abs_nonneg (A.secondCoord z)
    have h₁ := le_abs_self (A.firstCoord z)
    have h₂ := le_abs_self (A.secondCoord z)
    have h₃ := neg_le_abs (A.firstCoord z)
    have h₄ := neg_le_abs (A.secondCoord z)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hfi := hab (A.centre i)
  have hfj := hab (A.centre j)
  have hfu := hab (v-u)
  have ha : -(B:ℝ) ≤ k.1 ∧ (k.1:ℝ) ≤ (n:ℝ)+B := by constructor <;> linarith
  have hb : -(B:ℝ) ≤ k.2 ∧ (k.2:ℝ) ≤ (n:ℝ)+B := by constructor <;> linarith
  simp only [window, mem_product, mem_Icc]
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

namespace Classes
variable {A : Arrangement} (C : Classes A)

structure NearSites (D : ℝ) where
  sites : Fin A.orbitCount × Period → Finset (ℤ × ℤ)
  disjoint : ∀ a b, a.1 ∈ C.large → b.1 ∈ C.large → a ≠ b →
    Disjoint (sites a) (sites b)
  near : ∀ a, a.1 ∈ C.large → ∀ z ∈ sites a,
    dist (grid z.1 z.2) (A.orbitPosition a.1 a.2) ≤ D
  small : ∀ a, a.1 ∈ C.large → ∀ z ∈ sites a, (A.siteOwner z).size = C.s

theorem near_window {D : ℝ} (L : C.NearSites D) (hs : C.s < 1/Real.sqrt 2) :
    ∃ B, ∀ n, (∑ a ∈ C.large ×ˢ window 0 n, (L.sites a).card) ≤
      C.small.card * (window B n).card * 2 := by
  classical
  obtain ⟨B,hB⟩ := A.short_displacement (D+C.s)
  refine ⟨B, fun n => ?_⟩
  let F := C.large ×ˢ window 0 n
  let G := C.small ×ˢ window B n
  let U := fun a : Fin A.orbitCount × Period =>
    discSiteFinset (A.orbitPosition a.1 a.2) C.s
  have hsub : F.biUnion L.sites ⊆ G.biUnion U := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := mem_biUnion.mp hz
    obtain ⟨hi,hg⟩ := mem_product.mp ha
    let d := A.siteOwner z
    let k := (d.i,d.j)
    have hd : d.size = C.s := L.small a hi z hza
    have hpos : dist (grid z.1 z.2) (A.orbitPosition d.index k) ≤ C.s := by
      rw [A.orbitPosition_address, ← hd]
      exact A.siteOwner_covers z
    have hdist : dist (A.orbitPosition a.1 a.2) (A.orbitPosition d.index k) ≤ D+C.s := by
      exact (dist_triangle _ (grid z.1 z.2) _).trans
        (add_le_add (by rw [dist_comm]; exact L.near a hi z hza) hpos)
    have hj : d.index ∈ C.small := mem_filter.mpr ⟨mem_univ _, hd⟩
    exact mem_biUnion.mpr ⟨(d.index,k), mem_product.mpr ⟨hj, hB _ _ _ _ hdist n hg⟩,
      mem_discSiteFinset.mpr hpos⟩
  have hd : (F : Set (Fin A.orbitCount × Period)).PairwiseDisjoint L.sites :=
    fun _ ha _ hb hne => L.disjoint _ _ (mem_product.mp ha).1 (mem_product.mp hb).1 hne
  calc
    _ = (F.biUnion L.sites).card := (card_biUnion hd).symm
    _ ≤ (G.biUnion U).card := card_le_card hsub
    _ ≤ ∑ a ∈ G, (U a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ G, 2 := sum_le_sum fun _ _ => by exact_mod_cast SiteCap.two hs _
    _ = _ := by rw [sum_const, smul_eq_mul, card_product]

theorem near_density {D m : ℝ} (L : C.NearSites D) (hs : C.s < 1/Real.sqrt 2)
    (hm : ∀ a, a.1 ∈ C.large → m ≤ (L.sites a).card) : m*C.K ≤ 2*C.S := by
  obtain ⟨B,hB⟩ := C.near_window L hs
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 2*(C.small.card:ℝ)*(1+2*(B:ℝ)*((n:ℝ)+1)⁻¹)^2)
      atTop (𝓝 (2*(C.small.card:ℝ))) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (hnat.inv_tendsto_atTop.const_mul (2*(B:ℝ)))).pow 2 |>.const_mul (2*(C.small.card:ℝ))
  unfold K S Arrangement.largeDensity
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right A.cellArea_pos]
  apply ge_of_tendsto hlim
  filter_upwards with n
  let F := C.large ×ˢ window 0 n
  have hc : ∑ a ∈ F, (L.sites a).card ≤ C.small.card * (window B n).card * 2 := hB n
  have h₁ : (F.card:ℝ)*m ≤ (C.small.card:ℝ) * (window B n).card * 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun a ha => hm a (mem_product.mp ha).1).trans (by exact_mod_cast hc)
  rw [show F.card = C.large.card * (window 0 n).card from card_product _ _] at h₁
  push_cast at h₁
  rw [card_window_real, card_window_real] at h₁
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)+1)^2 by positivity)
  unfold large at h₁
  convert h₁ using 1 <;> field_simp <;> ring

theorem critical_near (hscore : bound ≤ A.score) (hs : C.s < 1/Real.sqrt 2)
    (hr : C.r^2 ≤ 581/64) (hN : SiteCap C.R (Real.pi*C.R^2+2*0.086*Real.pi*C.R))
    (b : MovingArc.Band) (hb : (b.A:ℝ) < 250) (hU : C.R ≤ b.upper)
    (L : C.NearSites (C.R+0.97))
    (hm : ∀ a, a.1 ∈ C.large → 2*Real.pi*C.R*b.h ≤ (L.sites a).card) : False := by
  have h := C.near_density L hs hm
  refine C.critical_short hscore hs hr hN hU ?_ (arc_margin b hb)
  unfold perimeter
  linarith only [h]

/-! A near miss has no other large disc within the expanded radius,
and no middle disc covering it. -/
def isNearMiss (a : Fin A.orbitCount × Period) (z : ℤ × ℤ) : Prop :=
  dist (grid z.1 z.2) (A.orbitPosition a.1 a.2) ≤ C.R+0.97 ∧
  ∀ d : DiscAddress A,
    (d.size = C.R → (d.index,(d.i,d.j)) ≠ a →
      C.R+0.97 < dist (grid z.1 z.2) d.position) ∧
    (C.s < d.size → d.size < dist (grid z.1 z.2) d.position)

open scoped Classical in
def nearMisses : C.NearSites (C.R+0.97) where
  sites := fun a => (discSiteFinset (A.orbitPosition a.1 a.2) (C.R+0.97)).filter
    (C.isNearMiss a)
  disjoint := by
    intro a b _ hb hne
    rw [Finset.disjoint_left]
    intro z hz hw
    have h := (mem_filter.mp hz).2.2 (DiscAddress.mk b.1 b.2.1 b.2.2)
    have h' := h.1 (mem_filter.mp hb).2 hne.symm
    rw [← A.orbitPosition_address] at h'
    exact h'.not_ge (mem_filter.mp hw).2.1
  near := fun _ _ _ hz => (mem_filter.mp hz).2.1
  small := by
    intro a _ z hz
    have h := (mem_filter.mp hz).2.2 (A.siteOwner z)
    exact le_antisymm (le_of_not_gt fun hgt => (h.2 hgt).not_ge (A.siteOwner_covers z))
      (by
        change C.s ≤ A.radius (A.siteOwner z).index
        rcases C.all (A.siteOwner z).index with he | he | he
        · exact he.ge
        · exact C.hsr.le.trans_eq he.symm
        · exact (C.hsr.trans C.hrR).le.trans_eq he.symm)

theorem mem_nearMisses (a : Fin A.orbitCount × Period) (z : ℤ × ℤ) :
    z ∈ C.nearMisses.sites a ↔ C.isNearMiss a z := by
  classical
  change z ∈ Finset.filter _ _ ↔ _
  rw [mem_filter, mem_discSiteFinset]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

/-- The moving-arc lower bound is now needed only at individual
midpoints of a single disc. The count of near misses, their uniqueness
and the passage to a global repair density follow here. -/
theorem near_arc {b : MovingArc.Band} (hR : (b.A:ℝ) ≤ C.R)
    (a : Fin A.orbitCount × Period) {ι : Type*} (s : Finset ι) (direction : ι → ℝ)
    (hs : s.card ≤ 6) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2*Real.pi))
    (hclip : ∀ θ, f θ ≤ b.clip)
    (hbin : ∀ j < 8, ∀ i < 256, ∀ α ∈ Set.Icc (MovingArc.slopeAngle i)
      (MovingArc.slopeAngle (i+1)), (b.m i : ℝ) ≤ f (MovingArc.octant j α))
    (hgood : ∀ θ ∈ Set.Icc 0 (2*Real.pi),
      (∀ i ∈ s, ¬ MovingArc.inWindow (direction i) (b.eta + b.ell/(b.A:ℝ)) θ) →
      f θ ≤ ∑ z ∈ C.nearMisses.sites a,
        MovingArc.window ((grid z.1 z.2 - A.orbitPosition a.1 a.2).arg) (b.ell/C.R) θ) :
    2*Real.pi*C.R*b.h ≤ (C.nearMisses.sites a).card := by
  let T := C.nearMisses.sites a
  let δ := b.ell/C.R
  let dir := fun z : ℤ × ℤ => (grid z.1 z.2 - A.orbitPosition a.1 a.2).arg
  let g := fun θ => ∑ z ∈ T, MovingArc.window (dir z) δ θ
  have hg : IntervalIntegrable g MeasureTheory.volume 0 (2*Real.pi) := by
    rw [show g = ∑ z ∈ T, MovingArc.window (dir z) δ by
      funext θ; exact (Finset.sum_apply _ _ _).symm]
    exact IntervalIntegrable.sum _ fun _ _ => MovingArc.window_integrable _ _ (by positivity)
  have hnonneg : ∀ θ, 0 ≤ g θ := by
    intro θ
    apply sum_nonneg
    intro z _
    unfold MovingArc.window Set.indicator
    split <;> norm_num
  have h := b.retained_mean s direction hs f g hf hg hclip hnonneg hgood hbin
  exact (b.near_miss_count T dir g hR hg h (fun _ _ => le_rfl)).le

end Classes
end
end GlobalOptimality
