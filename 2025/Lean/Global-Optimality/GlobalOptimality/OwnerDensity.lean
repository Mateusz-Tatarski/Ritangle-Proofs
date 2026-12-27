import GlobalOptimality.NearMisses

/-! # Density of nearby owners

The neighbour relation can depend on the absolute position of the grid.
A fixed enlargement of a finite window is sufficient for double counting.
-/

namespace GlobalOptimality
open Finset Filter FinalDensity
open scoped Topology Classical
noncomputable section

variable {A : Arrangement}

def DiscAddress.key (d : DiscAddress A) : Fin A.orbitCount × Period := (d.index,(d.i,d.j))

def address (a : Fin A.orbitCount × Period) : DiscAddress A := ⟨a.1,a.2.1,a.2.2⟩

theorem address_key (a : Fin A.orbitCount × Period) : (address a).key = a := rfl

theorem key_address (d : DiscAddress A) : address d.key = d := rfl

theorem address_inj : Function.Injective (address (A := A)) :=
  fun _ _ h => congrArg DiscAddress.key h

theorem DiscAddress.key_inj : Function.Injective (DiscAddress.key (A := A)) :=
  fun _ _ h => congrArg address h

/-- Three equal large discs cannot have their centres in a disc of
radius 1.154 times their own radius. -/
theorem three_nearby {R : ℝ} (hR : 0 < R) {a b c z : ℂ}
    (hab : 2*R ≤ dist a b) (hbc : 2*R ≤ dist b c) (hca : 2*R ≤ dist c a)
    (ha : dist a z ≤ 1.154*R) (hb : dist b z ≤ 1.154*R) (hc : dist c z ≤ 1.154*R) :
    False := by
  have h : dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2 ≤
      3*(dist a z ^ 2 + dist b z ^ 2 + dist c z ^ 2) := by
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith only [sq_nonneg (a.re+b.re+c.re-3*z.re),sq_nonneg (a.im+b.im+c.im-3*z.im)]
  have h₁ := pow_le_pow_left₀ (by positivity) hab 2
  have h₂ := pow_le_pow_left₀ (by positivity) hbc 2
  have h₃ := pow_le_pow_left₀ (by positivity) hca 2
  nlinarith only [h,h₁,h₂,h₃,sq_pos_of_pos hR,
    pow_le_pow_left₀ dist_nonneg ha 2,pow_le_pow_left₀ dist_nonneg hb 2,
    pow_le_pow_left₀ dist_nonneg hc 2]

theorem nearby_card {R : ℝ} (hR : 0 < R) (x : ℂ) (F : Finset (DiscAddress A))
    (h : ∀ d ∈ F, d.size = R ∧ dist d.position x ≤ 1.154*R) :
    F.card ≤ 2 := by
  by_contra! hn
  obtain ⟨G,hG,hc⟩ := exists_subset_card_eq (show 3 ≤ F.card by omega)
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
  have ha := h a (hG (by simp [he]))
  have hb := h b (hG (by simp [he]))
  have hc' := h c (hG (by simp [he]))
  have h₁ := DiscAddress.separation hab
  have h₂ := DiscAddress.separation hbc
  have h₃ := DiscAddress.separation hac.symm
  rw [ha.1,hb.1,← two_mul] at h₁
  rw [hb.1,hc'.1,← two_mul] at h₂
  rw [hc'.1,ha.1,← two_mul] at h₃
  exact three_nearby hR h₁ h₂ h₃ ha.2 hb.2 hc'.2

namespace Classes
variable (C : Classes A)

def owners (d : DiscAddress A) (D : ℝ) : Finset (DiscAddress A) :=
  (A.finite_positions_in_closedBall d.position D).toFinset.filter (fun e => e.size = C.s)

theorem mem_owners (d e : DiscAddress A) (D : ℝ) :
    e ∈ C.owners d D ↔ e.size = C.s ∧ dist e.position d.position ≤ D := by
  rw [owners,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred,Metric.mem_closedBall,and_comm]

theorem owner_window {D m : ℝ} (hD : D ≤ 1.154*C.R)
    (hm : ∀ d : DiscAddress A, d.size = C.R → m ≤ (C.owners d D).card) :
    ∃ B, ∀ n, m*((C.large ×ˢ window 0 n).card:ℝ) ≤
      2*((C.small ×ˢ window B n).card:ℝ) := by
  obtain ⟨B,hB⟩ := A.short_displacement D
  refine ⟨B,fun n => ?_⟩
  let F := C.large ×ˢ window 0 n
  let G := C.small ×ˢ window B n
  let p (a b : Fin A.orbitCount × Period) : Prop := address b ∈ C.owners (address a) D
  have h₁ (a : Fin A.orbitCount × Period) (ha : a ∈ F) :
      m ≤ ((G.filter (p a)).card:ℝ) := by
    have h := hm (address a) (mem_filter.mp (mem_product.mp ha).1).2
    apply h.trans
    apply Nat.cast_le.mpr
    rw [← card_image_of_injective _ DiscAddress.key_inj]
    apply card_le_card
    intro b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    obtain ⟨hs,hd⟩ := (C.mem_owners _ _ _).mp he
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,?_⟩,he⟩
    refine hB a.1 e.index a.2 (e.i,e.j) ?_ n (mem_product.mp ha).2
    rw [A.orbitPosition_address,A.orbitPosition_address,dist_comm]
    exact hd
  have h₂ (b : Fin A.orbitCount × Period) :
      ((F.filter (fun a => p a b)).card:ℝ) ≤ 2 := by
    suffices (F.filter (fun a => p a b)).card ≤ 2 by exact_mod_cast this
    rw [← card_image_of_injective _ address_inj]
    apply nearby_card C.hR (address b).position
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    refine ⟨(mem_filter.mp (mem_product.mp ha).1).2,?_⟩
    rw [dist_comm]
    exact ((C.mem_owners _ _ _).mp hp).2.trans hD
  calc
    _ = ∑ _a ∈ F, m := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ a ∈ F, ((G.filter (p a)).card:ℝ) := sum_le_sum h₁
    _ = ∑ a ∈ F, ∑ b ∈ G, if p a b then (1:ℝ) else 0 := by
      simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = ∑ b ∈ G, ((F.filter (fun a => p a b)).card:ℝ) := by
      rw [sum_comm]
      simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ _b ∈ G, (2:ℝ) := sum_le_sum fun b _ => h₂ b
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem owner_density {D m : ℝ} (hD : D ≤ 1.154*C.R)
    (hm : ∀ d : DiscAddress A, d.size = C.R → m ≤ (C.owners d D).card) :
    m*C.K ≤ 2*C.S := by
  obtain ⟨B,hB⟩ := C.owner_window hD hm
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
  have h := hB n
  rw [card_product,card_product] at h
  push_cast at h
  rw [card_window_real,card_window_real] at h
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)+1)^2 by positivity)
  unfold large at h
  convert h using 1 <;> field_simp <;> ring

end Classes
end
end GlobalOptimality
