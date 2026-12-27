import GlobalOptimality.MixedLabels

/-! # Mixed face inequalities for both comparison scales -/

namespace GlobalOptimality.Mixed.Layout
open Real
open scoped EuclideanGeometry
noncomputable section
set_option maxHeartbeats 1200000

variable {d : Fee} {r R : ℝ} (F : Layout d r R) {i j k : Fin 3}

private theorem bound_edge (hij : i ≠ j) (hi : F.tag i = .large) (hj : F.tag j = .large) :
    F.edge i j ≤ 2*d.cost*((R+d.u*r)^2-R^2) := by
  have hR : 0 < R := by linarith [F.hr,F.large]
  obtain ⟨_,_,_,_,_,_,ht,hu,_,_,hp,_⟩ := F.valid.main
  have hx : R ≤ dist (F.x i) (F.x j)/2 := by
    linarith [F.gap i j hij hi hj,mul_nonneg ht F.hr.le]
  rw [edge,ite_eq_left ⟨hi,hj⟩,Fee.extra]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hR.le
      (le_add_of_nonneg_right (mul_nonneg (ht.trans hu) F.hr.le)) 2)
  exact sub_le_sub_left (pow_le_pow_left₀ hR.le hx 2) _

theorem three (h : ∀ l, F.tag l = .large) :
    ∑ l, F.corner l + ∑ l, F.edge l (l+1) ≤ F.D := by
  have hR : 0 < R := by linarith [F.hr,F.large]
  have hρ : F.T.circumradius ≤ 2*R := by
    rw [F.radius (fun i => F.big (h i))]
    linarith [F.large,F.hr,F.base_lt,F.upper]
  have ha := F.equilateral hR hρ (fun i j hij => by simpa [h,two_mul] using F.sep i j hij)
  have h₁ : (R^2+2*d.c*R*r)*π+6*d.cost*((R+d.u*r)^2-R^2) ≤ 2*√3*R^2 := by
    have hr := F.hr
    convert mul_le_mul_of_nonneg_right F.valid.triple (sq_nonneg r) using 1 <;> field_simp
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
    F.bound_edge (show l ≠ l+1 by omega) (h l) (h (l+1)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  simp only [corner,coeff,h,← Finset.mul_sum,F.total]
  linarith only [ha,h₁,h₂]

theorem two_large (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : F.tag i = .large) (hj : F.tag j = .large) (hk : F.tag k ≠ .large) :
    F.corner i + F.corner j + F.corner k + (F.edge i j + F.edge i k + F.edge j k) ≤ F.D := by
  have hD := F.twice hij hik hjk
  rw [F.angle hij hik hjk] at hD
  have ha (a Z : ℚ) (h : d.Third a Z)
      (hx : R+a*r ≤ dist (F.x i) (F.x k)) (hy : R+a*r ≤ dist (F.x j) (F.x k))
      (hz : F.coeff k = r^2*Z/π) :
      F.corner i + F.corner j + F.corner k + (F.edge i j + F.edge i k + F.edge j k) ≤ F.D := by
    have hp := Fee.pair F.hr F.valid h F.hs F.upper (F.big hi) (F.big hj) (F.small hk)
      (F.gap i j hij hi hj) hx hy hD
    rw [← F.angle hij hik hjk,← F.angle hij.symm hjk hik] at hp
    have hs := F.angles hij hik hjk
    simp only [corner,hz,show F.coeff i = _ from (by simp [coeff,hi] : F.coeff i = R^2+2*d.c*R*r),
      show F.coeff j = _ from (by simp [coeff,hj] : F.coeff j = R^2+2*d.c*R*r),edge,hi,hj,hk,
      and_true,and_false,ite_true,ite_false]
    have he : r^2*Z/π*π = r^2*Z := div_mul_cancel₀ _ pi_pos.ne'
    linarith only [hp,congrArg (fun t => r^2*Z/π*t) hs,he]
  cases he : F.tag k with
  | large => exact (hk he).elim
  | mid =>
    exact ha 1 d.W (Or.inl ⟨rfl,rfl⟩) (by simpa using F.outside hik hi he)
      (by simpa using F.outside hjk hj he) (by simp [coeff,he])
  | free =>
    exact ha d.scale.base 0 (Or.inr ⟨rfl,rfl⟩) (F.across hik hi hk)
      (F.across hjk hj hk) (by simp [coeff,he])

theorem one_large (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : F.tag i = .large) (hj : F.tag j ≠ .large) (hk : F.tag k ≠ .large) :
    F.corner i + F.corner j + F.corner k + (F.edge i j + F.edge i k + F.edge j k) ≤ F.D := by
  have hD := F.twice hij hik hjk
  have hDx := F.twice hij.symm hjk hik
  have hDy := F.twice hik.symm hjk.symm hij
  have hθ := F.range i
  rw [F.angle hij hik hjk] at hD hθ
  rw [F.angle hij.symm hjk hik,dist_comm (F.x j) (F.x i)] at hDx
  rw [F.angle hik.symm hjk.symm hij,dist_comm (F.x k) (F.x i),dist_comm (F.x k) (F.x j)] at hDy
  have hw : Neighbours (F.x j) (F.x k) (F.x i) r R d.W (F.corner j + F.corner k) := by
    have hs := F.angles hij hik hjk
    cases he : F.tag j with
    | large => exact (hj he).elim
    | mid =>
      cases hf : F.tag k with
      | large => exact (hk hf).elim
      | mid =>
        refine Or.inl ⟨F.outside hij hi he,F.outside hik hi hf,F.middle hjk he hf,?_⟩
        rw [← F.angle hij hik hjk,show π-F.θ i = F.θ j + F.θ k by linarith]
        simp only [corner,coeff,he,hf]
        exact le_of_eq (by ring)
      | free =>
        refine Or.inr (Or.inl ⟨F.outside hij hi he,?_⟩)
        rw [← F.angle hij.symm hjk hik]
        simp only [corner,coeff,he,hf,zero_mul,add_zero]
        exact le_of_eq (by ring)
    | free =>
      cases hf : F.tag k with
      | large => exact (hk hf).elim
      | mid =>
        refine Or.inr (Or.inr (Or.inl ⟨F.outside hik hi hf,?_⟩))
        rw [← F.angle hik.symm hjk.symm hij]
        simp only [corner,coeff,he,hf,zero_mul,zero_add]
        exact le_of_eq (by ring)
      | free => exact Or.inr (Or.inr (Or.inr (by simp [corner,coeff,he,hf])))
  have h := Mixed.one d.scale F.hr F.large F.valid.main.2.1 F.weight_upper F.valid.price F.hs
    F.upper.le (F.small hj) (F.small hk) (F.big hi) (by linarith [F.near hjk hj hk])
    (F.across hij hi hj) (F.across hik hi hk) hθ.1 hθ.2 hD hDx hDy hw
  rw [← F.angle hij hik hjk] at h
  have he : F.corner i = (R^2+2*d.c*R*r)*F.θ i := by simp [corner,coeff,hi]
  simp [edge,hj,hk,he]
  linarith only [h]

theorem none_large (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ l, F.tag l ≠ .large) (hk : F.tag k = .free) :
    F.corner i + F.corner j + F.corner k + (F.edge i j + F.edge i k + F.edge j k) ≤ F.D := by
  obtain ⟨hρ,hsep⟩ := F.minor h
  have hmin := F.minimum F.base_pos hρ hsep
  have hs := F.angles hij hik hjk
  have hc (l : Fin 3) (hl : F.θ l ≤ 2*π/3) : r^2*d.W/π*F.θ l ≤ F.D := by
    rw [div_mul_eq_mul_div]
    exact F.single F.hr F.weight_pos.le F.weight_upper hρ hsep hl
  simp only [corner,coeff,edge,h,hk,false_and,ite_false,zero_mul,add_zero]
  cases hi : F.tag i with
  | large => exact (h i hi).elim
  | mid =>
    cases hj : F.tag j with
    | large => exact (h j hj).elim
    | mid =>
      have ha := F.two F.hr F.weight_pos.le F.weight_upper hρ hsep hij hik hjk (F.middle hij hi hj)
      dsimp
      rw [← mul_add,div_mul_eq_mul_div]
      exact ha
    | free =>
      simpa using hc i (by linarith [hmin j,hmin k])
  | free =>
    cases hj : F.tag j with
    | large => exact (h j hj).elim
    | mid => simpa using hc j (by linarith [hmin i,hmin k])
    | free =>
      have ha := F.equilateral F.base_pos hρ hsep
      simpa using (show 0 ≤ F.D from (by positivity : 0 ≤ 2*√3*((d.scale.base:ℝ)*r)^2).trans ha)

theorem bound (hm : ¬∀ l, F.tag l = .mid) :
    ∑ l, F.corner l + ∑ l, F.edge l (l+1) ≤ F.D := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj⟩ := order (fun l => (F.tag l).rank)
  have hall (t : Tag) (h₁ : F.tag i = t) (h₂ : F.tag j = t) (h₃ : F.tag k = t) :
      ∀ l, F.tag l = t := by
    intro l
    rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl|rfl|rfl <;> assumption
  by_cases hk : F.tag k = .large
  · have hj' : F.tag j = .large := by cases he : F.tag j <;> simp [he,hk,Tag.rank] at hj ⊢
    have hi' : F.tag i = .large := by cases he : F.tag i <;> simp [he,hj',Tag.rank] at hi ⊢
    exact F.three (hall _ hi' hj' hk)
  rw [sum_three _ hij hik hjk,side_sum _ F.edge_comm hij hik hjk]
  by_cases hj' : F.tag j = .large
  · have hi' : F.tag i = .large := by cases he : F.tag i <;> simp [he,hj',Tag.rank] at hi ⊢
    exact F.two_large hij hik hjk hi' hj' hk
  by_cases hi' : F.tag i = .large
  · exact F.one_large hij hik hjk hi' hj' hk
  have hn : ∀ l, F.tag l ≠ .large := by
    intro l
    rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl|rfl|rfl <;> assumption
  apply F.none_large hij hik hjk hn
  cases he : F.tag k with
  | large => exact (hk he).elim
  | free => rfl
  | mid =>
    have hj'' : F.tag j = .mid := by cases hg : F.tag j <;> simp [hg,he,Tag.rank] at hj hj' ⊢
    have hi'' : F.tag i = .mid := by cases hg : F.tag i <;> simp [hg,hj'',Tag.rank] at hi hi' ⊢
    exact (hm (hall _ hi'' hj'' he)).elim

end
end GlobalOptimality.Mixed.Layout
