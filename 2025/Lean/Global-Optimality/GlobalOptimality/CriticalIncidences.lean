import GlobalOptimality.ArcNear

/-! # Middle discs near a large centre

A thin annulus around a large disc accommodates only a bounded
number of middle centres. The angular separation estimate includes
the wrap-around gap and does not use the periods of the covering.
-/

namespace GlobalOptimality
open Real Finset MovingArc
noncomputable section

theorem circular_count {d : ℝ} (hd : 0 < d) (s : Finset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < 2*π)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ |x-y| ∧ d ≤ |x-y+2*π|)
    (hsmall : d ≤ 2*π) : (s.card:ℝ)*d ≤ 2*π := by
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) pi_pos.le
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  let f := s.orderEmbOfFin hn
  have hm (i : Fin (n+1)) : f i ∈ s := s.orderEmbOfFin_mem hn i
  have hgap (i : Fin n) : d ≤ f i.succ - f i.castSucc := by
    have hh := f.strictMono (show i.castSucc < i.succ by simp)
    have h₁ := (hsep _ (hm _) _ (hm _) hh.ne').1
    rwa [abs_of_nonneg (sub_nonneg.mpr hh.le)] at h₁
  have hcount (k : Fin (n+1)) : (k.val:ℝ)*d ≤ f k - f 0 := by
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul]
      exact (add_le_add ih (hgap i)).trans_eq (by ring)
  have h₁ := hcount (Fin.last n)
  have h₂ : d ≤ f 0 - f (Fin.last n) + 2*π := by
    by_cases he : f 0 = f (Fin.last n)
    · rwa [he, sub_self, zero_add]
    have ht := (hsep _ (hm _) _ (hm _) he).2
    rwa [abs_of_nonneg (by linarith [(hs _ (hm 0)).1, (hs _ (hm (Fin.last n))).2])] at ht
  rw [hn, Nat.cast_succ]
  change (n:ℝ)*d ≤ _ at h₁
  linarith

theorem shell_gap {R r a b θ : ℝ} (hR : 75 ≤ R)
    (hr : 17/2 ≤ r^2) (hr' : 2.915 ≤ r) (hr'' : r ≤ 3.015)
    (ha : R+r ≤ a) (hb : R+r ≤ b)
    (ha' : a ≤ R+0.97+Real.sqrt 2*r) (hb' : b ≤ R+0.97+Real.sqrt 2*r)
    (hsep : (2*r)^2 ≤ polarSq a b θ) :
    5.38/(R+5.24) ≤ |θ| := by
  have hs : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.mpr (by norm_num)
  have hs' := mul_le_mul_of_nonneg_right hs (show 0 ≤ r by linarith)
  have h₁ : (a-b)^2 ≤ 2.222^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2.222+a-b by linarith)
      (show 0 ≤ 2.222-(a-b) by linarith)]
  have h₂ : 0 ≤ a*b := mul_nonneg (by linarith) (by linarith)
  have h₃ : a*b ≤ (R+5.24)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h₄ : 2*(1-cos θ) ≤ θ^2 := by
    have h := sin_sq_le_sq (x := θ/2)
    rw [sin_sq_eq_half_sub, show 2*(θ/2) = θ by ring] at h
    linarith
  unfold polarSq at hsep
  rw [div_le_iff₀ (by linarith)]
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (by linarith))
  rw [mul_pow, sq_abs]
  linarith only [hr, h₁, hsep, mul_le_mul_of_nonneg_left h₄ h₂,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg θ)]

namespace Classes
variable {A : Arrangement} (C : Classes A)

def collarMiddle (d : DiscAddress A) : Finset (DiscAddress A) := by
  classical
  exact (A.finite_positions_in_closedBall d.position (C.R+0.97+Real.sqrt 2*C.r)).toFinset.filter
    (fun e => e.size = C.r)

theorem collar_middle_mem (d e : DiscAddress A) :
    e ∈ C.collarMiddle d ↔ dist e.position d.position ≤ C.R+0.97+Real.sqrt 2*C.r ∧
      e.size = C.r := by
  classical
  rw [collarMiddle, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred, Metric.mem_closedBall]

theorem collar_middle_count (hR : 75 ≤ C.R) (hr : 17/2 ≤ C.r^2)
    (hr' : C.r^2 ≤ 581/64) (d : DiscAddress A) (hd : d.size = C.R) :
    ((C.collarMiddle d).card:ℝ) ≤ 2*π*(C.R+5.24)/5.38 := by
  classical
  let s := C.collarMiddle d
  let f := fun e : DiscAddress A => neighbourAngle (e.position-d.position)
  have hR' := C.hR
  have hr₀ : 2.915 ≤ C.r := by nlinarith [C.hs']
  have hr₁ : C.r ≤ 3.015 := by nlinarith [C.hs']
  have hgap (e k : DiscAddress A) (he : e ∈ s) (hk : k ∈ s) (hne : e ≠ k) :
      5.38/(C.R+5.24) ≤ |f e-f k| ∧ 5.38/(C.R+5.24) ≤ |f e-f k+2*π| := by
    obtain ⟨he₁,he₂⟩ := (C.collar_middle_mem _ _).mp he
    obtain ⟨hk₁,hk₂⟩ := (C.collar_middle_mem _ _).mp hk
    have hn (u : DiscAddress A) (hu : u.size = C.r) :
        C.R+C.r ≤ dist u.position d.position := by
      have hne : u ≠ d := by
        intro h
        rw [h, hd] at hu
        exact C.hrR.ne hu.symm
      have hh := DiscAddress.separation hne
      rw [hu, hd, add_comm] at hh
      exact hh
    have h := DiscAddress.separation hne
    rw [he₂,hk₂,← two_mul] at h
    have h' := pow_le_pow_left₀ (by linarith : 0 ≤ 2*C.r) h 2
    rw [← dist_sub_right _ _ d.position, polar_sq] at h'
    have hsep : (2*C.r)^2 ≤ polarSq (dist e.position d.position)
        (dist k.position d.position) (f e-f k) := by
      rw [dist_eq_norm,dist_eq_norm,polarSq]
      unfold f
      rw [neighbourAngle_cos]
      exact h'
    refine ⟨shell_gap hR hr hr₀ hr₁ (hn e he₂) (hn k hk₂) he₁ hk₁ hsep, ?_⟩
    apply shell_gap hR hr hr₀ hr₁ (hn e he₂) (hn k hk₂) he₁ hk₁
    simpa only [polarSq, cos_add_two_pi] using hsep
  have hp : 0 < 5.38/(C.R+5.24) := by positivity
  have hinj : Set.InjOn f s := by
    intro e he k hk h
    by_contra hne
    have h' := (hgap e k he hk hne).1
    rw [h,sub_self,abs_zero] at h'
    exact hp.not_ge h'
  have hcnt := circular_count hp (s.image f) (fun x hx => by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact neighbourAngle_range _)
    (fun x hx y hy hne => by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
      exact hgap e k he hk (ne_of_apply_ne f hne)) (by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [pi_gt_three])
  rw [card_image_iff.mpr hinj] at hcnt
  rw [le_div_iff₀ (by norm_num)]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hcnt
  exact hcnt

end Classes
end
end GlobalOptimality
