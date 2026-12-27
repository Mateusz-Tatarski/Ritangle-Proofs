import GlobalOptimality.ArcPhysical
import GlobalOptimality.ArcNeighbours
import GlobalOptimality.NearMisses

namespace GlobalOptimality

open MovingArc Real Set Finset
open scoped Classical

noncomputable section

namespace Classes

variable {A : Arrangement} (C : Classes A)

def neighbourAngle (z : ℂ) : ℝ := if z.arg < 0 then z.arg+2*π else z.arg

theorem neighbourAngle_range (z : ℂ) : 0 ≤ neighbourAngle z ∧ neighbourAngle z < 2*π := by
  unfold neighbourAngle
  split <;> constructor <;> linarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, pi_pos]

theorem neighbourAngle_cos (z w : ℂ) :
    cos (neighbourAngle z-neighbourAngle w) = cos (z.arg-w.arg) := by
  unfold neighbourAngle
  split_ifs
  · congr 1
    ring
  · rw [show z.arg+2*π-w.arg = z.arg-w.arg+2*π by ring, cos_add_two_pi]
  · rw [show z.arg-(w.arg+2*π) = z.arg-w.arg-2*π by ring, cos_sub_two_pi]
  · rfl

theorem neighbourAngle_window (z : ℂ) (δ θ : ℝ) :
    inWindow (neighbourAngle z) δ θ ↔ inWindow z.arg δ θ := by
  unfold inWindow neighbourAngle
  split
  · rw [show θ-(z.arg+2*π) = θ-z.arg-2*π by ring, cos_sub_two_pi]
  · rfl

def arcNeighbours (a : DiscAddress A) : Finset (DiscAddress A) :=
  (A.finite_positions_in_closedBall a.position (2*C.R+2*0.97)).toFinset.filter
    fun d => d.size = C.R ∧ d ≠ a

theorem mem_arcNeighbours (a d : DiscAddress A) :
    d ∈ C.arcNeighbours a ↔ dist d.position a.position ≤ 2*C.R+2*0.97 ∧
      d.size = C.R ∧ d ≠ a := by
  rw [arcNeighbours, mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq, Metric.mem_closedBall]

theorem arcNeighbours_card (a : DiscAddress A) (ha : a.size = C.R) (hR : 75 ≤ C.R) :
    (C.arcNeighbours a).card ≤ 6 := by
  apply at_most_six _ (fun d => neighbourAngle (d.position-a.position))
    (fun d => dist d.position a.position) hR
  · exact fun _ _ => neighbourAngle_range _
  · intro d hd
    obtain ⟨hh,hd',hne⟩ := (C.mem_arcNeighbours a d).mp hd
    have hl := DiscAddress.separation hne
    rw [ha,hd'] at hl
    exact ⟨by linarith, hh⟩
  · intro d hd e he hne
    have h := DiscAddress.separation hne
    rw [((C.mem_arcNeighbours a d).mp hd).2.1, ((C.mem_arcNeighbours a e).mp he).2.1,
      ← two_mul] at h
    have h' := pow_le_pow_left₀ (show 0 ≤ 2*C.R by linarith) h 2
    rw [← dist_sub_right _ _ a.position, polar_sq] at h'
    rw [dist_eq_norm,dist_eq_norm,polarSq,neighbourAngle_cos]
    exact h'

theorem arc_exterior {b : Band} (hR : (b.A:ℝ) ≤ C.R)
    (a : DiscAddress A) (ha : a.size = C.R) (θ : ℝ)
    (hgood : ∀ d ∈ C.arcNeighbours a,
      ¬ inWindow (neighbourAngle (d.position-a.position)) (b.eta+b.ell/(b.A:ℝ)) θ)
    (z : ℂ) (hz : C.R < dist z a.position) (hz' : dist z a.position ≤ C.R+0.97)
    (hw : inWindow (z-a.position).arg (b.ell/C.R) θ)
    (d : DiscAddress A) (hd : d.size = C.R) (hne : d ≠ a) :
    C.R+0.97 < dist z d.position := by
  by_contra! h
  have hd' : d ∈ C.arcNeighbours a := by
    apply (C.mem_arcNeighbours a d).mpr
    exact ⟨by linarith [dist_triangle d.position z a.position,dist_comm z d.position],hd,hne⟩
  have hp := DiscAddress.separation hne
  rw [ha,hd,← two_mul] at hp
  have hn := (neighbourAngle_window _ _ _).not.mp (hgood d hd')
  have h0 : 0 < dist z a.position := C.hR.trans hz
  have hu := b.unique_site hR hp h0 hz' hw hn
  rw [dist_eq_norm, dist_eq_norm] at hu
  have hu' := pow_le_pow_left₀ dist_nonneg h 2
  rw [← dist_sub_right _ _ a.position, polar_sq] at hu'
  unfold polarSq at hu'
  unfold polarSq at hu
  nlinarith

/-- In a retained angular window a site that does not count as a
near miss has a middle owner. -/
theorem arc_cover {b : Band} (hR : (b.A:ℝ) ≤ C.R)
    (a : Fin A.orbitCount × FinalDensity.Period) (ha : a.1 ∈ C.large) (θ : ℝ)
    (hgood : ∀ d ∈ C.arcNeighbours ⟨a.1,a.2.1,a.2.2⟩,
      ¬ inWindow (neighbourAngle (d.position-A.orbitPosition a.1 a.2))
        (b.eta+b.ell/(b.A:ℝ)) θ)
    (p : ℤ × ℤ) (hz : C.R < dist (grid p.1 p.2) (A.orbitPosition a.1 a.2))
    (hz' : dist (grid p.1 p.2) (A.orbitPosition a.1 a.2) ≤ C.R+0.97)
    (hw : inWindow (grid p.1 p.2-A.orbitPosition a.1 a.2).arg (b.ell/C.R) θ)
    (hmiss : p ∉ C.nearMisses.sites a) :
    ∃ d : DiscAddress A, d.size = C.r ∧ dist d.position (grid p.1 p.2) ≤ C.r := by
  have ha' : (DiscAddress.mk a.1 a.2.1 a.2.2).size = C.R := (mem_filter.mp ha).2
  rw [A.orbitPosition_address] at hz hz' hw hgood
  let e := DiscAddress.mk a.1 a.2.1 a.2.2
  have he (d : DiscAddress A) (hd : d.size = C.R) (hne : d ≠ e) :
      C.R+0.97 < dist (grid p.1 p.2) d.position :=
    C.arc_exterior hR e ha' θ hgood _ hz hz' hw d hd hne
  by_contra h
  apply hmiss
  rw [C.mem_nearMisses]
  refine ⟨by rw [A.orbitPosition_address]; exact hz', ?_⟩
  intro d
  constructor
  · intro hd hne
    exact he d hd (fun hde => hne (by rw [hde]))
  · intro hd
    rcases C.all d.index with hs|hr|hR'
    · exact False.elim (hd.not_ge hs.le)
    · by_contra! h'
      exact h ⟨d,hr,by rw [dist_comm]; exact h'.trans_eq hr⟩
    · change d.size = C.R at hR'
      rw [hR']
      by_cases he' : d = e
      · subst d
        exact hz
      · exact (by linarith [he d hR' he'])

/-- The computational slope-bin condition is the sole additional
hypothesis for the near-miss count in this radius band. -/
theorem near_arc_from_bins (b : Band) (hR : (b.A:ℝ) ≤ C.R)
    (hr : 17/2 ≤ C.r^2) (hr' : C.r^2 ≤ 581/64)
    (hcheck : ∀ i < 256, checkBin b i = true)
    (a : Fin A.orbitCount × FinalDensity.Period) (ha : a.1 ∈ C.large) :
    2*π*C.R*b.h ≤ (C.nearMisses.sites a).card := by
  let c := A.orbitPosition a.1 a.2
  let e := DiscAddress.mk a.1 a.2.1 a.2.2
  have he : e.size = C.R := (mem_filter.mp ha).2
  have he' : c = e.position := A.orbitPosition_address _ _
  let O := {w : ℂ | ∃ d : DiscAddress A, d.size = C.r ∧ d.position = w}
  have hsep : ∀ d ∈ O, ∀ f ∈ O, d ≠ f → 2*C.r ≤ dist d f := by
    rintro _ ⟨d,hd,rfl⟩ _ ⟨f,hf,rfl⟩ hne
    have h := DiscAddress.separation (show d ≠ f from fun hs => hne (congrArg _ hs))
    rw [hd,hf,← two_mul] at h
    exact h
  have hl : ∀ d ∈ O, C.R+C.r ≤ dist d c := by
    rintro _ ⟨d,hd,rfl⟩
    have h := DiscAddress.separation (show d ≠ e from fun hs =>
      C.hrR.ne (hd.symm.trans ((congrArg DiscAddress.size hs).trans he)))
    rw [hd,he,add_comm] at h
    rw [he']
    exact h
  have hr0 : 2.915 ≤ C.r := by nlinarith [C.hs']
  have hr1 : C.r ≤ 3.015 := by nlinarith [C.hs']
  apply C.near_arc hR a (C.arcNeighbours e) (fun d => neighbourAngle (d.position-c))
    (C.arcNeighbours_card _ he (b.lower_radius.trans hR)) (binFunction b)
    (binFunction_integrable b) (binFunction_clip b) (binFunction_lower b)
  intro θ _ hgood
  let T := C.nearMisses.sites a
  let w := fun p : ℤ × ℤ => inWindow (grid p.1 p.2-c).arg (b.ell/C.R) θ
  have h : (∑ p ∈ T, window (grid p.1 p.2-c).arg (b.ell/C.R) θ) =
      ((T.filter w).card : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro p _
    simp only [window, indicator, w, mem_ofPred_eq]
  rw [h]
  apply binFunction_upper b θ _ (by positivity)
  intro j hj i hi α hα hθ
  subst θ
  apply Nat.cast_le.mpr
  apply actual_bin b hR hr0 hr1 c O hl hsep T j hj i hi (hcheck i hi) α hα
  intro p
  dsimp only
  intro h1 h2 h3 h4
  obtain ⟨d,hd,hd'⟩ := C.arc_cover hR a ha _ hgood p h1 h2 h3 h4
  exact ⟨d.position,⟨d,hd,rfl⟩,hd'⟩

end Classes
end
end GlobalOptimality
