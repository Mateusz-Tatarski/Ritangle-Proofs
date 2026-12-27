module

public import GlobalOptimality.ArcOwners

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real Set
open scoped Classical

noncomputable section

theorem Frame.site_map (F : Frame) (s t : ℤ) :
    ∃ f : ℤ × ℤ → ℤ × ℤ, Function.Injective f ∧
      ∀ x y, grid (f (x,y)).1 (f (x,y)).2 = F.send (grid (s+x) (t+y)) := by
  have hex : ∀ p : ℤ × ℤ, ∃ q : ℤ × ℤ, grid q.1 q.2 = F.send (grid (s+p.1) (t+p.2)) := by
    intro p
    obtain ⟨a,b,h⟩ := F.send_grid (s+p.1) (t+p.2)
    exact ⟨(a,b), h.symm⟩
  choose f hf using hex
  refine ⟨f, ?_, fun x y => hf (x,y)⟩
  intro p q he
  have h := F.send_inj ((hf p).symm.trans ((congrArg (fun a => grid a.1 a.2) he).trans (hf q)))
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [grid,point] at h1 h2
  exact Prod.ext h1 h2

theorem round_half_open {x : ℝ} (hx : |x| < 16) :
    ∃ j < 700, |tickCoord j-x| ≤ 0.025 ∧ x-tickCoord j < 0.025 := by
  let y := 20*x + 350 + 0.5
  have h := abs_lt.mp hx
  have hy : 0 ≤ y := by unfold y; linarith
  have h0 := Nat.floor_le hy
  have h1 := Nat.lt_floor_add_one y
  refine ⟨⌊y⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.floor_lt hy]
    unfold y
    norm_num
    linarith
  · unfold tickCoord y at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · unfold tickCoord y at *
    linarith

def ownerTicks (O : Set ℂ) (F : Frame) (θ t₀ R r : ℝ) (c : ℂ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range 700).filter fun k => ∃ d ∈ O, dist d c ≤ R+r+0.97 ∧
    |tickCoord k - (R*(-(localPoint F θ (d-c)).arg)+t₀)| ≤ 0.025 ∧
    R*(-(localPoint F θ (d-c)).arg)+t₀-tickCoord k < 0.025

theorem ownerTicks_spaced (band : Band) {R r : ℝ} (hR : (band.A:ℝ) ≤ R)
    (hr : 2.915 ≤ r) (hr' : r ≤ 3.015)
    (O : Set ℂ) (F : Frame) (θ t₀ : ℝ) (c : ℂ)
    (hl : ∀ d ∈ O, R+r ≤ dist d c)
    (hs : ∀ d ∈ O, ∀ e ∈ O, d ≠ e → 2*r ≤ dist d e) :
    Spaced band.gap (ownerTicks O F θ t₀ R r c) := by
  intro i hi j hj hij
  obtain ⟨u,hu,huc,hi',hu'⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨v,hv,hvc,hj',hv'⟩ := (Finset.mem_filter.mp hj).2
  have hne : u ≠ v := by
    intro he
    subst v
    unfold tickCoord at hi' hj' hu' hv'
    rw [abs_le] at hi' hj'
    have he : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith
  have h := owner_separation band hR hr hr'
    (c := localPoint F θ (u-c)) (d := localPoint F θ (v-c))
    (by rw [localPoint_norm, ← dist_eq_norm]; exact hl _ hu)
    (by rw [localPoint_norm, ← dist_eq_norm]; exact huc)
    (by rw [localPoint_norm, ← dist_eq_norm]; exact hl _ hv)
    (by rw [localPoint_norm, ← dist_eq_norm]; exact hvc)
    (by rw [localPoint_dist, dist_sub_right]; exact hs _ hu _ hv hne)
    hi' hj'
  omega

/-- The physical sites in a retained arc satisfy the bin's lower bound.
All centre directions have been unwrapped into the same local frame. -/
theorem actual_bin (band : Band) {R r : ℝ} (hR : (band.A:ℝ) ≤ R)
    (hr : 2.915 ≤ r) (hr' : r ≤ 3.015)
    (c : ℂ) (O : Set ℂ)
    (hl : ∀ d ∈ O, R+r ≤ dist d c)
    (hs : ∀ d ∈ O, ∀ e ∈ O, d ≠ e → 2*r ≤ dist d e)
    (near : Finset (ℤ × ℤ))
    (j : ℕ) (hj : j < 8) (i : ℕ) (hi : i < 256)
    (hc : checkBin band i = true)
    (α : ℝ) (ha : α ∈ Icc (slopeAngle i) (slopeAngle (i+1)))
    (hcover : ∀ p : ℤ × ℤ, let z := grid p.1 p.2
      R < dist z c → dist z c ≤ R+0.97 →
      inWindow (z-c).arg (band.ell/R) (octant j α) → p ∉ near →
      ∃ d ∈ O, dist d z ≤ r) :
    band.m i ≤ (near.filter fun p => inWindow (grid p.1 p.2-c).arg (band.ell/R) (octant j α)).card := by
  let θ := octant j α
  let v := tan α
  have h0 : 0 ≤ α := (arctan_nonneg.mpr (by positivity : 0 ≤ (i:ℝ)/256)).trans ha.1
  have h1 : α ≤ π/4 := by
    have h : (i+1:ℝ)/256 ≤ 1 := by
      have : (i:ℝ) ≤ 255 := by exact_mod_cast (show i ≤ 255 by omega)
      linarith
    apply ha.2.trans
    rw [slopeAngle, Nat.cast_add, Nat.cast_one, ← arctan_one]
    exact arctan_mono h
  have ha' : arctan v = α := arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  have hv : (i:ℝ)/256 ≤ v := arctan_strictMono.le_iff_le.mp (ha'.symm ▸ ha.1)
  have hv' : v ≤ (i+1:ℝ)/256 := by
    apply arctan_strictMono.le_iff_le.mp
    rw [ha']
    simpa [slopeAngle] using ha.2
  have hV : 0 ≤ v := le_trans (by positivity) hv
  have hV' : v ≤ 1 := arctan_strictMono.le_iff_le.mp (by rw [ha',arctan_one]; exact h1)
  obtain ⟨F,hF⟩ := octant_frame hj α
  have hn : F.send (normal v) = ray θ := by rw [normal_ray, ha']; exact hF
  obtain ⟨p,hp⟩ := F.send_surj (c + (R:ℂ)*F.send (normal v))
  obtain ⟨s,t,b,t₀,hb,hb',ht₀,he⟩ := tangent_shift p hV hV'
  have hshift : c + (R:ℂ)*F.send (normal v) =
      F.send (grid s t + point 0 b + (t₀:ℂ)*tangent v) := hp.symm.trans (congrArg _ he)
  obtain ⟨f,hfinj,hf⟩ := F.site_map s t
  classical
  let T := near.filter fun p => inWindow (grid p.1 p.2-c).arg (band.ell/R) θ
  let S := ownerTicks O F θ t₀ R r c
  have hS : Spaced band.gap S := ownerTicks_spaced band hR hr hr' O F θ t₀ c hl hs
  have hS' : ∀ k ∈ S, k < 700 := fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hR0 : 75 ≤ R := band.lower_radius.trans hR
  let m := min 63 ⌊64*b⌋₊
  have hm : m < 64 := by unfold m; omega
  have hm0 : (m:ℝ)/64 ≤ b := by
    have h := Nat.floor_le (show 0 ≤ 64*b by positivity)
    have h' : (m:ℝ) ≤ ⌊64*b⌋₊ := by exact_mod_cast min_le_right 63 ⌊64*b⌋₊
    linarith
  have hm1 : b ≤ (m+1:ℝ)/64 := by
    have h := Nat.lt_floor_add_one (64*b)
    unfold m
    rcases le_total 63 ⌊64*b⌋₊ with hl'|hl'
    · rw [min_eq_left hl']
      norm_num
      exact hb'
    · rw [min_eq_right hl']
      linarith
  apply le_trans _ (Finset.card_image_le (s := T) (f := Function.invFun f))
  apply bin_geometry band hm hc hv hv' hm0 hm1 hR ht₀ S hS hS' (T.image (Function.invFun f))
  intro x y
  dsimp only
  intro hz hu hu' hα hmiss
  let z := (y-(b+x*v))/√(1+v^2)
  let a := x*√(1+v^2)+v*z-t₀
  let u := √((R+z)^2+a^2)-R
  let q := grid (f (x,y)).1 (f (x,y)).2
  have hq : q-c = (↑(R+z):ℂ)*F.send (normal v) + (a:ℂ)*F.send (tangent v) := by
    unfold q
    rw [hf]
    exact relative_site F hshift x y
  have hloc : localPoint F θ (q-c) = point (R+z) (-a) := hq ▸ localPoint_site F hn _ _
  have hdist : dist q c = R+u := by
    rw [dist_eq_norm, ← localPoint_norm F θ, hloc, point_norm]
    unfold u
    ring
  have hR' : 0 < R := by linarith
  have hq0 : q-c ≠ 0 := norm_ne_zero_iff.mp (by rw [← dist_eq_norm,hdist]; linarith)
  have hz' : 0 < z := hz
  have hw : inWindow (q-c).arg (band.ell/R) θ := by
    rw [inWindow, localPoint_window F θ hq0, hloc, arg_point (by positivity), abs_neg, le_div_iff₀ hR']
    rw [abs_mul, abs_of_pos hR'] at hα
    exact (mul_comm _ _).le.trans hα.le
  have hnot : f (x,y) ∉ near := fun hf' => hmiss (Finset.mem_image.mpr
    ⟨f (x,y), Finset.mem_filter.mpr ⟨hf',hw⟩,Function.leftInverse_invFun hfinj _⟩)
  obtain ⟨d,hd,hcov⟩ := hcover (f (x,y)) (by linarith) (by linarith) hw hnot
  let w := localPoint F θ (d-c)
  have hdc : R+r ≤ ‖w‖ := by rw [localPoint_norm, ← dist_eq_norm]; exact hl d hd
  have hdq : dist w (point (R+z) (-a)) ≤ r := by
    rw [← hloc, localPoint_dist, dist_sub_right]
    exact hcov
  have hdev := owner_deviation hR0 hr hr' (u := u) hu hu' hz (by unfold u; ring) hdc hdq
  have hsize : |R*(-w.arg)+t₀| < 16 := by
    have h2 := hdev.trans (deviation_mono hu' le_rfl)
    have h3 := band.span
    unfold deviation at h2
    rw [abs_le] at h2 ht₀
    rw [abs_lt] at hα ⊢
    constructor <;> linarith
  obtain ⟨k,hk,hk',hkr⟩ := round_half_open hsize
  refine ⟨-w.arg,k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, d, hd, ?_, hk', hkr⟩,hdev,hk'⟩
  linarith [dist_triangle d q c]

end
end GlobalOptimality.MovingArc
