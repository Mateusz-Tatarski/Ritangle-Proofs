module

public import GlobalOptimality.ArcBoxes

@[expose] public section

namespace GlobalOptimality.MovingArc

open Real

noncomputable section

theorem candidate_injective (i j : ℕ) : Function.Injective (candidate i j) := by
  intro a b he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp [candidate] at h1 h2
  have h3 : (a:ℤ)/2 = (b:ℤ)/2 := by omega
  rw [h3] at h2
  omega

theorem candidateInterval_sound (band : Band) {i j a : ℕ} {v b : ℝ}
    (hv : i/256 ≤ v) (hv' : v ≤ (i+1:ℝ)/256)
    (hb : j/64 ≤ b) (hb' : b ≤ (j+1:ℝ)/64)
    {p : TickInterval} (hp : candidateInterval band i j a = some p) :
    let (x,y) := candidate i j a
    let z := (y-(b+x*v))/√(1+v^2)
    let t := x*√(1+v^2)+v*z
    let U := z+(|t|+0.708)^2/(2*band.A)
    0 < z ∧ |t|+0.708 < band.ell ∧ U ≤ 0.97 ∧
    ∀ k < 700, t-deviation U-band.slack ≤ tickCoord k →
      tickCoord k ≤ t+deviation U+band.slack → p.1 ≤ k ∧ k ≤ p.2 := by
  obtain ⟨hq,hql,hqU⟩ := slope_bounds hv hv'
  let x := (candidate i j a).1
  let y := (candidate i j a).2
  obtain ⟨hl,hh⟩ := intercept_bounds x hv hv' hb hb'
  have hy : ((j:ℤ)+1)*4+x*i+max 0 x < 256*y := by
    unfold y x
    dsimp [candidate]
    omega
  exact testInterval_sound band hq hql (by push_cast; exact hqU) hv hv' hl hh hy hp

/-- If an interval was not hit, the associated lattice site contributes
a distinct miss. The conclusion is valid for every accepted intercept bin. -/
theorem bin_count (band : Band) {i j : ℕ} (hj : j < 64) (hc : checkBin band i = true)
    (s : Finset ℕ) (hs : Spaced band.gap s) (hsize : ∀ k ∈ s, k < 700)
    (near : Finset (ℤ × ℤ))
    (hmiss : ∀ a < 54, ∀ p, candidateInterval band i j a = some p →
      unhit s p = true → candidate i j a ∈ near) :
    band.m i ≤ near.card := by
  unfold checkBin at hc
  dsimp only at hc
  split at hc
  · omega
  have h := of_decide_eq_true (List.all_eq_true.mp hc j (List.mem_range.mpr hj))
  apply h.trans
  apply (dpMissed_sound hs band.gap_pos hsize _).trans
  let f := fun a => (candidateInterval band i j a).any (unhit s)
  let xs := (List.range 54).filter f
  have h1 : (tests band i j).countP (unhit s) = xs.length := by
    unfold tests xs f
    generalize List.range 54 = as
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.filterMap_cons, List.filter_cons]
      cases candidateInterval band i j a with
      | none => simpa using ih
      | some p =>
        rw [List.countP_cons]
        cases he : unhit s p <;> simp [he, ih]
  rw [h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter f),
    ← Finset.card_image_of_injective _ (candidate_injective i j)]
  apply Finset.card_le_card
  intro site hsite
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hsite
  obtain ⟨ha',hmiss'⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
  cases hp : candidateInterval band i j a with
  | none => simp [f,hp] at hmiss'
  | some p =>
    exact hmiss a (List.mem_range.mp ha') p hp (by simpa [f,hp] using hmiss')

/-- A successful numerical bin test applies to any configuration in
that bin. An owner direction β is expressed as an unwrapped angle
relative to the arc midpoint, and its rounded tick is in s. -/
theorem bin_geometry (band : Band) {i j : ℕ} {v b R t₀ : ℝ}
    (hj : j < 64) (hc : checkBin band i = true)
    (hv : i/256 ≤ v) (hv' : v ≤ (i+1:ℝ)/256)
    (hb : j/64 ≤ b) (hb' : b ≤ (j+1:ℝ)/64)
    (hR : (band.A:ℝ) ≤ R) (ht₀ : |t₀| ≤ 0.708)
    (s : Finset ℕ) (hs : Spaced band.gap s) (hsize : ∀ k ∈ s, k < 700)
    (near : Finset (ℤ × ℤ))
    (hcover : ∀ x y : ℤ,
      let z := (y-(b+x*v))/√(1+v^2)
      let t := x*√(1+v^2)+v*z
      let u := √((R+z)^2+(t-t₀)^2)-R
      let α := arctan ((t-t₀)/(R+z))
      0 < z → 0 < u → u ≤ 0.97 → |R*α| < band.ell → (x,y) ∉ near →
      ∃ β : ℝ, ∃ k ∈ s, |R*β-R*α| ≤ deviation u ∧ |tickCoord k - (R*β+t₀)| ≤ 0.025) :
    band.m i ≤ near.card := by
  apply bin_count band hj hc s hs hsize near
  intro a _ p hp hu
  by_contra hn
  obtain ⟨hz,ht,hU,htick⟩ := candidateInterval_sound band hv hv' hb hb' hp
  obtain ⟨hu',huU,ha,herr⟩ := band.site_bounds hR hz ht₀ ht hU
  obtain ⟨β,k,hk,hdev,hround⟩ := hcover _ _ hz hu' (huU.trans hU) ha hn
  obtain ⟨hl,hh⟩ := band.tick_interval huU hU hdev herr hround
  exact of_decide_eq_true hu ⟨k,hk,htick k (hsize k hk) hl hh⟩

end
end GlobalOptimality.MovingArc
