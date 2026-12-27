import GlobalOptimality.CriticalGrants

/-! # Four possible footprint enlargements for an unrounded centre

The local coordinate system has the half-integer point at (1/2,1/2)
and the displacement in the first octant. -/

namespace GlobalOptimality.Critical

open Finset

def A0 : Finset Site := grant \ {(-2,-1),(-1,-2),(-2,2)}
def A1 : Finset Site := (A0.erase (-2,0)) ∪ {(3,3),(4,1)}
def A2 : Finset Site := (A0.erase (2,-2)) ∪ {(3,3)}
def A3 : Finset Site := ((A1.erase (2,-2)).erase (0,-2)) ∪ {(1,4)}

def footprints : Finset (Finset Site) := {A0,A1,A2,A3}

theorem footprint_card : A0.card = 29 ∧ A1.card = 30 ∧ A2.card = 29 ∧ A3.card = 29 := by
  decide +kernel

noncomputable def loc (u v : ℝ) : ℂ := point (1/2+u) (1/2+v)

noncomputable def siteDist (u v : ℝ) (p : Site) : ℝ :=
  ((p.1:ℝ)-1/2-u)^2+((p.2:ℝ)-1/2-v)^2

theorem siteDist_eq (u v : ℝ) (p : Site) :
    siteDist u v p = dist (grid p.1 p.2) (loc u v)^2 := by
  rw [loc,grid,dist_point_sq]
  unfold siteDist
  ring

structure Folded (u v : ℝ) : Prop where
  v0 : 0 ≤ v
  vu : v ≤ u
  u1 : u ≤ 1/2
  outside : 0.36^2 < u^2+v^2

theorem Folded.u0 {u v : ℝ} (h : Folded u v) : 0.254 < u := by
  have hu := h.v0.trans h.vu
  nlinarith [h.outside, h.v0, h.vu]

theorem Folded.v1 {u v : ℝ} (h : Folded u v) : v ≤ 1/2 := h.vu.trans h.u1

theorem Folded.reached {u v : ℝ} (h : Folded u v) {p : Site}
    (hp : siteDist u v p ≤ 581/64) :
    p ∈ A0 ∨ p = (3,3) ∨ p = (4,1) ∨ p = (1,4) := by
  have hu := h.u0
  have hv := h.v0
  have hle := h.vu
  have hu' := h.u1
  have hv' := h.v1
  have hsq := h.outside
  have hm : halfSq p ≤ 50 := by
    have h1 : dist (grid p.1 p.2) (loc u v) ≤ 3.013 := by
      rw [siteDist_eq] at hp
      nlinarith
    have h2 : dist (loc u v) (centre 0) ≤ 0.708 := by
      have h := dist_point_sq (1/2+u) (1/2+v) (1/2) (1/2)
      change dist (point (1/2+u) (1/2+v)) (point (0+1/2) (0+1/2)) ≤ 0.708
      rw [zero_add]
      nlinarith
    have h3 : dist (grid p.1 p.2) (centre 0) ≤ 3.721 :=
      (dist_triangle _ (loc u v) _).trans (by linarith)
    have h4 : (halfSq p:ℝ) < 58 := by
      rw [← show (4:ℝ)*dist (grid p.1 p.2) (centre 0)^2 = (halfSq p:ℝ) by simpa using site_sq 0 p]
      nlinarith [dist_nonneg (x := grid p.1 p.2) (y := centre 0)]
    have h5 : halfSq p < 58 := by exact_mod_cast h4
    have hx : -3 ≤ p.1 ∧ p.1 ≤ 4 := by
      unfold halfSq at h5
      constructor <;> nlinarith [sq_nonneg (2*p.2-1)]
    have hy : -3 ≤ p.2 ∧ p.2 ≤ 4 := by
      unfold halfSq at h5
      constructor <;> nlinarith [sq_nonneg (2*p.1-1)]
    have ht : ∀ p ∈ Icc (-3:ℤ) 4 ×ˢ Icc (-3:ℤ) 4, halfSq p < 58 → halfSq p ≤ 50 :=
      by decide +kernel
    exact ht p (mem_product.mpr ⟨mem_Icc.mpr hx, mem_Icc.mpr hy⟩) h5
  by_cases hs : halfSq p < 50
  · left
    refine mem_sdiff.mpr ⟨(grant_mem p).mpr (half_gap _ hs), ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl|rfl) <;> norm_num [siteDist] at hp <;> nlinarith
  · have hp' := (shell_mem p).mpr (by omega)
    have ht : ∀ p ∈ shell, p = (3,3) ∨ p = (4,1) ∨ p = (1,4) ∨
        p = (-3,0) ∨ p = (-3,1) ∨ p = (-2,-2) ∨ p = (-2,3) ∨
        p = (0,-3) ∨ p = (1,-3) ∨ p = (3,-2) ∨ p = (4,0) ∨ p = (0,4) := by
      decide +kernel
    rcases ht p hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    all_goals norm_num [siteDist] at hp; nlinarith


theorem Folded.footprint {u v : ℝ} (h : Folded u v) {F : Finset Site}
    (hp : ∀ p ∈ F, siteDist u v p ≤ 581/64) :
    ∃ A ∈ footprints, F ⊆ A ∧
      (A = A1 ∨ A = A2 ∨ A = A3 → 0.369 < u) ∧
      (A = A3 → siteDist u v (1,4) ≤ 581/64) := by
  have hu := h.u0
  have hv := h.v0
  have hle := h.vu
  have hu' := h.u1
  have hv' := h.v1
  have hsq := h.outside
  have hP : (3,3) ∈ F → 0.738 < u+v := by
    intro hP
    have h1 := hp _ hP
    norm_num [siteDist] at h1
    by_contra! hn
    nlinarith [sq_nonneg (u-v)]
  have hX : (4,1) ∈ F → 0.487 < u := by
    intro hX
    have h1 := hp _ hX
    norm_num [siteDist] at h1
    nlinarith [sq_nonneg (1/2-v)]
  by_cases hY : (1,4) ∈ F
  · have hY' := hp _ hY
    have hv0 : 0.487 < v := by norm_num [siteDist] at hY'; nlinarith
    refine ⟨A3,by simp [footprints], ?_, fun _ => by linarith,fun _ => hY'⟩
    intro p hp'
    rcases h.reached (hp _ hp') with h0|rfl|rfl|rfl
    · have h1 := hp _ hp'
      have h2 : p ≠ (-2,0) := by intro he; subst p; norm_num [siteDist] at h1; nlinarith
      have h3 : p ≠ (2,-2) := by intro he; subst p; norm_num [siteDist] at h1; nlinarith
      have h4 : p ≠ (0,-2) := by intro he; subst p; norm_num [siteDist] at h1; nlinarith
      simp [A3,A1,h0,h2,h3,h4]
    all_goals simp [A3,A1]
  by_cases hP' : (3,3) ∈ F
  · have hP'' := hP hP'
    by_cases hu0 : 0.42 ≤ u
    · refine ⟨A1,by simp [footprints],?_,fun _ => by linarith,fun he => by
        have hne : A1 ≠ A3 := by decide +kernel
        contradiction⟩
      intro p hp'
      rcases h.reached (hp _ hp') with h0|rfl|rfl|rfl
      · have h1 := hp _ hp'
        have h2 : p ≠ (-2,0) := by
          intro he
          subst p
          norm_num [siteDist] at h1
          nlinarith [sq_nonneg (u-0.42),sq_nonneg (v-0.318)]
        simp [A1,h0,h2]
      · simp [A1]
      · simp [A1]
      · contradiction
    · refine ⟨A2,by simp [footprints],?_,fun _ => by linarith,fun he => by
        have hne : A2 ≠ A3 := by decide +kernel
        contradiction⟩
      intro p hp'
      rcases h.reached (hp _ hp') with h0|rfl|rfl|rfl
      · have h1 := hp _ hp'
        have h2 : p ≠ (2,-2) := by
          intro he
          subst p
          norm_num [siteDist] at h1
          nlinarith
        simp [A2,h0,h2]
      · simp [A2]
      · linarith [hX hp']
      · contradiction
  by_cases hX' : (4,1) ∈ F
  · have hu0 := hX hX'
    refine ⟨A1,by simp [footprints],?_,fun _ => by linarith,fun he => by
      have hne : A1 ≠ A3 := by decide +kernel
      contradiction⟩
    intro p hp'
    rcases h.reached (hp _ hp') with h0|rfl|rfl|rfl
    · have h1 := hp _ hp'
      have h2 : p ≠ (-2,0) := by intro he; subst p; norm_num [siteDist] at h1; nlinarith
      simp [A1,h0,h2]
    · contradiction
    · simp [A1]
    · contradiction
  refine ⟨A0,by simp [footprints],?_,fun he => ?_,fun he => ?_⟩
  · intro p hp'
    rcases h.reached (hp _ hp') with h0|rfl|rfl|rfl
    · exact h0
    all_goals contradiction
  · exact False.elim ((show ¬ (A0 = A1 ∨ A0 = A2 ∨ A0 = A3) by decide +kernel) he)
  · exact False.elim ((show A0 ≠ A3 by decide +kernel) he)


theorem Folded.A0_dist {u v : ℝ} (h : Folded u v) {p : Site} (hp : p ∈ A0) :
    siteDist u v p ≤ 10.25 := by
  have hu := h.u0
  have hv := h.v0
  have hle := h.vu
  have hu' := h.u1
  have hv' := h.v1
  have ht : ∀ p ∈ A0, (p.1 = -2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
      (p.2 = -2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2) ∨
      (-1 ≤ p.1 ∧ p.1 ≤ 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 3) ∨
      (p.1 = 3 ∧ -1 ≤ p.2 ∧ p.2 ≤ 2) := by decide +kernel
  unfold siteDist
  rcases ht p hp with ⟨hx,hy,hy'⟩|⟨hy,hx,hx'⟩|⟨hx,hx',hy,hy'⟩|⟨hx,hy,hy'⟩
  · have hy0 : (0:ℝ) ≤ p.2 := by exact_mod_cast hy
    have hy1 : (p.2:ℝ) ≤ 1 := by exact_mod_cast hy'
    rw [hx]
    push_cast
    nlinarith
  · have hx0 : (0:ℝ) ≤ p.1 := by exact_mod_cast hx
    have hx1 : (p.1:ℝ) ≤ 2 := by exact_mod_cast hx'
    rw [hy]
    push_cast
    have h1 : ((p.1:ℝ)-1/2-u)^2 ≤ (1.5-v)^2 := by
      rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (by linarith)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hv')]
  · have hx0 : (-1:ℝ) ≤ p.1 := by exact_mod_cast hx
    have hx1 : (p.1:ℝ) ≤ 2 := by exact_mod_cast hx'
    have hy0 : (-1:ℝ) ≤ p.2 := by exact_mod_cast hy
    have hy1 : (p.2:ℝ) ≤ 3 := by exact_mod_cast hy'
    have h1 : ((p.1:ℝ)-1/2-u)^2 ≤ 2^2 := by
      rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (by norm_num)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have h2 : ((p.2:ℝ)-1/2-v)^2 ≤ 2.5^2 := by
      rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (by norm_num)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  · have hy0 : (-1:ℝ) ≤ p.2 := by exact_mod_cast hy
    have hy1 : (p.2:ℝ) ≤ 2 := by exact_mod_cast hy'
    have h1 : ((p.2:ℝ)-1/2-v)^2 ≤ 2^2 := by
      rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (by norm_num)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [hx]
    push_cast
    nlinarith

set_option maxHeartbeats 1000000 in
theorem Folded.enlarge {u v : ℝ} (h : Folded u v) {F : Finset Site}
    (hp : ∀ p ∈ F, siteDist u v p ≤ 581/64) :
    ∃ A ∈ footprints, F ⊆ A ∧ ∀ p ∈ A, siteDist u v p ≤ 3.34^2 := by
  obtain ⟨A,hA,hF,hu,hY⟩ := h.footprint hp
  refine ⟨A,hA,hF,?_⟩
  intro p hp
  have hv := h.v0
  have hu' := h.u1
  have hv' := h.v1
  have hp' : p ∈ A0 ∨ p = (3,3) ∨ p = (4,1) ∨ p = (1,4) := by
    have h0 : ∀ T ∈ footprints, ∀ q ∈ T, q ∈ A0 ∨ q = (3,3) ∨ q = (4,1) ∨ q = (1,4) :=
      by decide +kernel
    exact h0 A hA p hp
  rcases hp' with hp'|rfl|rfl|rfl
  · exact (h.A0_dist hp').trans (by norm_num)
  · have h1 : A ≠ A0 := by intro he; subst A; exact (show (3,3) ∉ A0 by decide +kernel) hp
    have h2 := hu (by simpa [footprints,h1] using hA)
    norm_num [siteDist]
    nlinarith
  · have h1 : A ≠ A0 := by intro he; subst A; exact (show (4,1) ∉ A0 by decide +kernel) hp
    have h2 := hu (by simpa [footprints,h1] using hA)
    norm_num [siteDist]
    nlinarith
  · have h1 : A = A3 := by
      simp only [footprints,mem_insert,mem_singleton] at hA
      rcases hA with rfl|rfl|rfl|rfl
      · exact False.elim ((show (1,4) ∉ A0 by decide +kernel) hp)
      · exact False.elim ((show (1,4) ∉ A1 by decide +kernel) hp)
      · exact False.elim ((show (1,4) ∉ A2 by decide +kernel) hp)
      · rfl
    exact (hY h1).trans (by norm_num)

end GlobalOptimality.Critical
