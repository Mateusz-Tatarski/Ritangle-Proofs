module

public import GlobalOptimality.OuterRow

@[expose] public section

namespace GlobalOptimality

/-- An individual disc in the infinite periodic extension. -/
structure DiscAddress (A : Arrangement) where
  index : Fin A.orbitCount
  i : ℤ
  j : ℤ

def DiscAddress.position {A : Arrangement} (d : DiscAddress A) : ℂ :=
  A.centre d.index + (d.i:ℂ)*A.u + (d.j:ℂ)*A.v

def DiscAddress.size {A : Arrangement} (d : DiscAddress A) : ℝ := A.radius d.index

theorem DiscAddress.separation {A : Arrangement} {d e : DiscAddress A} (hne : d ≠ e) :
    d.size+e.size ≤ dist d.position e.position := by
  apply A.separate
  by_contra! h
  rcases d with ⟨d,i,j⟩
  rcases e with ⟨e,a,b⟩
  obtain ⟨hd,hi,hj⟩ := h
  dsimp at hd hi hj
  subst e
  subst a
  subst b
  exact hne rfl

theorem Arrangement.covered_by_address (A : Arrangement) (x y : ℤ) :
    ∃ d : DiscAddress A, dist (grid x y) d.position ≤ d.size := by
  obtain ⟨j,a,b,h⟩ := A.cover x y
  exact ⟨⟨j,a,b⟩,h⟩

/-- A uniform certificate for the exterior horizontal row. The owner
radius cutoff is supplied by a separate geometric exclusion argument. -/
theorem Arrangement.outer_row_excludes (A : Arrangement) (central : DiscAddress A)
    {r₀ b t D H m E : ℝ} (n : ℕ)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ central.size)
    (hsmall : ∀ d : DiscAddress A, b ≤ d.size)
    (hgap : ((⌊central.position.im + central.size⌋ + 1 : ℤ) : ℝ) -
      central.position.im - central.size ≤ D)
    (hH : D+((n:ℝ)+1)^2/(8*r₀) ≤ H) (hHb : H ≤ b)
    (hm : 0 ≤ m) (hmD : D+1/(8*r₀) ≤ m)
    (hE : 0 ≤ E) (hEsq : (1+b/r₀)*H*(2*b-H) ≤ E^2)
    (hcut : 1+b/r₀+E+E < 2*b)
    (hend : 2*t < (n:ℝ) ∨ m < t ∧ m*(2*t-m) < (n:ℝ)^2/4)
    (howner : ∀ z : ℂ, ∀ d : DiscAddress A, d ≠ central →
      central.size < ‖z-central.position‖ →
      ‖z-central.position‖-central.size ≤ H →
      dist z d.position ≤ d.size → d.size ≤ t) : False := by
  classical
  let r := central.size
  let c := central.position
  have hr' : 0 < r := hr₀.trans_le hr
  obtain ⟨X,Y,hg,hg₁,hsite,hadj,hdist,hmid⟩ := outer_row_sites c r hr' n
  let gap := (Y:ℝ)-c.im-r
  let z := fun i : ℕ => grid (X+(i:ℤ)) Y
  let site := fun i : ℕ => z i-c
  -- The exterior row in this height range is unique.
  have hY : Y = ⌊c.im+r⌋+1 := by
    have hlt := Int.lt_floor_add_one (c.im+r)
    have hle := Int.floor_le (c.im+r)
    change 0 < gap at hg
    change gap ≤ 1 at hg₁
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hi : Y ≤ ⌊c.im+r⌋ := by omega
      have ht : (Y:ℝ) ≤ (⌊c.im+r⌋:ℤ) := by exact_mod_cast hi
      unfold gap at hg
      linarith
    · have hi : ⌊c.im+r⌋+2 ≤ Y := by omega
      have ht : ((⌊c.im+r⌋:ℤ):ℝ)+2 ≤ (Y:ℝ) := by exact_mod_cast hi
      unfold gap at hg₁
      linarith
  have hgD : gap ≤ D := by
    unfold gap
    rw [hY]
    exact hgap
  let d (i : ℕ) : DiscAddress A := (A.covered_by_address (X+(i:ℤ)) Y).choose
  have hcov (i : ℕ) : dist (z i) (d i).position ≤ (d i).size :=
    (A.covered_by_address (X+(i:ℤ)) Y).choose_spec
  have hnot (i : ℕ) (hi : i ≤ n) : d i ≠ central := by
    intro hh
    have hb := (hsite i hi).1
    change r < ‖z i-c‖ at hb
    have ho := hcov i
    rw [hh,dist_eq_norm] at ho
    exact (not_le_of_gt hb) ho
  let owner := fun i : ℕ => ((d i).position-c,(d i).size)
  let height := fun i : ℕ => ‖site i‖-r
  have height_le (i : ℕ) (hi : i ≤ n) : height i ≤ H := by
    have h := (hsite i hi).2
    change height i ≤ gap+((n:ℝ)+1)^2/(8*r) at h
    have hf := div_le_div_of_nonneg_left (sq_nonneg ((n:ℝ)+1)) (by positivity : 0 < 8*r₀)
      (show 8*r₀ ≤ 8*r by linarith)
    linarith
  apply row_run_impossible n site owner height hr₀ hr hm
  · intro i _
    change ‖site i‖ = r+(‖site i‖-r)
    ring
  · intro i hi
    have h := (hsite i hi).1
    change r < ‖site i‖ at h
    exact ⟨sub_nonneg.mpr h.le,(height_le i hi).trans hHb⟩
  · intro i hi
    exact ⟨hsmall _, howner (z i) (d i) (hnot i hi) (hsite i hi).1 (height_le i hi) (hcov i)⟩
  · intro i _
    change dist (z i-c) ((d i).position-c) ≤ (d i).size
    simpa only [dist_sub_right] using hcov i
  · intro i hi
    change r+(d i).size ≤ ‖(d i).position-c‖
    rw [← dist_eq_norm, add_comm]
    exact DiscAddress.separation (hnot i hi)
  · intro i _ hne
    change (d i).size+(d (i+1)).size ≤ dist ((d i).position-c) ((d (i+1)).position-c)
    rw [dist_sub_right]
    exact DiscAddress.separation (fun he => hne (by simp [owner,he]))
  · intro i _
    exact le_of_eq (hadj i)
  · intro i hi
    have hi' : i+1 ≤ n := hi
    have he₁ : 0 ≤ height i := sub_nonneg.mpr (hsite i hi.le).1.le
    have he₂ : 0 ≤ height (i+1) := sub_nonneg.mpr (hsite (i+1) hi').1.le
    have h₁ := row_error_le_of_height_bound hr₀ he₁ (height_le i hi.le) hHb hE hEsq
    have h₂ := row_error_le_of_height_bound hr₀ he₂ (height_le (i+1) hi') hHb hE hEsq
    linarith
  · change dist (point (((site 0).re+(site n).re)/2) (((site 0).im+(site n).im)/2)) 0 ≤ r+m
    change dist (point (((site 0).re+(site n).re)/2) (((site 0).im+(site n).im)/2)) 0-r ≤ gap+1/(8*r) at hmid
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : 0 < 8*r₀) (show 8*r₀ ≤ 8*r by linarith)
    linarith
  · change dist (site 0) (site n) = n at hdist
    rw [hdist]
    exact hend

end GlobalOptimality

end
