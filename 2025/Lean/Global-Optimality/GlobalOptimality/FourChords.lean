import GlobalOptimality.StraightRows

/-! # Short rows and the four chords at radius 345

The first two diagonal obstructions use the same projected-gap bound as
the singleton rows at 460. No assumptions on the position of the centre
in a period cell are needed.
-/

namespace GlobalOptimality
namespace FourChords
open StraightRows

variable {A : Arrangement}

set_option maxHeartbeats 1000000 in
private theorem singleton_910 (C : Candidate A) (hr : 345 ≤ A.radius C.largest)
    (hc : A.radius C.middle ≤ 14) (ha : 3.535 ≤ A.radius C.middle)
    (hb : 0.91 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 0.92) : False := by
  let w : ℝ := Real.sqrt 2
  have hw₀ : w^2 = 2 := by exact Real.sq_sqrt (by norm_num)
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : 1 ≤ w := by nlinarith
  have hw₂ : w ≤ 1.414214 := by nlinarith
  refine line_excludes C (w := w) (t := 0.45) (P := 0.072232) (g := 0.257107) 1
    (by norm_num) hr hc ha hb hs (by norm_num) hw (by rw [hw₀]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hw₀]; norm_num) (by nlinarith) ?_ ?_
  · intro d r hR hy hout hmin hcap hclass hsite hmid
    have hsite' (i : ℕ) {x : ℝ} (h : ((i:ℝ)+1)*0.072232 + ((i:ℝ)+1)^2*2/690 ≤ x) :
        ‖r.site i‖ ≤ d.size + x := by
      have h' := hsite i
      rw [hw₀] at h'
      linarith
    have hfirst : (r.owner 0).size < 3.535 := by
      by_contra! he
      have h0 : r.owner 0 = r.owner 0 ∧ 3.535 ≤ (r.owner 0).size := ⟨rfl,he⟩
      have h1 := r.forward 0 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 0 (by norm_num)) (hsite' 1 (by norm_num))
        ((show Test 345 3.535 0.91 0.075131 0.156059 1.414214 0.724936 0.509582 1.005111 1.001318 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.558676) (next := 2.204177) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(0:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h0
      have h1 : r.owner 0 = r.owner 1 ∧ 3.535 ≤ (r.owner 1).size := ⟨h1.1, h1.1 ▸ he⟩
      have h2 := r.forward 1 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 1 (by norm_num)) (hsite' 2 (by norm_num))
        ((show Test 345 3.535 0.91 0.156059 0.242783 1.414214 1.038741 0.618807 1.005111 1.001318 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.696826) (next := 6.742761) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(1:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h1
      have h3 := r.forward 2 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 2 (by norm_num)) (hsite' 3 (by norm_num))
        ((show Test 345 6.742761 0.91 0.242783 0.335305 1.414214 1.793074 0.705568 1.009725 1.001318 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.818908) (next := 12.263672) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(2:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h2
      have h4 := r.forward 3 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 3 (by norm_num)) (hsite' 4 (by norm_num))
        ((show Test 345 12.263672 0.91 0.335305 0.433624 1.414214 2.848107 0.775349 1.017619 1.001318 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.931262) (next := 18.242168) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(3:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h3
      have h := hcap 4 (by linarith [hsite' 4 (x := 0.433624) (by norm_num)])
      linarith [h4.2]
    have hsmall0 := hfirst
    have hsmall1 := r.middle_step 0 hR hw hout hmin
      (hsite' 1 (by norm_num)) (hsite' 0 (by norm_num))
      ((show Test 345 3.535 0.91 0.156059 0.075131 1.414214 1.038741 0.362069 1.005111 1.001318 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall0
    have hsmall2 := r.middle_step 1 hR hw hout hmin
      (hsite' 2 (by norm_num)) (hsite' 1 (by norm_num))
      ((show Test 345 3.535 0.91 0.242783 0.156059 1.414214 1.287452 0.509582 1.005111 1.001318 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall1
    have hmid' : ∀ (i : ℕ), i < 3 → (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤ (d.size+0.28832)^2 := by
      intro i hi
      apply (hmid i).trans
      rw [hw₀]
      apply pow_le_pow_left₀ (by positivity) _ 2
      interval_cases i <;> norm_num
    have hne (i : ℕ) (hi : i < 3) (h : (r.owner i).size < 3.535) :
        r.owner i ≠ r.owner (i+1) :=
      r.distinct_owners hout hmin hmid' (by norm_num) (by norm_num)
        (by rw [hw₀]; norm_num) i hi (hclass i h)
    have hsmall3 : (r.owner 3).size < 3.535 := by
      by_contra! h
      refine r.spacing ((show GapTest 345 1.414214 3.535 0.91 0.075131 0.242783 0.335305 0.362069 0.618807 1.502724 1.797727 3.291874 3 from by constructor <;> norm_num).shrink_pitch hw hw₂)
        (by norm_num) hR hy hout hmin h (hsite' 0 (by norm_num)) ?_ (hsite' 3 (by norm_num)) ?_
      · intro k hk
        apply hsite'
        interval_cases k <;> norm_num
      · intro k hk
        apply hne k (by omega)
        interval_cases k
        · exact hsmall0
        · exact hsmall1
        · exact hsmall2
    refine r.spacing ((show GapTest 345 1.414214 0.91 0.91 0.075131 0.335305 0.335305 0.362069 0.705568 0.705568 1.782412 1.782412 3 from by constructor <;> norm_num).shrink_pitch hw hw₂)
      (by norm_num) hR hy hout hmin (hmin _) (hsite' 0 (by norm_num)) ?_ (hsite' 3 (by norm_num)) ?_
    · intro k hk
      apply hsite'
      interval_cases k <;> norm_num
    · intro k hk
      apply hne k hk
      interval_cases k
      · exact hsmall0
      · exact hsmall1
      · exact hsmall2
  · intro d r hR hy hy' hx hx' hmin hcap hclass
    apply r.upper (by norm_num) hR hw hy hy' hx hx' hmin hcap hclass
      ((show Test 345 3.535 0.91 0.303484 0.303484 1.414214 1.433015 0.678409 1.005111 1.001318 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) (z := 0.257832) (z₁ := 0.275223)
      (by rw [hw₀]; norm_num) (by norm_num) (by rw [hw₀]; norm_num) (by norm_num)
      (by norm_num) (by rw [hw₀]; norm_num) (k := 1) (by decide)
      ((show GapTest 345 1.414214 0.91 0.91 0.283194 0.283194 0.283194 0.659708 0.659708 0.659708 1.791635 1.791635 5 from by constructor <;> norm_num).shrink_pitch hw hw₂) (by rw [hw₀]; norm_num)
      (by rw [hw₀]; norm_num) (by norm_num) (by norm_num) (by rw [hw₀]; norm_num)

set_option maxHeartbeats 1000000 in
private theorem singleton_920 (C : Candidate A) (hr : 345 ≤ A.radius C.largest)
    (hc : A.radius C.middle ≤ 14) (ha : 3.535 ≤ A.radius C.middle)
    (hb : 0.92 ≤ A.radius C.smallest) (hs : A.radius C.smallest ≤ 1) : False := by
  let w : ℝ := Real.sqrt 2
  have hw₀ : w^2 = 2 := by exact Real.sq_sqrt (by norm_num)
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : 1 ≤ w := by nlinarith
  have hw₂ : w ≤ 1.414214 := by nlinarith
  refine line_excludes C (w := w) (t := 0.45) (P := 0.072232) (g := 0.257107) 1
    (by norm_num) hr hc ha hb hs (by norm_num) hw (by rw [hw₀]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hw₀]; norm_num) (by nlinarith) ?_ ?_
  · intro d r hR hy hout hmin hcap hclass hsite hmid
    have hsite' (i : ℕ) {x : ℝ} (h : ((i:ℝ)+1)*0.072232 + ((i:ℝ)+1)^2*2/690 ≤ x) :
        ‖r.site i‖ ≤ d.size + x := by
      have h' := hsite i
      rw [hw₀] at h'
      linarith
    have hfirst : (r.owner 0).size < 3.535 := by
      by_contra! he
      have h0 : r.owner 0 = r.owner 0 ∧ 3.535 ≤ (r.owner 0).size := ⟨rfl,he⟩
      have h1 := r.forward 0 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 0 (by norm_num)) (hsite' 1 (by norm_num))
        ((show Test 345 3.535 0.92 0.075131 0.156059 1.414214 0.724936 0.512635 1.005111 1.001333 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.558676) (next := 2.204177) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(0:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h0
      have h1 : r.owner 0 = r.owner 1 ∧ 3.535 ≤ (r.owner 1).size := ⟨h1.1, h1.1 ▸ he⟩
      have h2 := r.forward 1 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 1 (by norm_num)) (hsite' 2 (by norm_num))
        ((show Test 345 3.535 0.92 0.156059 0.242783 1.414214 1.038741 0.622718 1.005111 1.001333 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.696826) (next := 6.742761) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(1:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h1
      have h3 := r.forward 2 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 2 (by norm_num)) (hsite' 3 (by norm_num))
        ((show Test 345 6.742761 0.92 0.242783 0.335305 1.414214 1.793074 0.710304 1.009725 1.001333 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.818908) (next := 12.263672) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(2:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h2
      have h4 := r.forward 3 hR hw hout hmin (hsite' 0 (x := 0.075131) (by norm_num))
        (hsite' 3 (by norm_num)) (hsite' 4 (by norm_num))
        ((show Test 345 12.263672 0.92 0.335305 0.433624 1.414214 2.848107 0.780922 1.017619 1.001333 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂)
        (X := 0.387637) (Y := 0.931262) (next := 18.242168) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by rw [mul_pow ((↑(3:ℕ):ℝ)+1) w 2, hw₀]; norm_num) (by norm_num) h3
      have h := hcap 4 (by linarith [hsite' 4 (x := 0.433624) (by norm_num)])
      linarith [h4.2]
    have hsmall0 := hfirst
    have hsmall1 := r.middle_step 0 hR hw hout hmin
      (hsite' 1 (by norm_num)) (hsite' 0 (by norm_num))
      ((show Test 345 3.535 0.92 0.156059 0.075131 1.414214 1.038741 0.364138 1.005111 1.001333 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall0
    have hsmall2 := r.middle_step 1 hR hw hout hmin
      (hsite' 2 (by norm_num)) (hsite' 1 (by norm_num))
      ((show Test 345 3.535 0.92 0.242783 0.156059 1.414214 1.287452 0.512635 1.005111 1.001333 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) hsmall1
    have hmid' : ∀ (i : ℕ), i < 3 → (r.x + ((i:ℝ)+↑(i+1))*w/2)^2 + r.y^2 ≤ (d.size+0.28832)^2 := by
      intro i hi
      apply (hmid i).trans
      rw [hw₀]
      apply pow_le_pow_left₀ (by positivity) _ 2
      interval_cases i <;> norm_num
    have hne (i : ℕ) (hi : i < 3) (h : (r.owner i).size < 3.535) :
        r.owner i ≠ r.owner (i+1) :=
      r.distinct_owners hout hmin hmid' (by norm_num) (by norm_num)
        (by rw [hw₀]; norm_num) i hi (hclass i h)
    have hsmall3 : (r.owner 3).size < 3.535 := by
      by_contra! h
      refine r.spacing ((show GapTest 345 1.414214 3.535 0.92 0.075131 0.242783 0.335305 0.364138 0.622718 1.502724 1.817785 3.313924 3 from by constructor <;> norm_num).shrink_pitch hw hw₂)
        (by norm_num) hR hy hout hmin h (hsite' 0 (by norm_num)) ?_ (hsite' 3 (by norm_num)) ?_
      · intro k hk
        apply hsite'
        interval_cases k <;> norm_num
      · intro k hk
        apply hne k (by omega)
        interval_cases k
        · exact hsmall0
        · exact hsmall1
        · exact hsmall2
    refine r.spacing ((show GapTest 345 1.414214 0.92 0.92 0.075131 0.335305 0.335305 0.364138 0.710304 0.710304 1.802631 1.802631 3 from by constructor <;> norm_num).shrink_pitch hw hw₂)
      (by norm_num) hR hy hout hmin (hmin _) (hsite' 0 (by norm_num)) ?_ (hsite' 3 (by norm_num)) ?_
    · intro k hk
      apply hsite'
      interval_cases k <;> norm_num
    · intro k hk
      apply hne k hk
      interval_cases k
      · exact hsmall0
      · exact hsmall1
      · exact hsmall2
  · intro d r hR hy hy' hx hx' hmin hcap hclass
    apply r.upper (by norm_num) hR hw hy hy' hx hx' hmin hcap hclass
      ((show Test 345 3.535 0.92 0.303484 0.303484 1.414214 1.433015 0.682868 1.005111 1.001333 from by constructor <;> norm_num).shrink_pitch hw₁ hw₂) (z := 0.257832) (z₁ := 0.275223)
      (by rw [hw₀]; norm_num) (by norm_num) (by rw [hw₀]; norm_num) (by norm_num)
      (by norm_num) (by rw [hw₀]; norm_num) (k := 1) (by decide)
      ((show GapTest 345 1.414214 0.92 0.92 0.283194 0.283194 0.283194 0.663987 0.663987 0.663987 1.811757 1.811757 5 from by constructor <;> norm_num).shrink_pitch hw hw₂) (by rw [hw₀]; norm_num)
      (by rw [hw₀]; norm_num) (by norm_num) (by norm_num) (by rw [hw₀]; norm_num)


end FourChords


/-- The two diagonal rows at radius at least 345 force the smallest
radius below .91. -/
theorem Candidate.small_lt_091 {A : Arrangement} (C : Candidate A)
    (hr : 345 ≤ A.radius C.largest) (hc : A.radius C.middle ≤ 14)
    (ha : 3.535 ≤ A.radius C.middle) (hs : A.radius C.smallest ≤ 1) :
    A.radius C.smallest < 0.91 := by
  by_contra! hb
  rcases le_total (A.radius C.smallest) 0.92 with h | hb
  · exact FourChords.singleton_910 C hr hc ha hb h
  exact FourChords.singleton_920 C hr hc ha hb hs

namespace FourChords
open StraightRows
variable {A : Arrangement}



variable {d : DiscAddress A}

structure ChordData (d : DiscAddress A) where
  row : Line d 1
  depth : ℝ
  half : ℝ
  nonnegative : 0 ≤ depth
  shallow : depth ≤ 0.854
  sharper : (∀ i, 0.707 ≤ A.radius i → A.radius i < 3.535 → A.radius i ≤ 0.78) → depth ≤ 0.822
  upper_check : ∀ g : ℝ, (∀ q : Line d 1, d.size < q.y → q.y ≤ d.size+g →
    -4 < q.x → q.x ≤ -3 → (∀ i, 0.707 ≤ (q.owner i).size) →
    (∀ i, ‖q.site i‖ - d.size ≤ 1.38 → (q.owner i).size ≤ 14) → False) → depth ≤ 1-g
  half_nonnegative : 0 ≤ half
  half_sq : half^2 = 2*d.size*depth-depth^2
  height : row.y = d.size-depth
  start : half < row.x
  stop : row.x ≤ half+1
  lattice : ∃ X Y : ℤ, row.x+d.position.re = X ∧ row.y+d.position.im = Y
  exterior : ∀ i, d.size < ‖row.site i‖
  lower : ∀ i, 0.707 ≤ (row.owner i).size
  cap : ∀ i, ‖row.site i‖-d.size ≤ 1.38 → (row.owner i).size ≤ 14
  small : ∀ i, (row.owner i).size < 3.535 → (row.owner i).size ≤ 0.91

private theorem upper_impossible (r : Line d 1)
    (hr : 345 ≤ d.size) (hy : d.size < r.y) (hy' : r.y ≤ d.size+0.146001)
    (hx : -4 < r.x) (hx' : r.x ≤ -3)
    (hmin : ∀ i, 0.707 ≤ (r.owner i).size)
    (hcap : ∀ i, ‖r.site i‖ - d.size ≤ 1.38 → (r.owner i).size ≤ 14)
    (hclass : ∀ i, (r.owner i).size < 3.535 → (r.owner i).size ≤ 0.91) :
    False := by
  apply r.upper (by norm_num) hr (by norm_num) hy hy' (by linarith) (by linarith) hmin hcap hclass
    (show Test 345 3.535 0.707 0.16919 0.16919 1 1.080532 0.458923 1.005111 1.001025 from
      by constructor <;> norm_num) (z := 0.146364) (z₁ := 0.149262)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (k := 2) (by decide)
    (show GapTest 345 1 0.707 0.707 0.151799 0.151799 0.151799
      0.437723 0.437723 0.437723 1.402337 1.402337 3 from by constructor <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem upper_impossible_small (r : Line d 1)
    (hr : 345 ≤ d.size) (hy : d.size < r.y) (hy' : r.y ≤ d.size+0.178001)
    (hx : -4 < r.x) (hx' : r.x ≤ -3)
    (hmin : ∀ i, 0.707 ≤ (r.owner i).size)
    (hcap : ∀ i, ‖r.site i‖ - d.size ≤ 1.38 → (r.owner i).size ≤ 14)
    (hclass : ∀ i, (r.owner i).size < 3.535 → (r.owner i).size ≤ 0.78) :
    False := by
  apply r.upper (by norm_num) hr (by norm_num) hy hy' (by linarith) (by linarith) hmin hcap hclass
    (show Test 345 3.535 0.707 0.20119 0.20119 1 1.175558 0.493969 1.005111 1.001025 from
      by constructor <;> norm_num) (z := 0.178364) (z₁ := 0.181262)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (k := 2) (by decide)
    (show GapTest 345 1 0.707 0.707 0.183799 0.183799 0.183799
      0.47551 0.47551 0.47551 1.398392 1.398392 3 from by constructor <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem horizontal_line (d : DiscAddress A) (Y : ℤ) (a : ℝ) :
    ∃ r : Line d 1, a < r.x ∧ r.x ≤ a+1 ∧ r.y = Y-d.position.im ∧
      (∃ X : ℤ, r.x+d.position.re = X) := by
  let X := ⌊a+d.position.re⌋+1
  let s (i : ℕ) := grid (X+i) Y - d.position
  choose own hcov using fun i : ℕ => A.covered_by_address (X+i) Y
  have hnorm (i : ℕ) : ‖s i‖^2 = ((X:ℝ)-d.position.re + i*1)^2 + ((Y:ℝ)-d.position.im)^2 := by
    rw [← dist_zero_right, dist_sq_coordinates]
    simp [s, grid, point]
    ring
  have hspan (i j : ℕ) : dist (s i) (s j)^2 = (((i:ℝ)-j)*1)^2 := by
    rw [dist_sq_coordinates]
    simp [s, grid, point]
  have hdir (j i : ℕ) : wedge (s j) (s i) = ((i:ℝ)-j)*1*((Y:ℝ)-d.position.im) := by
    simp [s,grid,point,wedge]
    ring
  have hcover (i : ℕ) : dist (s i) ((own i).position - d.position) ≤ (own i).size := by
    dsimp [s]
    rw [dist_sub_right]
    exact hcov i
  refine ⟨⟨s,own,(X:ℝ)-d.position.re,(Y:ℝ)-d.position.im,hnorm,hspan,hdir,hcover⟩,?_,?_,rfl,X,?_⟩
  · dsimp [X]; push_cast; linarith [Int.lt_floor_add_one (a+d.position.re)]
  · dsimp [X]; push_cast; linarith [Int.floor_le (a+d.position.re)]
  · simp

private theorem chord_data (C : Candidate A)
    (hr : 345 ≤ A.radius C.largest) (hc : A.radius C.middle ≤ 14)
    (ha : 3.535 ≤ A.radius C.middle) (hb : 0.707 ≤ A.radius C.smallest)
    (hs : A.radius C.smallest ≤ 0.91) (d : DiscAddress A) (hd : d.size = A.radius C.largest) :
    Nonempty (ChordData d) := by
  have hR := hr.trans_eq hd.symm
  have hsize (i : Fin A.orbitCount) : 0.707 ≤ A.radius i := by
    rcases C.sizes i with he | he | he
    · exact hb.trans_eq he.symm
    · exact hb.trans (C.first.le.trans_eq he.symm)
    · exact hb.trans ((C.first.trans C.second).le.trans_eq he.symm)
  have hclass (r : Line d 1) (i : ℕ) (hi : (r.owner i).size < 3.535) :
      (r.owner i).size ≤ 0.91 := by
    rcases C.sizes (r.owner i).index with he | he | he
    · exact (le_of_eq he).trans hs
    · exact (hi.not_ge (ha.trans_eq he.symm)).elim
    · exact (hi.not_ge (ha.trans (C.second.le.trans_eq he.symm))).elim
  have hcap (r : Line d 1) (hout : ∀ i, d.size < ‖r.site i‖)
      (i : ℕ) (hi : ‖r.site i‖ - d.size ≤ 1.38) : (r.owner i).size ≤ 14 := by
    rcases C.sizes (r.owner i).index with he | he | he
    · exact (le_of_eq he).trans (C.first.le.trans hc)
    · exact (le_of_eq he).trans hc
    · have hrad : (r.owner i).size = A.radius C.largest := he
      have hgap := A.large_gap (by linarith : 200 ≤ A.radius C.largest)
        hsize hd hrad (r.ne i (hout i)).symm
      have hnorm := norm_le_insert' ((r.owner i).position - d.position) (r.site i)
      rw [← dist_eq_norm ((r.owner i).position - d.position) (r.site i), dist_comm _ (r.site i)] at hnorm
      have hdist : dist d.position (r.owner i).position ≤ 2 * A.radius C.largest + 1.38 := by
        rw [dist_comm, dist_eq_norm]
        linarith [r.covers i]
      nlinarith [pow_le_pow_left₀ dist_nonneg hdist 2]
  let z := d.size + d.position.im
  let Y := ⌊z⌋
  let t := z-(Y:ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht' : t < 1 := by unfold t Y; linarith [Int.lt_floor_add_one z]
  have ht'' : t ≤ 0.854 := by
    by_contra! h
    obtain ⟨r, hx, hx', hy⟩ := line_exists d 0 (w := 1) (by norm_num) (by norm_num) (Y+1) (-4)
    norm_num at hy
    have hY : d.size < r.y := by dsimp [t,z] at ht'; linarith
    have hY' : r.y ≤ d.size+0.146001 := by dsimp [t,z] at h; linarith
    have hout (i : ℕ) : d.size < ‖r.site i‖ := by
      by_contra! h'
      nlinarith [r.norm_sq i, sq_nonneg (r.x+(i:ℝ)*1), pow_le_pow_left₀ (norm_nonneg _) h' 2]
    exact upper_impossible r hR hY hY' hx (by linarith) (fun i => hsize _) (hcap r hout) (hclass r)
  let p := Real.sqrt (2*d.size*t-t^2)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hp₂ : p^2 = 2*d.size*t-t^2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg ht (show 0 ≤ 2*d.size-t by linarith)])
  obtain ⟨r,hx,hx',hy,X,hX⟩ := horizontal_line d Y p
  have hy' : r.y = d.size - t := by dsimp [t,z]; linarith
  have hout (i : ℕ) : d.size < ‖r.site i‖ := by
    have h₁ : p < r.x+(i:ℝ)*1 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    by_contra! h₂
    have h₃ := pow_lt_pow_left₀ h₁ hp (by decide : 2 ≠ 0)
    have h₄ := r.norm_sq i
    rw [hy'] at h₄
    linarith [ pow_le_pow_left₀ (norm_nonneg _) h₂ 2]
  have hu (g : ℝ) (hfun : ∀ q : Line d 1, d.size < q.y → q.y ≤ d.size+g →
      -4 < q.x → q.x ≤ -3 → (∀ i, 0.707 ≤ (q.owner i).size) →
      (∀ i, ‖q.site i‖ - d.size ≤ 1.38 → (q.owner i).size ≤ 14) → False) : t ≤ 1-g := by
    by_contra! h
    obtain ⟨q, hx₁, hx₂, hy₁⟩ := line_exists d 0 (w := 1) (by norm_num) (by norm_num) (Y+1) (-4)
    norm_num at hy₁
    have hY : d.size < q.y := by dsimp [t,z] at ht'; linarith
    have hY' : q.y ≤ d.size+g := by dsimp [t,z] at h; linarith
    have hout' (i : ℕ) : d.size < ‖q.site i‖ := by
      by_contra! h'
      nlinarith [q.norm_sq i, sq_nonneg (q.x+(i:ℝ)*1), pow_le_pow_left₀ (norm_nonneg _) h' 2]
    exact hfun q hY hY' hx₁ (by linarith) (fun i => hsize _) (hcap q hout')
  refine ⟨⟨r, t, p, ht, ht'', ?_, hu, hp, hp₂, hy', hx, hx', ⟨X,Y,hX,by linarith⟩, hout,
    fun i => hsize _, hcap r hout, hclass r⟩⟩
  intro hclass'
  have hbound := hu 0.178 (fun q hy hy' hx hx' hmin hcap' =>
     upper_impossible_small q hR hy (by linarith) hx hx' hmin hcap' (fun i hi => hclass' _ (hmin i) hi))
  linarith


private theorem ChordData.site (c : ChordData d) (hR : 345 ≤ d.size)
    (i : ℕ) {x : ℝ} (h : ((i:ℝ)+1)*0.070362 + ((i:ℝ)+1)^2/690 ≤ x) :
    ‖c.row.site i‖ ≤ d.size+x := by
  have hsq : c.half^2+c.row.y^2 = d.size^2 := by rw [c.height,c.half_sq]; ring
  have hp : c.half^2 ≤ 2*d.size*0.854 := by
    rw [c.half_sq]
    nlinarith [mul_le_mul_of_nonneg_left c.shallow (show 0 ≤ d.size by linarith)]
  have he := c.row.below (by norm_num) hR c.half_nonnegative (by norm_num : (0:ℝ) ≤ 0.854)
    (by norm_num : (0:ℝ) ≤ 0.070362) (q := (i:ℝ)+1) (by positivity) (by norm_num)
    (by norm_num) hsq hp (x := c.row.x+(i:ℝ)*1)
    (by linarith [c.start, Nat.cast_nonneg (α:=ℝ) i]) (by linarith [c.stop]) (e := x)
    (by norm_num at h ⊢; exact h)
  rw [← c.row.norm_sq] at he
  have hx : 0 ≤ x := (by positivity : 0 ≤ ((i:ℝ)+1)*0.070362+((i:ℝ)+1)^2/690).trans h
  exact le_of_sq_le_sq he (by linarith)

private theorem ChordData.first_three (c : ChordData d) (hR : 345 ≤ d.size) :
    (c.row.owner 0).size ≤ 0.91 ∧ (c.row.owner 1).size ≤ 0.91 ∧
    (c.row.owner 2).size ≤ 0.91 ∧ c.row.owner 0 ≠ c.row.owner 1 := by
  let r := c.row
  have hw : 0 < (1:ℝ) := by norm_num
  have hout := c.exterior
  have hmin := c.lower
  have hcap := c.cap
  have hsite' := c.site hR
  have hfirst : (r.owner 0).size < 3.535 := by
    by_contra! he
    have h0 : r.owner 0 = r.owner 0 ∧ 3.535 ≤ (r.owner 0).size := ⟨rfl,he⟩
    have h1 := r.forward 0 hR hw hout hmin (hsite' 0 (x := 0.071812) (by norm_num))
      (hsite' 0 (by norm_num)) (hsite' 1 (by norm_num))
      ((show Test 345 3.535 0.707 0.071812 0.146522 1 0.708911 0.430945 1.005111 1.001025 from by constructor <;> norm_num))
      (X := 0.378978) (Y := 0.541336) (next := 1.15434) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0
    have h1 : r.owner 0 = r.owner 1 ∧ 3.535 ≤ (r.owner 1).size := ⟨h1.1, h1.1 ▸ he⟩
    have h2 := r.forward 1 hR hw hout hmin (hsite' 0 (x := 0.071812) (by norm_num))
      (hsite' 1 (by norm_num)) (hsite' 2 (by norm_num))
      ((show Test 345 3.535 0.707 0.146522 0.22413 1 1.007196 0.516417 1.005111 1.001025 from by constructor <;> norm_num))
      (X := 0.378978) (Y := 0.669523) (next := 3.588141) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
    have h3 := r.forward 2 hR hw hout hmin (hsite' 0 (x := 0.071812) (by norm_num))
      (hsite' 2 (by norm_num)) (hsite' 3 (by norm_num))
      ((show Test 345 3.588141 0.707 0.22413 0.304637 1 1.248274 0.581338 1.005187 1.001025 from by constructor <;> norm_num))
      (X := 0.378978) (Y := 0.780561) (next := 6.613078) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
    have h4 := r.forward 3 hR hw hout hmin (hsite' 0 (x := 0.071812) (by norm_num))
      (hsite' 3 (by norm_num)) (hsite' 4 (by norm_num))
      ((show Test 345 6.613078 0.707 0.304637 0.388042 1 1.98403 0.630964 1.009539 1.001025 from by constructor <;> norm_num))
      (X := 0.378978) (Y := 0.880957) (next := 9.961867) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
    have h5 := r.forward 4 hR hw hout hmin (hsite' 0 (x := 0.071812) (by norm_num))
      (hsite' 4 (by norm_num)) (hsite' 5 (by norm_num))
      ((show Test 345 9.961867 0.707 0.388042 0.474346 1 2.753302 0.667624 1.014335 1.001025 from by constructor <;> norm_num))
      (X := 0.378978) (Y := 0.974009) (next := 13.496865) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4
    have h6 := r.forward 5 hR hw hout hmin (hsite' 0 (x := 0.071812) (by norm_num))
      (hsite' 5 (by norm_num)) (hsite' 6 (by norm_num))
      ((show Test 345 13.496865 0.707 0.474346 0.563549 1 3.54674 0.692294 1.019374 1.001025 from by constructor <;> norm_num))
      (X := 0.378978) (Y := 1.061649) (next := 17.136946) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5
    have h := hcap 6 (by linarith [hsite' 6 (x := 0.563549) (by norm_num)])
    linarith [h6.2]
  have hsmall0 := hfirst
  have hsmall1 := r.middle_step 0 hR hw hout hmin
    (hsite' 1 (by norm_num)) (hsite' 0 (by norm_num))
    ((show Test 345 3.535 0.707 0.146522 0.071812 1 1.007196 0.31046 1.005111 1.001025 from by constructor <;> norm_num)) hsmall0
  have hsmall2 := r.middle_step 1 hR hw hout hmin
    (hsite' 2 (by norm_num)) (hsite' 1 (by norm_num))
    ((show Test 345 3.535 0.707 0.22413 0.146522 1 1.238695 0.430945 1.005111 1.001025 from by constructor <;> norm_num)) hsmall1

  refine ⟨c.small 0 hsmall0,c.small 1 hsmall1,c.small 2 hsmall2,?_⟩
  intro he
  have hsq : c.half^2+c.row.y^2 = d.size^2 := by rw [c.height,c.half_sq]; ring
  have hp : c.half^2 ≤ 2*d.size*0.854 := by
    rw [c.half_sq]
    nlinarith [mul_le_mul_of_nonneg_left c.shallow (show 0 ≤ d.size by linarith)]
  have hmid := c.row.below (by norm_num) hR c.half_nonnegative (by norm_num : (0:ℝ) ≤ 0.854)
    (by norm_num : (0:ℝ) ≤ 0.070362) (q := 1.5) (by norm_num) (by norm_num)
    (by norm_num) hsq hp (x := c.row.x + ((0:ℝ)+↑(1:ℕ))*1/2)
    (by norm_num; linarith [c.start]) (by norm_num; linarith [c.stop]) (e := 0.11)
    (by norm_num)
  have h := c.row.midpoint 0 1 (hout 0) he hmid (by norm_num) (by linarith [hmin 0])
  norm_num at h
  linarith [c.small 0 hsmall0]


/-- Three distinct owners cannot occupy the first three positions
when the minimum radius is at least .72. -/
theorem ChordData.pair (c : ChordData d) (hR : 345 ≤ d.size)
    (hmin : ∀ i, 0.72 ≤ (c.row.owner i).size) :
    c.row.owner 1 = c.row.owner 2 := by
  by_contra h
  have hfirst := c.first_three hR
  refine c.row.spacing
    (show GapTest 345 1 0.72 0.72 0.071812 0.22413 0.22413
      0.313453 0.522028 0.522028 1.418568 1.418568 2 from by constructor <;> norm_num)
    (by norm_num) hR (by linarith [c.height,c.shallow]) c.exterior hmin (hmin _)
    (c.site hR 0 (by norm_num)) ?_ (c.site hR 2 (by norm_num)) ?_
  · intro i hi
    apply c.site hR
    interval_cases i <;> norm_num
  · intro i hi
    interval_cases i
    · exact hfirst.2.2.2
    · exact h


private theorem lens_bound {x v t y z : ℝ}
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (hs : z^2 + v + v^2 ≤ y^2) (hcut : 2*x*y ≤ t) :
    (x+v)^2 + (t+z)^2 ≤ x^2 + (t+y)^2 := by
  have hzy : z ≤ y := by nlinarith
  have hvy : v ≤ 2*y*(y-z) := by nlinarith [sq_nonneg (y-z), sq_nonneg v]
  have h₁ := mul_le_mul_of_nonneg_left hvy hx
  have h₂ := mul_le_mul_of_nonneg_right hcut (sub_nonneg.mpr hzy)
  linarith only [h₁, h₂, hs, hv]

/-- A common owner at the second and third sites lies in the intersection
of the two radius-s discs. In the frame of the row its distance from the
large centre is bounded by that of the outer tip of the intersection. -/
private theorem lens_apex (r : Line d 1)
    (h1 : d.size < ‖r.site 1‖) (he : r.owner 1 = r.owner 2)
    (hx : 0 ≤ r.x+1.5) (hy : 0 ≤ r.y) {Y : ℝ} (hY : 0 ≤ Y)
    (hY₂ : Y^2 = (r.owner 1).size^2-1/4)
    (hcut : 2*(r.x+1.5)*Y ≤ r.y) :
    (d.size+(r.owner 1).size)^2 ≤ (r.x+1.5)^2 + (r.y+Y)^2 := by
  let a := r.site 1
  let b := r.site 2
  let c := (r.owner 1).position - d.position
  let u := star (b-a)
  let p := u*a
  let q := u*b
  let z := u*c
  have hu : ‖u‖ = 1 := by
    rw [show u = star (b-a) by rfl, norm_star, ← dist_eq_norm, dist_comm]
    apply le_antisymm
    · apply le_of_sq_le_sq _ (by norm_num)
      dsimp [a,b]
      rw [r.span]
      norm_num
    · apply le_of_sq_le_sq _ dist_nonneg
      dsimp [a,b]
      rw [r.span]
      norm_num
  have hqp : q = p+1 := by
    have h : u*(b-a) = 1 := by
      have h₀ := congrArg (fun a : ℝ => a^2) hu
      rw [show u = star (b-a) by rfl, norm_star, ← dist_zero_right, dist_sq_coordinates] at h₀
      simp at h₀
      apply Complex.ext
      · simp [u, Complex.mul_re]; linarith
      · simp [u, Complex.mul_im]; ring
    dsimp [q,p]
    linear_combination h
  have hp : ‖p‖ = ‖a‖ := by rw [show p = u*a by rfl, norm_mul, hu, one_mul]
  have hq : ‖q‖ = ‖b‖ := by rw [show q = u*b by rfl, norm_mul, hu, one_mul]
  have hz : ‖z‖ = ‖c‖ := by rw [show z = u*c by rfl, norm_mul, hu, one_mul]
  have hp₂ := r.norm_sq 1
  have hq₂ := r.norm_sq 2
  change ‖a‖^2 = _ at hp₂
  change ‖b‖^2 = _ at hq₂
  rw [← hp, ← dist_zero_right, dist_sq_coordinates] at hp₂
  rw [← hq, ← dist_zero_right, dist_sq_coordinates, hqp] at hq₂
  norm_num at hp₂ hq₂
  have hpx : p.re = r.x + 1 := by linarith
  have hpy : |p.im| = r.y := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ hy
      rw [sq_abs]
      nlinarith [congrArg (fun a : ℝ => a^2) hpx]
    · apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [sq_abs]
      nlinarith [congrArg (fun a : ℝ => a^2) hpx]
  have hcov₁ : dist p z ≤ (r.owner 1).size := by
    rw [dist_eq_norm, show p-z = u*(a-c) by dsimp [p,z]; ring, norm_mul, hu, one_mul, ← dist_eq_norm]
    exact r.covers 1
  have hcov₂ : dist q z ≤ (r.owner 1).size := by
    rw [dist_eq_norm, show q-z = u*(b-c) by dsimp [q,z]; ring, norm_mul, hu, one_mul, ← dist_eq_norm]
    have h := r.covers 2
    rw [← he] at h
    exact h
  have ht₁ := pow_le_pow_left₀ dist_nonneg hcov₁ 2
  have ht₂ := pow_le_pow_left₀ dist_nonneg hcov₂ 2
  rw [dist_sq_coordinates] at ht₁
  rw [dist_sq_coordinates,hqp] at ht₂
  norm_num at ht₂
  let v := |z.re-(r.x+1.5)|
  let t := |z.im-p.im|
  have hv : 0 ≤ v := abs_nonneg _
  have ht : 0 ≤ t := abs_nonneg _
  have hs : t^2 + v + v^2 ≤ Y^2 := by
    dsimp [t,v]
    rw [sq_abs,sq_abs, abs_eq_max_neg]
    rcases le_total (z.re-(r.x+1.5)) (-(z.re-(r.x+1.5))) with h | h
    · rw [max_eq_right h]
      rw [hpx] at ht₂
      linarith only [ht₂,hY₂]
    · rw [max_eq_left h]
      rw [hpx] at ht₁
      linarith only [ht₁,hY₂]
  have hnorm := lens_bound hx hv hY hs hcut
  have hsep : d.size + (r.owner 1).size ≤ ‖z‖ := hz.symm ▸ r.sep 1 h1
  have h₁ : |z.re| ≤ r.x+1.5+v := by
    dsimp [v]
    linarith [abs_sub_abs_le_abs_sub z.re (r.x+1.5),abs_of_nonneg hx]
  have h₂ : |z.im| ≤ r.y+t := by
    dsimp [t]
    linarith [abs_sub_abs_le_abs_sub z.im p.im]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄
  have hsep₂ := pow_le_pow_left₀ (add_nonneg (A.radius_pos d.index).le
    (A.radius_pos (r.owner 1).index).le) hsep 2
  rw [← dist_zero_right, dist_sq_coordinates] at hsep₂
  norm_num at hsep₂
  change (d.size + (r.owner 1).size)^2 ≤ _ at hsep₂
  linarith only [hsep₂,h₃,h₄,hnorm]


/-- The lens inequality at the end of the horizontal chord. -/
theorem ChordData.lens (c : ChordData d) (hR : 345 ≤ d.size)
    (he : c.row.owner 1 = c.row.owner 2) :
    ∃ s Y : ℝ, s = (c.row.owner 1).size ∧ 0.707 ≤ s ∧ s ≤ 0.91 ∧
      0 ≤ Y ∧ Y^2 = s^2-1/4 ∧
      2*(c.row.x-c.half+1.5)*c.half+(c.row.x-c.half+1.5)^2 ≥
        2*d.size*(s-Y)+1/4+2*c.depth*Y := by
  let s := (c.row.owner 1).size
  let y := Real.sqrt (s^2-1/4)
  have hs : 0.707 ≤ s := c.lower 1
  have hs' : s ≤ 0.91 := (c.first_three hR).2.1
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy₂ : y^2 = s^2-1/4 := Real.sq_sqrt (by nlinarith)
  have hy₁ : y ≤ 0.761 := by nlinarith
  have ht := c.shallow
  have hp : c.half ≤ d.size*0.071 := by
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith [c.half_sq, mul_le_mul_of_nonneg_left ht (show 0 ≤ d.size by linarith),
      mul_nonneg (show 0 ≤ d.size-345 by linarith) (show 0 ≤ d.size by linarith)]
  have hx : 0 ≤ c.row.x+1.5 := by linarith [c.half_nonnegative,c.start]
  have hcut : 2*(c.row.x+1.5)*y ≤ c.row.y := by
    rw [c.height]
    nlinarith [mul_le_mul_of_nonneg_left hy₁ hx,c.stop]
  have h := lens_apex c.row (c.exterior 1) he hx (by linarith [c.height]) hy hy₂ hcut
  rw [c.height] at h
  change (d.size+s)^2 ≤ _ at h
  refine ⟨s,y,rfl,hs,hs',hy,hy₂,?_⟩
  linarith only [h,hy₂,c.half_sq]

private theorem lens_minimum {s Y : ℝ} (hs : 0.707 ≤ s) (hs' : s ≤ 0.91)
    (_hy : 0 ≤ Y) (hy₂ : Y^2 = s^2-1/4) :
    0.1496 ≤ s-Y := by
  have h : Y^2 ≤ (s-0.1496)^2 := by linarith
  linarith [le_of_sq_le_sq h (by linarith : 0 ≤ s-0.1496)]

/-- The paired sites give lower bounds on the chord depth and the
offset of its first exterior lattice point. -/
theorem ChordData.endpoint_bounds (c : ChordData d) (hR : 345 ≤ d.size)
    (he : c.row.owner 1 = c.row.owner 2) :
    0.5 < c.depth ∧ 0.5 < c.row.x-c.half := by
  obtain ⟨s,y,heq,hs,hs',hy,hy₂,h⟩ := c.lens hR he
  have hp := c.half_nonnegative
  have ht := c.nonnegative
  have hp' := c.half_sq
  let E := c.row.x-c.half+1.5
  have hE : 0 ≤ E := by dsimp [E]; linarith [c.start]
  have hE' : E ≤ 2.5 := by dsimp [E]; linarith [c.stop]
  have hR' : 0 ≤ d.size := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (lens_minimum hs hs' hy hy₂) hR'
  change 2*E*c.half + E^2 ≥ _ at h
  have h₂ : 0.2992*d.size ≤ 2*E*c.half + 6 := by
    nlinarith [mul_nonneg ht hy, pow_le_pow_left₀ hE hE' 2]
  constructor
  · by_contra! h₃
    have h₄ : c.half^2 ≤ d.size := by
      nlinarith [mul_le_mul_of_nonneg_left h₃ hR']
    have h₅ : 0.28*d.size ≤ 5*c.half := by
      linarith [mul_le_mul_of_nonneg_right hE' hp]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 0.28*d.size) h₅ 2,
      mul_nonneg hR' (show 0 ≤ d.size-345 by linarith)]
  · by_contra! h₃
    have h₄ : c.half ≤ 0.070362*d.size := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left c.shallow hR',
        mul_nonneg hR' (show 0 ≤ d.size-345 by linarith)]
    have h₅ : E ≤ 2 := by dsimp [E]; linarith
    linarith [mul_le_mul_of_nonneg_right h₅ hp]

/-- A paired chord requires a small radius strictly above .78. -/
theorem ChordData.pair_radius (c : ChordData d) (hR : 345 ≤ d.size)
    (he : c.row.owner 1 = c.row.owner 2) (ht : c.depth ≤ 0.822) : 0.78 < (c.row.owner 1).size := by
  obtain ⟨s,y,heq,hs,hs',hy,hy₂,h⟩ := c.lens hR he
  by_contra! hsmall
  have hs₀ : s ≤ 0.78 := heq.trans_le hsmall
  have h₁ : 0.18132 ≤ s-y := by
    have h₂ : y^2 ≤ (s-0.18132)^2 := by linarith
    linarith [le_of_sq_le_sq h₂ (by linarith : 0 ≤ s-0.18132)]
  have hR' : 0 ≤ d.size := by linarith
  have hp := c.half_nonnegative
  have h₂ : c.half ≤ 0.069031*d.size := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [c.half_sq, mul_le_mul_of_nonneg_left ht hR',
      mul_nonneg hR' (show 0 ≤ d.size-345 by linarith)]
  have h₃ : 0 ≤ c.row.x-c.half+1.5 := by linarith [c.start]
  have h₄ : c.row.x-c.half+1.5 ≤ 2.5 := by linarith [c.stop]
  linarith only [h, mul_nonneg c.nonnegative hy, mul_le_mul_of_nonneg_left h₁ hR',
    pow_le_pow_left₀ h₃ h₄ 2, mul_le_mul_of_nonneg_right h₄ hp, hR, h₂]



/-! ## The narrow interval at the two-site threshold

Pay the horizontal error of the outer owner for the loss in its
projected separation. The radial excess of the central disc is then the
only excess that remains in the gap bound.
-/

private theorem tangent_short {R : ℝ} {u x y : ℂ} (hR : 345 ≤ R)
    (hu : ‖u‖ = R) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hux : dist u x ≤ 3) (huy : dist u y ≤ 3) :
    0.99995 * dist x y ≤ |tangent u x - tangent u y| := by
  have hdot : |u.re * (x.re-y.re) + u.im * (x.im-y.im)| ≤ 3 * dist x y := by
    have h₁ : |dist u x^2 - dist u y^2| ≤ 6 * dist x y := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact mul_le_mul (by linarith) (abs_dist_sub_le x y u |> fun h => by
        rw [dist_comm x u, dist_comm y u] at h; exact h) (abs_nonneg _) (by norm_num)
    have h₂ := congrArg (fun t : ℝ => t^2) (hx.trans hy.symm)
    rw [← dist_zero_right x, ← dist_zero_right y, dist_sq_coordinates, dist_sq_coordinates] at h₂
    simp at h₂
    rw [dist_sq_coordinates, dist_sq_coordinates] at h₁
    obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
    exact abs_le.mpr ⟨by linarith only [h₄,h₂], by linarith only [h₃,h₂]⟩
  have hid : (wedge u x - wedge u y)^2 + (u.re * (x.re-y.re) + u.im * (x.im-y.im))^2 =
      R^2 * dist x y ^ 2 := by
    rw [← hu, ← dist_zero_right u, dist_sq_coordinates, dist_sq_coordinates]
    simp [wedge]
    ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdot 2
  rw [sq_abs] at hsq
  have hlim : 9 ≤ (1-0.99995^2)*R^2 := by nlinarith only [hR, sq_nonneg (R-345)]
  unfold tangent
  rw [← sub_div, hu, abs_div, abs_of_nonneg (by linarith : 0 ≤ R), le_div_iff₀ (by linarith)]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith only [hsq,hid,mul_le_mul_of_nonneg_right hlim (sq_nonneg (dist x y))]

private theorem project_error {R U b e F h ξ : ℝ} {x c : ℂ}
    (hr : 345 ≤ R) (hU : R ≤ U) (hb : 0.707 ≤ b) (hb' : b ≤ 0.72)
    (_he : 0 ≤ e) (he' : e ≤ 0.23) (hx : ‖x‖ = R+h) (h₀ : 0 ≤ h) (h₁ : h ≤ e)
    (hc : ‖c‖ = R+b+ξ) (hξ : 0 ≤ ξ) (_hξ' : ξ ≤ h) (hcov : dist x c ≤ b)
    (hF : 0 ≤ F) (hF' : F ≤ 0.55)
    (hcut : e*(2*b-e) ≤ F^2*(1+b/U)*(1+e/U)) :
    dist (radialProjection R x) (radialProjection R c) + 0.19*ξ ≤ F := by
  let D := dist (radialProjection R x) (radialProjection R c)
  have hR : 0 < R := by linarith
  have hU' : 0 < U := by linarith
  have hD : 0 ≤ D := dist_nonneg
  have hid := radial_projection_pair_identity R x c (by linarith) (by linarith)
  rw [hx,hc] at hid
  have hsep := pow_le_pow_left₀ dist_nonneg hcov 2
  have hbound : (1+b/U)*(1+h/U)*D^2 ≤ h*(2*b-h) - 0.95*ξ := by
    have h₃ : R*(1+b/U) ≤ R+b+ξ := by
      rw [mul_add, mul_one, ← mul_div_assoc, add_assoc, add_le_add_iff_left, div_le_iff₀ hU']
      nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ b by linarith)]
    have h₄ : R*(1+h/U) ≤ R+h := by
      rw [mul_add, mul_one, ← mul_div_assoc, add_le_add_iff_left, div_le_iff₀ hU']
      exact mul_le_mul_of_nonneg_right hU h₀ |>.trans_eq (mul_comm _ _)
    have hbn : 0 ≤ b := by linarith
    have h₅ := mul_le_mul h₄ h₃ (by positivity) (by positivity)
    have h₆ : dist x c ^ 2 - (R+h-(R+b+ξ))^2 ≤ h*(2*b-h) - 0.95*ξ := by
      nlinarith [mul_nonneg hξ (show 0 ≤ 2*(b-h)-0.95 by linarith)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    change (R+h)*(R+b+ξ)*D^2 = _ at hid
    linarith only [hid, mul_le_mul_of_nonneg_right h₅ (sq_nonneg D),
      mul_le_mul_of_nonneg_left h₆ (sq_nonneg R)]
  have hbig : F^2*(1+b/U) ≤ 1 := by
    have h₃ : b/U ≤ 1 := (div_le_one hU').mpr (by linarith)
    nlinarith [mul_le_mul (pow_le_pow_left₀ hF hF' 2) (show 1+b/U ≤ 2 by linarith)
      (by positivity) (by norm_num)]
  have hp : (1+b/U)*(1+h/U) ≤ 2 := by
    have h₃ : b/U ≤ 0.01 := (div_le_iff₀ hU').mpr (by linarith)
    have h₄ : h/U ≤ 0.01 := (div_le_iff₀ hU').mpr (by linarith)
    nlinarith [mul_le_mul (show 1+b/U ≤ 1.01 by linarith) (show 1+h/U ≤ 1.01 by linarith)
      (by positivity) (by norm_num)]
  have hq : 0.9*ξ ≤ (1+b/U)*(1+h/U)*(F^2-D^2) := by
    have h₃ := mul_le_mul_of_nonneg_right hbig (div_nonneg (sub_nonneg.mpr h₁) hU'.le)
    have h₅ : (e-h)/U ≤ 0.01*(e-h) := by
      rw [div_le_iff₀ hU']
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 0.01*U-1 by linarith)]
    rw [sub_div] at h₃ h₅
    nlinarith only [hbound,hcut,h₃,h₅,mul_nonneg (sub_nonneg.mpr h₁)
      (show 0 ≤ 2*b-e-h-0.01 by linarith), hξ]
  have hD' : D ≤ F := by
    apply le_of_sq_le_sq _ hF
    have h₃ : 0 < (1+b/U)*(1+h/U) := by positivity
    exact le_of_mul_le_mul_left (by nlinarith [hξ]) h₃
  have h₃ := mul_le_mul_of_nonneg_right hp (show 0 ≤ F^2-D^2 by nlinarith)
  change D + 0.19*ξ ≤ F
  nlinarith [mul_nonneg (sub_nonneg.mpr hD') (show 0 ≤ 1.1-F-D by linarith)]


private theorem project_gap {R L b e z ξ D : ℝ} {x y : ℂ}
    (hL : 345 ≤ L) (hr : L ≤ R) (hb : 0.707 ≤ b) (hb' : b ≤ 0.72)
    (he : 0 ≤ e) (he' : e ≤ 0.23) (hz : 0 ≤ z) (hz' : z ≤ e)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 0.23)
    (hx : ‖x‖ = R+b+ξ) (hy : ‖y‖ = R+b+z) (hsep : 2*b ≤ dist x y)
    (hD : 1.4 ≤ D) (hD' : D ≤ 1.5)
    (hcut : D^2*(1+b/L)*(1+(b+e)/L) ≤ 4*b^2-e^2) :
    D ≤ dist (radialProjection R x) (radialProjection R y) + 0.19*ξ := by
  have hR : 0 < R := by linarith
  have hL' : 0 < L := by linarith
  let K := dist (radialProjection R x) (radialProjection R y)
  have hK : 0 ≤ K := dist_nonneg
  have hid := radial_projection_pair_identity R x y (by linarith) (by linarith)
  rw [hx,hy] at hid
  have hsep₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 2*b) hsep 2
  have hk : 4*b^2-e^2-0.23*ξ ≤ (1+(b+ξ)/L)*(1+(b+e)/L)*K^2 := by
    have h₁ : R+b+ξ ≤ R*(1+(b+ξ)/L) := by
      rw [mul_add, mul_one, add_assoc, add_le_add_iff_left, ← mul_div_assoc, le_div_iff₀ hL']
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ b+ξ by linarith)]
    have h₂ : R+b+z ≤ R*(1+(b+e)/L) := by
      rw [mul_add, mul_one, add_assoc, add_le_add_iff_left, ← mul_div_assoc, le_div_iff₀ hL']
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ b+e by linarith),
        mul_le_mul_of_nonneg_right hz' hL'.le]
    have h₃ := mul_le_mul h₁ h₂ (by linarith) (by linarith)
    have h₄ : 4*b^2-e^2-0.23*ξ ≤ dist x y^2 - (R+b+ξ-(R+b+z))^2 := by
      nlinarith [mul_nonneg hξ hz, pow_le_pow_left₀ hz hz' 2]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    change _ * K^2 = _ at hid
    linarith only [hid, mul_le_mul_of_nonneg_right h₃ (sq_nonneg K),
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg R)]
  have hA : 1 ≤ (1+(b+ξ)/L)*(1+(b+e)/L) := by
    have hbn : 0 ≤ b := by linarith
    exact one_le_mul_of_one_le_of_one_le (by simp [div_nonneg (add_nonneg hbn hξ) hL'.le])
      (by simp [div_nonneg (add_nonneg hbn he) hL'.le])
  have hB : D^2*(1+(b+e)/L) ≤ 3 := by
    have h₁ : 0 ≤ b+e := by linarith
    have h₂ : (b+e)/L ≤ 0.1 := (div_le_iff₀ hL').mpr (by linarith)
    nlinarith [mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ D) hD' 2)
      (show 1+(b+e)/L ≤ 1.1 by linarith) (by positivity) (by norm_num)]
  have hC : (1+(b+ξ)/L)*(1+(b+e)/L)*(D^2-K^2) ≤ 0.24*ξ := by
    have h₁ := mul_le_mul_of_nonneg_right hB (div_nonneg hξ hL'.le)
    have h₂ : ξ/L ≤ 0.003*ξ := by
      rw [div_le_iff₀ hL']
      nlinarith [mul_nonneg hξ (show 0 ≤ 0.003*L-1 by linarith)]
    rw [add_div b ξ] at hk ⊢
    linarith only [h₁,h₂,hk,hcut,hξ]
  change D ≤ K + 0.19*ξ
  by_contra! h
  have h₁ : 0 ≤ D^2-K^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right hA h₁
  nlinarith [mul_lt_mul_of_pos_right h (show 0 < D+K by linarith),
    mul_nonneg hξ (show 0 ≤ D+K-1.4 by linarith)]


private structure ShortTest (L U b a c e F₀ F₁ F₂ D₀ D O Z W : ℝ) : Prop where
  hL : 345 ≤ L
  hb : 0.707 ≤ b
  hb' : b ≤ 0.72
  ha : 0 ≤ a
  hc : a ≤ c
  he : c ≤ e
  he' : e ≤ 0.23
  hF₀ : 0 ≤ F₀
  hF₁ : 0 ≤ F₁
  hF₂ : 0 ≤ F₂
  hF₀' : F₀ ≤ 0.55
  hF₁' : F₁ ≤ 0.55
  hF₂' : F₂ ≤ 0.55
  err₀ : a*(2*b-a) ≤ F₀^2*(1+b/U)*(1+a/U)
  err₁ : c*(2*b-c) ≤ F₁^2*(1+b/U)*(1+c/U)
  err₂ : e*(2*b-e) ≤ F₂^2*(1+b/U)*(1+e/U)
  hD₀ : 1.4 ≤ D₀
  hD₀' : D₀ ≤ 1.5
  gap₀ : D₀^2*(1+b/L)*(1+(b+c)/L) ≤ 4*b^2-c^2
  hO : 0 ≤ O
  offset : O + F₀ + 1 ≤ D₀
  hZ : 0 ≤ Z
  hZ' : Z ≤ 0.23
  excess : 2*b*(c-Z) ≤ O^2
  hD : 1.4 ≤ D
  hD' : D ≤ 1.5
  gap : D^2*(1+b/L)*(1+(b+Z)/L) ≤ 4*b^2-Z^2
  cut : W+F₀+F₂ < 2*0.99995*D

private theorem projected_gap_order {R : ℝ} {u x y s t : ℂ} {D F G ξ : ℝ}
    (hR : 345 ≤ R) (hu : ‖u‖ = R) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hux : dist u x ≤ 3) (huy : dist u y ≤ 3)
    (hs : tangent u s ≤ tangent u t)
    (h₁ : dist s x ≤ F) (h₂ : dist t y ≤ G) (hF : F ≤ 0.55) (hG : G ≤ 0.55)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 0.23) (hD : 1.4 ≤ D)
    (hgap : D ≤ dist x y + 0.19*ξ) :
    0.99995*D - 0.19*ξ ≤ tangent u y - tangent u x := by
  have h := tangent_short hR hu hy hx huy hux
  rw [dist_comm] at h
  have h₃ := abs_le.mp ((tangent_bound (by linarith : 0 < ‖u‖) s x).trans h₁)
  have h₄ := abs_le.mp ((tangent_bound (by linarith : 0 < ‖u‖) t y).trans h₂)
  rcases le_total (tangent u x) (tangent u y) with h₅ | h₅
  · rw [abs_of_nonneg (sub_nonneg.mpr h₅)] at h
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h₅)] at h
    linarith

set_option maxHeartbeats 800000 in
private theorem ChordData.tight (c : ChordData d) {L U b a f e F₀ F₁ F₂ D₀ D O Z W : ℝ}
    (T : ShortTest L U b a f e F₀ F₁ F₂ D₀ D O Z W)
    (hr : L ≤ d.size) (hu : d.size ≤ U) (hmin : ∀ i, b ≤ (c.row.owner i).size)
    (h₀ : ‖c.row.site 0‖ ≤ d.size+a) (h₁ : ‖c.row.site 1‖ ≤ d.size+f)
    (h₂ : ‖c.row.site 2‖ ≤ d.size+e)
    (hW : dist (radialProjection d.size (c.row.site 0)) (radialProjection d.size (c.row.site 2)) ≤ W)
    (hne : c.row.owner 1 ≠ c.row.owner 2) : False := by
  let R := d.size
  let r := c.row
  have hR := T.hL.trans hr
  have hR' : 0 < R := by dsimp [R]; linarith
  have hb : 0 ≤ b := by linarith [T.hb]
  have hne' := (c.first_three hR).2.2.2
  choose p hp hcov hn using fun i => r.shrink i hb (hmin i) (c.exterior i)
  let ξ (i : ℕ) := ‖p i‖-(R+b)
  let h (i : ℕ) := ‖r.site i‖-R
  let x (i : ℕ) := radialProjection R (r.site i)
  let y (i : ℕ) := radialProjection R (p i)
  have hh (i : ℕ) : ‖r.site i‖ = R+h i := by dsimp [h]; ring
  have hh' (i : ℕ) : 0 ≤ h i := sub_nonneg.mpr (c.exterior i).le
  have hξ (i : ℕ) : ‖p i‖ = R+b+ξ i := by dsimp [ξ]; ring
  have hξ₀ (i : ℕ) : 0 ≤ ξ i := sub_nonneg.mpr (hn i)
  have hξ₁ (i : ℕ) : ξ i ≤ h i := by
    have hnorm := norm_le_insert' (p i) (r.site i)
    rw [← dist_eq_norm, dist_comm] at hnorm
    dsimp [ξ, h, R]
    linarith [hcov i]
  have hsep (i j : ℕ) (he : r.owner i ≠ r.owner j) : 2*b ≤ dist (p i) (p j) := by
    have h := DiscAddress.separation he
    have h' := shrink_preserves_separation (by rw [dist_sub_right]; exact h) (hp i) (hp j)
    linarith
  have h₀' : h 0 ≤ a := by dsimp [h,r,R]; linarith
  have h₁' : h 1 ≤ f := by dsimp [h,r,R]; linarith
  have h₂' : h 2 ≤ e := by dsimp [h,r,R]; linarith
  have he₀ := project_error hR hu T.hb T.hb' T.ha (T.hc.trans (T.he.trans T.he'))
    (hh 0) (hh' 0) h₀' (hξ 0) (hξ₀ 0) (hξ₁ 0) (hcov 0) T.hF₀ T.hF₀' T.err₀
  have he₁ := project_error hR hu T.hb T.hb' (T.ha.trans T.hc) (T.he.trans T.he')
    (hh 1) (hh' 1) h₁' (hξ 1) (hξ₀ 1) (hξ₁ 1) (hcov 1) T.hF₁ T.hF₁' T.err₁
  have he₂ := project_error hR hu T.hb T.hb' (T.ha.trans (T.hc.trans T.he)) T.he'
    (hh 2) (hh' 2) h₂' (hξ 2) (hξ₀ 2) (hξ₁ 2) (hcov 2) T.hF₂ T.hF₂' T.err₂
  change dist (x 0) (y 0) + 0.19*ξ 0 ≤ F₀ at he₀
  change dist (x 1) (y 1) + 0.19*ξ 1 ≤ F₁ at he₁
  change dist (x 2) (y 2) + 0.19*ξ 2 ≤ F₂ at he₂
  have hξ₀' := (hξ₁ 0).trans (h₀'.trans (T.hc.trans (T.he.trans T.he')))
  have hξ₁' := (hξ₁ 1).trans h₁'
  have hξ₂' := (hξ₁ 2).trans (h₂'.trans T.he')
  have hg₀ := project_gap T.hL hr T.hb T.hb' (T.ha.trans T.hc) (T.he.trans T.he')
    (hξ₀ 1) hξ₁' (hξ₀ 0) hξ₀' (hξ 0) (hξ 1) (hsep 0 1 hne') T.hD₀ T.hD₀' T.gap₀
  change D₀ ≤ dist (y 0) (y 1) + 0.19*ξ 0 at hg₀
  have hspan (i : ℕ) : dist (x 0) (x i) ≤ (i:ℝ)*1 := r.tangent_span (by norm_num) hR
    (c.exterior 0) i (c.exterior i)
  have ho : O ≤ dist (x 1) (y 1) := by
    have h := hspan 1
    norm_num at h
    linarith [T.offset,dist_triangle (y 0) (x 0) (y 1),dist_triangle (x 0) (x 1) (y 1),
      dist_comm (y 0) (x 0)]
  have hz : ξ 1 ≤ Z := by
    have h := deviation hR' hb (hξ₀ 1) (c.exterior 1).le h₁ (hξ 1) (hcov 1)
    rw [max_eq_right (by linarith [T.hb,T.he,T.he',hξ₀ 1] : 0 ≤ b+ξ 1-f)] at h
    change (1+b/R)*dist (x 1) (y 1)^2 ≤ _ at h
    have h₃ := mul_nonneg (div_nonneg hb hR'.le) (sq_nonneg (dist (x 1) (y 1)))
    have h₄ := pow_le_pow_left₀ T.hO ho 2
    by_contra! h₅
    nlinarith only [h,h₃,h₄,T.excess,sq_nonneg (ξ 1-f),mul_lt_mul_of_pos_left h₅ (show 0 < b by linarith [T.hb])]
  have hg₁ := project_gap T.hL hr T.hb T.hb' T.hZ T.hZ'
    (hξ₀ 1) hz (hξ₀ 0) hξ₀' (hξ 0) (hξ 1) (hsep 0 1 hne') T.hD T.hD' T.gap
  have hg₂ := project_gap T.hL hr T.hb T.hb' T.hZ T.hZ'
    (hξ₀ 1) hz (hξ₀ 2) hξ₂' (hξ 2) (hξ 1) (hsep 2 1 hne.symm) T.hD T.hD' T.gap
  change D ≤ dist (y 0) (y 1) + 0.19*ξ 0 at hg₁
  change D ≤ dist (y 2) (y 1) + 0.19*ξ 2 at hg₂
  rw [dist_comm (y 2)] at hg₂
  have hnorm (i : ℕ) : ‖y i‖ = R := proj_norm hR' (by linarith [hn i])
  have hx : ‖x 0‖ = R := proj_norm hR' (hR'.trans (c.exterior 0))
  have hy₀ : dist (x 0) (y 0) ≤ 3 := by linarith [T.hF₀',hξ₀ 0]
  have hy₁ : dist (x 0) (y 1) ≤ 3 := by
    have h := hspan 1
    norm_num at h
    linarith [T.hF₁',hξ₀ 1,dist_triangle (x 0) (x 1) (y 1)]
  have hy₂ : dist (x 0) (y 2) ≤ 3 := by
    have h := hspan 2
    norm_num at h
    linarith [T.hF₂',hξ₀ 2,dist_triangle (x 0) (x 2) (y 2)]
  have horder (i : ℕ) (hi : i ≤ 1) : tangent (x 0) (x i) ≤ tangent (x 0) (x (i+1)) :=
    r.tangent_stable (by norm_num) hR (by change 0 < c.row.y; linarith [c.height,c.shallow])
      (c.exterior 0) i (c.exterior i) (c.exterior (i+1)) (by
        have h : (i:ℝ) ≤ 1 := by exact_mod_cast hi
        linarith)
  have h₃ := projected_gap_order hR hx (hnorm 0) (hnorm 1) hy₀ hy₁ (horder 0 (by decide))
    (show dist (x 0) (y 0) ≤ F₀ by linarith [hξ₀ 0]) (show dist (x 1) (y 1) ≤ F₁ by linarith [hξ₀ 1])
    T.hF₀' T.hF₁' (hξ₀ 0) hξ₀' T.hD hg₁
  have h₄ := projected_gap_order hR hx (hnorm 1) (hnorm 2) hy₁ hy₂ (horder 1 (by decide))
    (show dist (x 1) (y 1) ≤ F₁ by linarith [hξ₀ 1]) (show dist (x 2) (y 2) ≤ F₂ by linarith [hξ₀ 2])
    T.hF₁' T.hF₂' (hξ₀ 2) hξ₂' T.hD hg₂
  have h₅ := abs_le.mp (tangent_bound (by linarith : 0 < ‖x 0‖) (x 0) (y 0))
  have h₆ := abs_le.mp (tangent_bound (by linarith : 0 < ‖x 0‖) (x 2) (y 2))
  have h₇ := abs_le.mp (tangent_bound (by linarith : 0 < ‖x 0‖) (x 0) (x 2))
  change dist (x 0) (x 2) ≤ W at hW
  linarith only [h₃,h₄,h₅.2,h₆.1,h₇.1,he₀,he₂,hW,T.cut]


private theorem ChordData.tight_site (c : ChordData d) {L t Q P e : ℝ} (i : ℕ)
    (hL : 345 ≤ L) (hr : L ≤ d.size) (ht : c.depth ≤ t) (ht' : t ≤ 1)
    (hq : c.row.x-c.half ≤ Q) (hq' : 0 ≤ Q) (hP : 0 ≤ P)
    (hP₂ : 2*t*L-t^2 ≤ L^2*P^2) (hP₃ : t ≤ L*P^2)
    (he : 0 ≤ e) (he₂ : e ≤ Q+i) (hcut : 2*L*P*(Q+i)+(Q+i)^2 ≤ 2*L*e+e^2) :
    ‖c.row.site i‖ ≤ d.size+e := by
  have hR : 0 < d.size := by linarith
  have hL' : 0 < L := by linarith
  have hp : c.half ≤ d.size*P := by
    apply le_of_sq_le_sq _ (by positivity)
    have h₁ : c.half^2 ≤ 2*d.size*t-t^2 := by
      rw [c.half_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2*d.size-t-c.depth by
        linarith [c.shallow])]
    have h₂ : 2*d.size*t-t^2 ≤ d.size^2*P^2 := by
      nlinarith only [hP₂, mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (d.size+L)*P^2-2*t by
        nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg P)])]
    nlinarith
  have hx : 0 ≤ c.row.x+(i:ℝ)*1 := by
    linarith [Nat.cast_nonneg (α:=ℝ) i,c.start,c.half_nonnegative]
  have hx' : c.row.x+(i:ℝ)*1 ≤ c.half+(Q+i) := by linarith
  have hsq := pow_le_pow_left₀ hx hx' 2
  have h₁ : 2*P*(Q+i) ≤ 2*e := by
    have h₂ := pow_le_pow_left₀ he he₂ 2
    apply le_of_mul_le_mul_left _ hL'
    linarith only [hcut,h₂]
  apply le_of_sq_le_sq _ (by positivity)
  rw [c.row.norm_sq,c.height]
  nlinarith only [hsq,c.half_sq,hcut,mul_le_mul_of_nonneg_right hp (show 0 ≤ Q+i by positivity),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h₁)]


private theorem ChordData.speed (c : ChordData d) {U W B : ℝ}
    (hr : 345 ≤ d.size) (hu : d.size ≤ U) (ht : 0.77 ≤ c.depth)
    (hq : 0.96 ≤ c.row.x-c.half)
    (h₀ : ‖c.row.site 0‖ ≤ d.size+0.23) (h₂ : ‖c.row.site 2‖ ≤ d.size+0.23)
    (_hB : 0 ≤ B) (hB' : B^2*U ≤ 1.537)
    (hW : 0 ≤ W) (hW' : (4-W^2)*1.002*U ≤ 4*(1.537+3.92*B)) :
    dist (radialProjection d.size (c.row.site 0)) (radialProjection d.size (c.row.site 2)) ≤ W := by
  have hR : 0 < d.size := by linarith
  have hU : 0 < U := by linarith
  have hp : 1.537*d.size ≤ c.half^2 := by
    nlinarith [c.half_sq, c.shallow, mul_le_mul_of_nonneg_left ht hR.le]
  have hp' : B*d.size ≤ c.half := by
    apply le_of_sq_le_sq _ c.half_nonnegative
    nlinarith only [hp,mul_le_mul_of_nonneg_right hu (sq_nonneg B),
      mul_le_mul_of_nonneg_right hB' hR.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg B)) hR.le]
  have hx : (1.537+3.92*B)*d.size ≤ (c.row.x+1)^2 := by
    nlinarith [c.half_nonnegative,mul_nonneg c.half_nonnegative (sub_nonneg.mpr hq)]
  let x := ‖c.row.site 0‖
  let y := ‖c.row.site 2‖
  have hx₀ : d.size ≤ x := (c.exterior 0).le
  have hy₀ : d.size ≤ y := (c.exterior 2).le
  have h₃ : y^2-x^2 = 4*(c.row.x+1) := by
    dsimp [x,y]
    rw [c.row.norm_sq,c.row.norm_sq]
    norm_num
    ring
  have hy : x ≤ y := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith [c.half_nonnegative]
  have h₄ : 2*(c.row.x+1) ≤ (y-x)*(d.size+0.23) := by
    have h₄ : x+y ≤ 2*(d.size+0.23) := by dsimp [x,y]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hy)]
  have h₅ : (d.size+0.23)^2 ≤ 1.002*d.size^2 := by
    nlinarith [mul_nonneg hR.le (show 0 ≤ d.size-345 by linarith)]
  have h₆ : 4*(1.537+3.92*B)*d.size ≤ (y-x)^2 * (1.002*d.size^2) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2*(c.row.x+1) by linarith [c.half_nonnegative]) h₄ 2
    linarith only [h,hx,mul_le_mul_of_nonneg_left h₅ (sq_nonneg (y-x))]
  have h₇ : 4*(1.537+3.92*B) ≤ 1.002*(y-x)^2*d.size := by
    apply le_of_mul_le_mul_right _ hR
    linarith
  have h₈ : 4-W^2 ≤ (y-x)^2 := by
    apply le_of_mul_le_mul_right _ hU
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (y-x))]
  have hid := radial_projection_pair_identity d.size (c.row.site 0) (c.row.site 2)
    (hR.trans (c.exterior 0)) (hR.trans (c.exterior 2))
  rw [c.row.span] at hid
  norm_num at hid
  let D := dist (radialProjection d.size (c.row.site 0)) (radialProjection d.size (c.row.site 2))
  change x*y*D^2 = d.size^2 * (4-(x-y)^2) at hid
  apply le_of_sq_le_sq _ hW
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  have h₉ := mul_le_mul hx₀ hy₀ hR.le (by linarith)
  change d.size^2 * D^2 ≤ _
  linarith only [hid,mul_le_mul_of_nonneg_right h₉ (sq_nonneg D),
    mul_le_mul_of_nonneg_left h₈ (sq_nonneg d.size)]


private theorem ChordData.depth_802 (c : ChordData d) (hr : 345 ≤ d.size)
    (hclass : ∀ i, A.radius i < 3.535 → A.radius i ≤ 0.72) :
    c.depth ≤ 0.802 := by
  have h := c.upper_check 0.198 (fun r hy hy' hx hx' hmin hcap => by
    apply r.upper (by norm_num) hr (by norm_num) hy hy' (by linarith) (by linarith) hmin hcap
      (fun i => hclass (r.owner i).index)
      (show Test 345 3.535 0.707 0.221189 0.221189 1 1.230806 0.513651 1.005111 1.001025 from
        by constructor <;> norm_num) (z := 0.198363) (z₁ := 0.201261)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (k := 2) (by decide)
      (show GapTest 345 1 0.707 0.707 0.203798 0.203798 0.203798
        0.496626 0.496626 0.496626 1.395552 1.395552 3 from by constructor <;> norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem ChordData.depth_797 (c : ChordData d) (hr : 345 ≤ d.size)
    (hclass : ∀ i, A.radius i < 3.535 → A.radius i ≤ 0.709) :
    c.depth ≤ 0.797 := by
  have h := c.upper_check 0.203 (fun r hy hy' hx hx' hmin hcap => by
    apply r.upper (by norm_num) hr (by norm_num) hy hy' (by linarith) (by linarith) hmin hcap
      (fun i => hclass (r.owner i).index)
      (show Test 345 3.535 0.707 0.226189 0.226189 1 1.244185 0.518334 1.005111 1.001025 from
        by constructor <;> norm_num) (z := 0.203363) (z₁ := 0.206261)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (k := 2) (by decide)
      (show GapTest 345 1 0.707 0.707 0.208798 0.208798 0.208798
        0.501642 0.501642 0.501642 1.394796 1.394796 3 from by constructor <;> norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem ChordData.tiny_pair (c : ChordData d) (hr : 345 ≤ d.size) (hu : d.size ≤ 460)
    (hb : ∀ i, 0.707106 ≤ (c.row.owner i).size)
    (hclass : ∀ i, A.radius i < 3.535 → A.radius i ≤ 0.72)
    (hcase : (∀ i, A.radius i < 3.535 → A.radius i ≤ 0.709) ∨
      (∀ i, 0.709 ≤ (c.row.owner i).size)) :
    c.row.owner 1 = c.row.owner 2 := by
  by_contra hne
  have ht := c.depth_802 hr hclass
  have hQ : c.row.x-c.half ≤ 1 := by linarith [c.stop]
  have hspan : dist (radialProjection d.size (c.row.site 0)) (radialProjection d.size (c.row.site 2)) ≤ 2 := by
    have h := c.row.tangent_span (by norm_num) hr (c.exterior 0) 2 (c.exterior 2)
    norm_num at h
    exact h
  by_cases ht₀ : c.depth ≤ 0.77
  · refine c.tight (show ShortTest 345 460 0.707106 0.068218 0.139319 0.213303 0.302765 0.421059 0.505615 1.404171 1.404885 0.101406 0.132048 2 from by constructor <;> norm_num)
      hr hu hb ?_ ?_ ?_ hspan hne
    · exact c.tight_site 0 (by norm_num) hr ht₀ (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.066775) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 1 (by norm_num) hr ht₀ (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.066775) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 2 (by norm_num) hr ht₀ (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.066775) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  by_cases hQ₀ : c.row.x-c.half ≤ 0.96
  · refine c.tight (show ShortTest 345 460 0.707106 0.06675 0.139106 0.214344 0.299654 0.420773 0.506627 1.404192 1.404949 0.104538 0.131379 2 from by constructor <;> norm_num)
      hr hu hb ?_ ?_ ?_ hspan hne
    · exact c.tight_site 0 (by norm_num) hr ht (by norm_num) hQ₀ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.068146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 1 (by norm_num) hr ht (by norm_num) hQ₀ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.068146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 2 (by norm_num) hr ht (by norm_num) hQ₀ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.068146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have h₀ : ‖c.row.site 0‖ ≤ d.size+0.23 := c.site hr 0 (by norm_num)
  have h₂ : ‖c.row.site 2‖ ≤ d.size+0.23 := c.site hr 2 (by norm_num)
  by_cases hr₀ : 355 ≤ d.size
  · refine c.tight (show ShortTest 355 460 0.707106 0.068583 0.139969 0.214155 0.303533 0.421932 0.506443 1.404194 1.404901 0.10066 0.132805 1.9962 from by constructor <;> norm_num)
      hr₀ hu hb ?_ ?_ ?_ ?_ hne
    · exact c.tight_site 0 (by norm_num) hr₀ ht (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.067181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 1 (by norm_num) hr₀ ht (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.067181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 2 (by norm_num) hr₀ ht (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.067181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.speed hr hu (by linarith) (by linarith) h₀ h₂ (B := 0.057)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have hu₀ : d.size ≤ 355 := by linarith
  rcases hcase with hcase | hcase
  · have ht₁ := c.depth_797 hr hcase
    refine c.tight (show ShortTest 345 355 0.707106 0.069377 0.141637 0.216778 0.305118 0.424045 0.508826 1.403935 1.404626 0.098816 0.134733 1.995 from by constructor <;> norm_num)
      hr hu₀ hb ?_ ?_ ?_ ?_ hne
    · exact c.tight_site 0 (by norm_num) hr ht₁ (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.067934) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 1 (by norm_num) hr ht₁ (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.067934) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 2 (by norm_num) hr ht₁ (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.067934) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.speed hr hu₀ (by linarith) (by linarith) h₀ h₂ (B := 0.065)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  · refine c.tight (show ShortTest 345 355 0.709 0.069589 0.14206 0.217413 0.305989 0.425237 0.510239 1.407683 1.408411 0.101694 0.134767 1.995 from by constructor <;> norm_num)
      hr hu₀ hcase ?_ ?_ ?_ ?_ hne
    · exact c.tight_site 0 (by norm_num) hr ht (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.068146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 1 (by norm_num) hr ht (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.068146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.tight_site 2 (by norm_num) hr ht (by norm_num) hQ (by norm_num)
        (by norm_num : (0:ℝ) ≤ 0.068146) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact c.speed hr hu₀ (by linarith) (by linarith) h₀ h₂ (B := 0.065)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)



/-- The first two exterior sites have different owners. The second
and third exterior sites share a disc.
This yields a lower bound on the chord depth, and an upper bound on the
distance from the endpoint to the last lattice site inside the disc. -/
theorem chord_constraints (C : Candidate A)
    (hr : 345 ≤ A.radius C.largest) (hc : A.radius C.middle ≤ 14)
    (hu : A.radius C.largest ≤ 460) (ha : 3.535 ≤ A.radius C.middle)
    (hb : 1/Real.sqrt 2 ≤ A.radius C.smallest)
    (hs : A.radius C.smallest ≤ 1) (d : DiscAddress A) (hd : d.size = A.radius C.largest) :
    0.78 < A.radius C.smallest ∧
      ∃ c : ChordData d, 0.5 < c.depth ∧ 0.5 < c.row.x-c.half ∧
        c.row.owner 1 = c.row.owner 2 := by
  have hs' := C.small_lt_091 hr hc ha hs
  have hR := hr.trans_eq hd.symm
  have hb₀ : 0.707106 ≤ A.radius C.smallest := by
    apply le_trans _ hb
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  obtain ⟨c⟩ := chord_data C hr hc ha (by linarith) hs'.le d hd
  have hmin (i : ℕ) : A.radius C.smallest ≤ (c.row.owner i).size := by
    rcases C.sizes (c.row.owner i).index with he | he | he
    · exact he.symm.le
    · exact C.first.le.trans_eq he.symm
    · exact (C.first.trans C.second).le.trans_eq he.symm
  have hsmall (b : ℝ) (h : A.radius C.smallest ≤ b) (i : Fin A.orbitCount)
      (hi : A.radius i < 3.535) : A.radius i ≤ b := by
    rcases C.sizes i with he | he | he
    · exact he.trans_le h
    · exact (hi.not_ge (ha.trans_eq he.symm)).elim
    · exact (hi.not_ge (ha.trans (C.second.le.trans_eq he.symm))).elim
  have he : c.row.owner 1 = c.row.owner 2 := by
    by_cases h : 0.72 ≤ A.radius C.smallest
    · exact c.pair hR (fun i => h.trans (hmin i))
    apply c.tiny_pair hR (hd.trans_le hu) (fun i => hb₀.trans (hmin i)) (hsmall _ (le_of_not_ge h))
    rcases le_total (A.radius C.smallest) 0.709 with h' | h'
    · exact Or.inl (hsmall _ h')
    · exact Or.inr (fun i => h'.trans (hmin i))
  have h := c.endpoint_bounds hR he
  refine ⟨?_, c, h.1, h.2, he⟩
  by_contra! hsmall
  have hh (i : Fin A.orbitCount) (_ : 0.707 ≤ A.radius i) (hi : A.radius i < 3.535) :
      A.radius i ≤ 0.78 := by
    rcases C.sizes i with he | he | he
    · exact he.trans_le hsmall
    · exact (hi.not_ge (ha.trans_eq he.symm)).elim
    · exact (hi.not_ge (ha.trans (C.second.le.trans_eq he.symm))).elim
  have h₀ := c.pair_radius hR he (c.sharper hh)
  exact h₀.not_ge (hh _ (c.lower 1) ((c.first_three hR).2.1.trans_lt (by norm_num)))

end FourChords
end GlobalOptimality
