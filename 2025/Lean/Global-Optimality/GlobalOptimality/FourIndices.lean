import GlobalOptimality.FourChords

/-! # Integer-coordinate reduction for the four chords

A lattice isometry carries a covered arrangement to a covered arrangement.
The signed axis coordinates of a large centre give eight one-sided chord
constraints, with the same two radii on every side.
-/

namespace GlobalOptimality
namespace FourIndices
open FourChords

variable {A : Arrangement}

private structure Frame (f : ℂ → ℂ) : Prop where
  add : ∀ x y, f (x+y) = f x+f y
  smul : ∀ (x : ℂ) (i : ℤ), f ((i:ℂ)*x) = (i:ℂ)*f x
  dist : ∀ x y, dist (f x) (f y) = dist x y
  onto : ∀ x y : ℤ, ∃ a b : ℤ, f (grid a b) = grid x y

private def signed (s t : ℤ) (swap : Bool) (x : ℂ) : ℂ :=
  if swap then point (s*x.im) (t*x.re) else point (s*x.re) (t*x.im)

private theorem signed_frame (s t : ℤ) (hs : s^2 = 1) (ht : t^2 = 1) (swap : Bool) :
    Frame (signed s t swap) := by
  have hs' : (s:ℝ)^2 = 1 := by exact_mod_cast hs
  have ht' : (t:ℝ)^2 = 1 := by exact_mod_cast ht
  constructor
  · intro x y
    cases swap <;> apply Complex.ext <;> simp [signed,point] <;> ring
  · intro x i
    cases swap <;> apply Complex.ext <;> simp [signed,point,Complex.mul_re,Complex.mul_im] <;> ring
  · intro x y
    apply le_antisymm <;> apply le_of_sq_le_sq _ dist_nonneg <;>
      rw [dist_sq_coordinates,dist_sq_coordinates] <;> cases swap <;>
      simp [signed,point] <;>
      nlinarith only [congrArg (fun a : ℝ => a*(x.re-y.re)^2) hs',
        congrArg (fun a : ℝ => a*(x.im-y.im)^2) ht',
        congrArg (fun a : ℝ => a*(x.im-y.im)^2) hs',
        congrArg (fun a : ℝ => a*(x.re-y.re)^2) ht']
  · intro x y
    cases swap
    · refine ⟨s*x,t*y,?_⟩
      apply Complex.ext <;> simp [signed,grid,point] <;> nlinarith [congrArg (fun a : ℝ => a*x) hs',
        congrArg (fun a : ℝ => a*y) ht']
    · refine ⟨t*y,s*x,?_⟩
      apply Complex.ext <;> simp [signed,grid,point] <;> nlinarith [congrArg (fun a : ℝ => a*x) hs',
        congrArg (fun a : ℝ => a*y) ht']

private def Arrangement.map (A : Arrangement) {f : ℂ → ℂ} (H : Frame f)
    (hdet : (f A.u).re*(f A.v).im-(f A.u).im*(f A.v).re ≠ 0) : Arrangement where
  orbitCount := A.orbitCount
  orbitCount_pos := A.orbitCount_pos
  u := f A.u
  v := f A.v
  det_ne := hdet
  centre i := f (A.centre i)
  radius := A.radius
  radius_pos := A.radius_pos
  sizes := A.sizes
  sizes_card := A.sizes_card
  radius_mem := A.radius_mem
  separate i j a b c d h := by
    simpa only [H.add,H.smul] using
      (show A.radius i + A.radius j ≤
        dist (f (A.centre i + (a:ℂ)*A.u + (b:ℂ)*A.v))
          (f (A.centre j + (c:ℂ)*A.u + (d:ℂ)*A.v)) by rw [H.dist]; exact A.separate i j a b c d h)
  cover x y := by
    obtain ⟨a,b,h⟩ := H.onto x y
    obtain ⟨i,j,k,hc⟩ := A.cover a b
    refine ⟨i,j,k,?_⟩
    rw [← h,← H.smul,← H.smul,← H.add,← H.add,H.dist]
    exact hc

private theorem signed_det (A : Arrangement) (s t : ℤ) (hs : s^2 = 1) (ht : t^2 = 1)
    (swap : Bool) :
    (signed s t swap A.u).re * (signed s t swap A.v).im -
      (signed s t swap A.u).im * (signed s t swap A.v).re ≠ 0 := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by nlinarith)
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by nlinarith)
  cases swap
  · convert mul_ne_zero (mul_ne_zero hs' ht') A.det_ne using 1
    simp [signed,point]
    ring
  · convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs' ht') A.det_ne) using 1
    simp [signed,point]
    ring

private def Candidate.map (C : Candidate A) {f : ℂ → ℂ} (H : Frame f)
    (hdet : (f A.u).re*(f A.v).im-(f A.u).im*(f A.v).re ≠ 0) :
    Candidate (Arrangement.map A H hdet) where
  largest := C.largest
  middle := C.middle
  smallest := C.smallest
  maximum := C.maximum
  small := C.small
  first := C.first
  second := C.second
  sizes := C.sizes
  radius_lower := C.radius_lower
  middle_lower := C.middle_lower


/-- One end of a chord, before the centre is translated to a
half-integral lattice origin. -/
structure End (R s x y : ℝ) where
  level : ℤ
  last : ℤ
  half : ℝ
  lower : 0.5 < R+y-level
  upper : R+y-level ≤ 0.854
  half_pos : 0 ≤ half
  half_sq : half^2 = R^2-(level-y)^2
  near : (last:ℝ)-x ≤ half
  far : half < (last:ℝ)-x + 0.5
  lens : ((last:ℝ)-x+2.5)^2 + 2*(level-y)*Real.sqrt (s^2-1/4) ≥
    half^2 + 2*R*s + 1/4

structure Band (C : Candidate A) : Prop where
  lower : 345 ≤ A.radius C.largest
  upper : A.radius C.largest ≤ 460
  middle : 3.535 ≤ A.radius C.middle
  cap : A.radius C.middle ≤ 14
  small : 1/Real.sqrt 2 ≤ A.radius C.smallest
  small' : A.radius C.smallest ≤ 1

private theorem end_exists (C : Candidate A) (H : Band C) :
    Nonempty (End (A.radius C.largest) (A.radius C.smallest) (A.centre C.largest).re (A.centre C.largest).im) := by
  let d : DiscAddress A := ⟨C.largest,0,0⟩
  obtain ⟨_,c,ht,hd,he⟩ := chord_constraints C H.lower H.cap H.upper H.middle H.small H.small' d rfl
  obtain ⟨X,Y,hx,hy⟩ := c.lattice
  have hpos : d.position = A.centre C.largest := by simp [d,DiscAddress.position]
  have hsize : d.size = A.radius C.largest := rfl
  have hheight := c.height
  have hsq := c.half_sq
  have htop := c.shallow
  have hstop := c.stop
  rw [hpos] at hx hy
  rw [hsize] at hheight hsq
  refine ⟨⟨Y,X-1,c.half,by linarith,by linarith,c.half_nonnegative,?_,?_,?_,?_⟩⟩
  · have h := congrArg (fun z : ℝ => z^2) (show (Y:ℝ)-(A.centre C.largest).im =
        A.radius C.largest - c.depth by linarith)
    linarith
  · push_cast; linarith
  · push_cast; linarith
  · obtain ⟨s,y,hs,_,hs',hy₀,hy₂,h⟩ := c.lens (by rw [hsize]; exact H.lower) he
    have hs₀ : s = A.radius C.smallest := by
      rcases C.sizes (c.row.owner 1).index with h₁ | h₁ | h₁
      · exact hs.trans h₁
      · have h₂ : s = A.radius C.middle := hs.trans h₁
        linarith [H.middle]
      · have h₂ : s = A.radius C.largest := hs.trans h₁
        linarith [H.lower]
    have hy₁ : y = Real.sqrt (A.radius C.smallest^2-1/4) := by
      rw [← hs₀,← hy₂,Real.sqrt_sq hy₀]
    rw [hs₀,hy₁,hsize] at h
    have h₁ : (Y:ℝ)-(A.centre C.largest).im = A.radius C.largest - c.depth := by linarith
    push_cast
    rw [h₁, ← hx]
    linarith only [h]

private theorem signed_end (C : Candidate A) (H : Band C) (s t : ℤ)
    (hs : s^2 = 1) (ht : t^2 = 1) (swap : Bool) :
    Nonempty (End (A.radius C.largest) (A.radius C.smallest) (signed s t swap (A.centre C.largest)).re
      (signed s t swap (A.centre C.largest)).im) :=
  end_exists (Candidate.map C (signed_frame s t hs ht swap) (signed_det A s t hs ht swap))
    ⟨H.lower,H.upper,H.middle,H.cap,H.small,H.small'⟩

private theorem two_ends (C : Candidate A) (H : Band C) (s t : ℤ)
    (hs : s^2 = 1) (ht : t^2 = 1) (swap : Bool) :
    let z := signed s t swap (A.centre C.largest)
    Nonempty (End (A.radius C.largest) (A.radius C.smallest) z.re z.im) ∧
      Nonempty (End (A.radius C.largest) (A.radius C.smallest) (-z.re) z.im) := by
  refine ⟨signed_end C H s t hs ht swap,?_⟩
  have h := signed_end C H (-s) t (by rw [neg_sq,hs]) ht swap
  cases swap <;> simpa [signed,point] using h


/-- The opposite levels determine a half-integral centre coordinate.
The two possible sums of levels agree since their difference is integral
and smaller than one in absolute value. -/
private theorem equal_level_sums {R s x y : ℝ}
    (a : End R s x y) (b : End R s x (-y))
    (c : End R s y x) (d : End R s y (-x)) : a.level+b.level = c.level+d.level := by
  have h₁ : (a.level+b.level : ℝ) < (c.level+d.level : ℝ) + 1 := by
    linarith [a.lower,b.lower,c.upper,d.upper]
  have h₂ : (c.level+d.level : ℝ) < (a.level+b.level : ℝ) + 1 := by
    linarith [a.upper,b.upper,c.lower,d.lower]
  have h₃ : a.level+b.level < c.level+d.level+1 := by exact_mod_cast h₁
  have h₄ : c.level+d.level < a.level+b.level+1 := by exact_mod_cast h₂
  omega

/-- After a half-integral origin is chosen, each side contributes one
absolute lattice index. The first inequality uses the nearer endpoint,
the second the farther one. -/
structure Side (R s n h a : ℝ) where
  k : ℝ
  half : ℝ
  grid : ∃ j : ℤ, k - n = j
  thick : 0.5 < R-n+h
  thin : R-n+h ≤ 0.854
  half_pos : 0 ≤ half
  half_sq : half^2 = R^2-(n-h)^2
  near : k+|a| ≤ half
  far : half < k+0.5-|a|
  lens : (k+2.5-a)^2 + 2*(n-h)*Real.sqrt (s^2-1/4) ≥ half^2 + 2*R*s + 1/4

private theorem side_of_ends {R s n x y a h : ℝ} {m : ℝ}
    (u : End R s x y) (v : End R s (-x) y)
    (hx : x = m+a) (hy : (u.level:ℝ)-y = n-h)
    (hm : ∃ j : ℤ, n + m = j) (hm' : ∃ j : ℤ, n-m = j) (ha : |a| ≤ 0.177) :
    Nonempty (Side R s n h a) := by
  have hv : u.level = v.level := by
    have h₁ : u.level < v.level+1 := by
      exact_mod_cast (show (u.level:ℝ) < (v.level:ℝ)+1 by linarith [u.lower,v.upper])
    have h₂ : v.level < u.level+1 := by
      exact_mod_cast (show (v.level:ℝ) < (u.level:ℝ)+1 by linarith [v.lower,u.upper])
    omega
  have hp : u.half = v.half := by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (by first | exact u.half_pos | exact v.half_pos)
    all_goals rw [u.half_sq, v.half_sq, hv]
  have hk : (2:ℝ)*m = (u.last:ℝ)-v.last := by
    have h₁ : (u.last:ℝ)-m < (v.last:ℝ)+m+1 := by
      linarith [u.near,v.far,(abs_le.mp ha).2]
    have h₂ : (v.last:ℝ)+m < (u.last:ℝ)-m+1 := by
      linarith [v.near,u.far,(abs_le.mp ha).1]
    obtain ⟨j,hj⟩ := hm
    obtain ⟨k,hk⟩ := hm'
    have h₃ : (u.last:ℝ)-j+k < (v.last:ℝ)+1 := by linarith
    have h₄ : (v.last:ℝ) < (u.last:ℝ)-j+k+1 := by linarith
    have h₅ : u.last-j+k < v.last+1 := by exact_mod_cast h₃
    have h₆ : v.last < u.last-j+k+1 := by exact_mod_cast h₄
    have h₇ : (u.last:ℝ)-j+k = (v.last:ℝ) := by exact_mod_cast (show u.last-j+k = v.last by omega)
    linarith
  have hk' : (u.last:ℝ)-m = (v.last:ℝ)+m := by linarith
  obtain ⟨j,hj⟩ := hm
  refine ⟨⟨(u.last:ℝ)-m,u.half,⟨u.last-j,by push_cast; linarith⟩,
    by linarith [u.lower],by linarith [u.upper],u.half_pos,?_,?_,?_,?_⟩⟩
  · rw [u.half_sq, ← hy]
  · rw [abs_eq_max_neg]
    rcases le_total a (-a) with h₁ | h₁
    · rw [max_eq_right h₁]
      linarith [u.near]
    · rw [max_eq_left h₁]
      linarith [v.near]
  · rw [abs_eq_max_neg]
    rcases le_total a (-a) with h₁ | h₁
    · rw [max_eq_right h₁]
      linarith [v.far]
    · rw [max_eq_left h₁]
      linarith [u.far]
  · rw [← hy]
    have h := u.lens
    rw [show (u.last:ℝ)-m+2.5-a = u.last-x+2.5 by linarith]
    exact h

/-- The four sorted indices are obtained in the order y, x, −x, −y. -/
structure Indices (R s : ℝ) where
  n : ℝ
  x : ℝ
  y : ℝ
  top : Side R s n y x
  right : Side R s n x y
  left : Side R s n (-x) y
  bottom : Side R s n (-y) x
  x_pos : 0 ≤ x
  xy : x ≤ y
  y_bound : y ≤ 0.177
  n_grid : ∃ N : ℤ, 2*n = N
  n_lo : 344.5 ≤ n
  n_hi : n ≤ 459.5



private theorem side_position {R s n X Y m l a h : ℝ}
    (h₁ : 0.5 < R-n) (h₂ : R-n ≤ 0.854)
    (hX : X = m+a) (hY : Y = l+h)
    (hm : ∃ i : ℤ, n+m = i) (hm' : ∃ i : ℤ, n-m = i)
    (hl : ∃ i : ℤ, n+l = i)
    (ha : |a| ≤ 0.177) (hh : |h| ≤ 0.177)
    (u : End R s X Y) (v : End R s (-X) Y) :
    Nonempty (Side R s n h a) := by
  obtain ⟨j,hj⟩ := hl
  have he : u.level = j := by
    have h₃ : (u.level:ℝ) < j+1 := by linarith [u.lower,(abs_le.mp hh).2]
    have h₄ : (j:ℝ) < u.level+1 := by linarith [u.upper,(abs_le.mp hh).1]
    have h₅ : u.level < j+1 := by exact_mod_cast h₃
    have h₆ : j < u.level+1 := by exact_mod_cast h₄
    omega
  exact side_of_ends u v hX (by rw [he]; linarith) hm hm' ha

private theorem construct {R s X Y n m l a h : ℝ}
    (h₁ : 0.5 < R-n) (h₂ : R-n ≤ 0.854)
    (hn : ∃ i : ℤ, 2*n = i) (hn₁ : 344.5 ≤ n) (hn₂ : n ≤ 459.5)
    (hX : X = m+a) (hY : Y = l+h)
    (hm : ∃ i : ℤ, n+m = i) (hm' : ∃ i : ℤ, n-m = i)
    (hl : ∃ i : ℤ, n+l = i) (hl' : ∃ i : ℤ, n-l = i)
    (ha : 0 ≤ a) (hah : a ≤ h) (hh : h ≤ 0.177)
    (top : Nonempty (End R s X Y) ∧ Nonempty (End R s (-X) Y))
    (bottom : Nonempty (End R s X (-Y)) ∧ Nonempty (End R s (-X) (-Y)))
    (right : Nonempty (End R s Y X) ∧ Nonempty (End R s (-Y) X))
    (left : Nonempty (End R s Y (-X)) ∧ Nonempty (End R s (-Y) (-X))) :
    ∃ I : Indices R s, I.n = n ∧ I.x = a ∧ I.y = h := by
  have ha' : |a| ≤ 0.177 := by rw [abs_of_nonneg ha]; linarith
  have hh' : |h| ≤ 0.177 := by rw [abs_of_nonneg (ha.trans hah)]; exact hh
  obtain ⟨u⟩ := side_position h₁ h₂ hX hY hm hm' hl ha' hh' top.1.some top.2.some
  obtain ⟨v⟩ := side_position h₁ h₂ hX (show -Y = -l + -h by linarith) hm hm'
    (by simpa [sub_eq_add_neg] using hl') ha' (by simpa [sub_eq_add_neg] using hh') bottom.1.some bottom.2.some
  obtain ⟨p⟩ := side_position h₁ h₂ hY hX hl hl' hm hh' ha' right.1.some right.2.some
  obtain ⟨q⟩ := side_position h₁ h₂ hY (show -X = -m + -a by linarith) hl hl'
    (by simpa [sub_eq_add_neg] using hm') hh' (by simpa [sub_eq_add_neg] using ha') left.1.some left.2.some
  exact ⟨⟨n,a,h,u,p,q,v,ha,hah,hh,hn,hn₁,hn₂⟩,rfl,rfl,rfl⟩

private theorem choose_sign {x m n : ℝ}
    (hm : ∃ i : ℤ, n+m = i) (hm' : ∃ i : ℤ, n-m = i) :
    ∃ s : ℤ, s^2 = 1 ∧ (s:ℝ)*x = (s:ℝ)*m + |x-m| ∧
      (∃ i : ℤ, n+s*m = i) ∧ (∃ i : ℤ, n-s*m = i) := by
  rcases le_total m x with h | h
  · exact ⟨1,by norm_num,by rw [abs_of_nonneg (sub_nonneg.mpr h)]; norm_num,
      by simpa [sub_eq_add_neg] using hm,by simpa [sub_eq_add_neg] using hm'⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_nonpos (sub_nonpos.mpr h)]; norm_num; ring,
      by simpa [sub_eq_add_neg] using hm',by simpa [sub_eq_add_neg] using hm⟩

/-- A translation to the nominal lattice origin, after sign changes
and possibly an interchange of coordinates. -/
structure Placement (C : Candidate A) (I : Indices (A.radius C.largest) (A.radius C.smallest)) where
  B : Arrangement
  D : Candidate B
  radius : B.radius D.largest = A.radius C.largest
  middle : B.radius D.middle = A.radius C.middle
  small : B.radius D.smallest = A.radius C.smallest
  m : ℝ
  l : ℝ
  grid_m : ∃ i : ℤ, I.n+m = i
  grid_l : ∃ i : ℤ, I.n+l = i
  centre_x : (B.centre D.largest).re = m+I.x
  centre_y : (B.centre D.largest).im = l+I.y

theorem placed_indices (C : Candidate A) (H : Band C) :
    ∃ I : Indices (A.radius C.largest) (A.radius C.smallest), Nonempty (Placement C I) := by
  let R := A.radius C.largest
  let S := A.radius C.smallest
  let x := (A.centre C.largest).re
  let y := (A.centre C.largest).im
  obtain ⟨a⟩ : Nonempty (End R S x y) := end_exists C H
  obtain ⟨b⟩ : Nonempty (End R S x (-y)) := by simpa [R,S,x,y,signed,point] using signed_end C H 1 (-1) (by norm_num) (by norm_num) false
  obtain ⟨c⟩ : Nonempty (End R S y x) := by simpa [R,S,x,y,signed,point] using signed_end C H 1 1 (by norm_num) (by norm_num) true
  obtain ⟨d⟩ : Nonempty (End R S y (-x)) := by simpa [R,S,x,y,signed,point] using signed_end C H 1 (-1) (by norm_num) (by norm_num) true
  let n := ((a.level:ℝ)+b.level)/2
  let m := ((c.level:ℝ)-d.level)/2
  let l := ((a.level:ℝ)-b.level)/2
  have he : (a.level:ℝ)+b.level = (c.level:ℝ)+d.level := by
    exact_mod_cast equal_level_sums a b c d
  have hn₀ : 0.5 < R-n := by dsimp [n]; linarith [a.lower,b.lower]
  have hn₁ : R-n ≤ 0.854 := by dsimp [n]; linarith [a.upper,b.upper]
  have hn : ∃ i : ℤ, 2*n = i := ⟨a.level+b.level,by dsimp [n]; push_cast; ring⟩
  have hn₂ : 344.5 ≤ n := by
    have hR : 345 ≤ R := H.lower
    have hN : (689:ℝ) ≤ (a.level:ℝ)+b.level := by
      have h : (688:ℝ) < (a.level:ℝ)+b.level := by linarith [a.upper,b.upper]
      have h' : (688:ℤ) < a.level+b.level := by exact_mod_cast h
      exact_mod_cast (show (689:ℤ) ≤ a.level+b.level by omega)
    dsimp [n]
    linarith
  have hn₃ : n ≤ 459.5 := by
    have hR : R ≤ 460 := H.upper
    linarith
  have hx : |x-m| ≤ 0.177 := by
    dsimp [m]
    exact abs_le.mpr ⟨by linarith [c.lower,d.upper],by linarith [c.upper,d.lower]⟩
  have hy : |y-l| ≤ 0.177 := by
    dsimp [l]
    exact abs_le.mpr ⟨by linarith [a.lower,b.upper],by linarith [a.upper,b.lower]⟩
  obtain ⟨s,hs,hs',hm,hm'⟩ := choose_sign (x := x)
    (show ∃ i : ℤ, n+m = i from ⟨c.level,by dsimp [n,m]; linarith⟩)
    (show ∃ i : ℤ, n-m = i from ⟨d.level,by dsimp [n,m]; linarith⟩)
  obtain ⟨t,ht,ht',hl,hl'⟩ := choose_sign (x := y)
    (show ∃ i : ℤ, n+l = i from ⟨a.level,by dsimp [n,l]; linarith⟩)
    (show ∃ i : ℤ, n-l = i from ⟨b.level,by dsimp [n,l]; linarith⟩)
  have ht₀ := two_ends C H s t hs ht false
  have ht₁ := two_ends C H s (-t) hs (by rw [neg_sq,ht]) false
  have ht₂ := two_ends C H t s ht hs true
  have ht₃ := two_ends C H t (-s) ht (by rw [neg_sq,hs]) true
  simp [signed,point] at ht₀ ht₁ ht₂ ht₃
  rcases le_total |x-m| |y-l| with h | h
  · obtain ⟨I,hi₀,hi₁,hi₂⟩ := construct hn₀ hn₁ hn hn₂ hn₃ hs' ht' hm hm' hl hl'
      (abs_nonneg _) h hy ht₀ ht₁ ht₂ ht₃
    let F := signed_frame s t hs ht false
    let det := signed_det A s t hs ht false
    refine ⟨I,⟨⟨Arrangement.map A F det,Candidate.map C F det,rfl,rfl,rfl,s*m,t*l,?_,?_,?_,?_⟩⟩⟩
    · rw [hi₀]; exact hm
    · rw [hi₀]; exact hl
    · rw [hi₁]; exact hs'
    · rw [hi₂]; exact ht'
  · obtain ⟨I,hi₀,hi₁,hi₂⟩ := construct hn₀ hn₁ hn hn₂ hn₃ ht' hs' hl hl' hm hm'
      (abs_nonneg _) h hx ht₂ ht₃ ht₀ ht₁
    let F := signed_frame t s ht hs true
    let det := signed_det A t s ht hs true
    refine ⟨I,⟨⟨Arrangement.map A F det,Candidate.map C F det,rfl,rfl,rfl,t*l,s*m,?_,?_,?_,?_⟩⟩⟩
    · rw [hi₀]; exact hl
    · rw [hi₀]; exact hm
    · rw [hi₁]; exact ht'
    · rw [hi₂]; exact hs'

theorem integer_coordinates (C : Candidate A) (H : Band C) :
    Nonempty (Indices (A.radius C.largest) (A.radius C.smallest)) := by
  obtain ⟨I,_⟩ := placed_indices C H
  exact ⟨I⟩


private theorem Side.order {R p n h a h' a' : ℝ} (s : Side R p n h a) (t : Side R p n h' a')
    (hn : 344.5 ≤ n) (hh : h ≤ h') (hh' : h' ≤ 0.177) :
    s.k ≤ t.k := by
  have hp : s.half ≤ t.half := by
    apply le_of_sq_le_sq _ t.half_pos
    rw [s.half_sq,t.half_sq]
    have h := pow_le_pow_left₀ (show 0 ≤ n-h' by linarith) (show n-h' ≤ n-h by linarith) 2
    linarith
  obtain ⟨i,hi⟩ := s.grid
  obtain ⟨j,hj⟩ := t.grid
  have h₁ : (i:ℝ) < j+1 := by
    linarith [s.near, t.far, abs_nonneg a,abs_nonneg a']
  have h₂ : i < j+1 := by exact_mod_cast h₁
  have h₃ : (i:ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
  linarith

theorem Indices.ordered {R p : ℝ} (I : Indices R p) :
    I.bottom.k ≤ I.left.k ∧ I.left.k ≤ I.right.k ∧ I.right.k ≤ I.top.k :=
  ⟨I.bottom.order I.left I.n_lo (by linarith [I.xy]) (by linarith [I.x_pos]),
    I.left.order I.right I.n_lo (by linarith [I.x_pos]) (by linarith [I.xy,I.y_bound]),
    I.right.order I.top I.n_lo I.xy I.y_bound⟩

theorem Side.index_bounds {R p n h a : ℝ} (s : Side R p n h a)
    (hr : 345 ≤ R) (hu : R ≤ 460) (_ha : |a| ≤ 0.177) : 17 ≤ s.k ∧ s.k < 33 := by
  have hs : 18 ≤ s.half := by
    apply le_of_sq_le_sq _ s.half_pos
    rw [s.half_sq]
    have h₁ : 0 ≤ n-h := by linarith [s.thin]
    have h₂ := pow_le_pow_left₀ h₁ (show n-h ≤ R-0.5 by linarith [s.thick]) 2
    nlinarith
  have hs' : s.half < 33 := by
    by_contra! hbad
    have h₁ : 0 ≤ R-0.854 := by linarith
    have h₂ := pow_le_pow_left₀ h₁ (show R-0.854 ≤ n-h by linarith [s.thin]) 2
    nlinarith [s.half_sq]
  constructor <;> linarith [s.near,s.far,abs_nonneg a]

theorem Side.inequalities {R p n h a z : ℝ} (s : Side R p n h a)
    (hk : 0 ≤ s.k) (ha : 0 ≤ a)
    (hz : 2*n*z = R^2-n^2-h^2-a^2) :
    s.k*(s.k+2*a) ≤ 2*n*(z+h) ∧
      2*n*(z+h) ≤ (s.k+0.5)*(s.k+0.5-2*a) := by
  have hx : 2*n*(z+h) = s.half^2-a^2 := by linarith [s.half_sq]
  have h₁ := s.near
  have h₂ := s.far
  rw [abs_of_nonneg ha] at h₁ h₂
  have h₃ : 0 ≤ s.k+a := add_nonneg hk ha
  have h₄ := pow_le_pow_left₀ h₃ h₁ 2
  have h₅ := pow_le_pow_left₀ s.half_pos h₂.le 2
  constructor <;> linarith


noncomputable def Indices.z {R s : ℝ} (I : Indices R s) : ℝ :=
  (R^2-I.n^2-I.x^2-I.y^2)/(2*I.n)

theorem Indices.z_eq {R s : ℝ} (I : Indices R s) :
    2*I.n*I.z = R^2-I.n^2-I.x^2-I.y^2 := by
  have hn : 0 < I.n := by linarith [I.n_lo]
  unfold z
  field_simp

theorem Side.pair_bound {R s n h a z : ℝ} (e : Side R s n h a)
    (hz : 2*n*z = R^2-n^2-h^2-a^2) :
    2*n*(z+h) ≤ (e.k+2.5)^2 - 2*(e.k+2.5)*a +
      2*Real.sqrt (s^2-1/4)*(n-h) - 2*s*R - 1/4 := by
  linarith [e.lens,e.half_sq]

structure Bounds (R s n z h a k : ℝ) : Prop where
  lo : k*(k+2*a) ≤ 2*n*(z+h)
  hi : 2*n*(z+h) ≤ (k+0.5)*(k+0.5-2*a)
  lens : 2*n*(z+h) ≤ (k+2.5)^2-2*(k+2.5)*a+2*Real.sqrt (s^2-1/4)*(n-h)-2*s*R-1/4
  min : 17 ≤ k
  max : k < 33

theorem Side.bounds {R s n h a z : ℝ} (e : Side R s n h a)
    (hr : 345 ≤ R) (hu : R ≤ 460) (ha : 0 ≤ a) (ha' : a ≤ 0.177)
    (hz : 2*n*z = R^2-n^2-h^2-a^2) :
    Bounds R s n z h a e.k := by
  have hi := e.index_bounds hr hu (by rw [abs_of_nonneg ha]; exact ha')
  have h := e.inequalities (by linarith [hi.1]) ha hz
  exact ⟨h.1,h.2,e.pair_bound hz,hi.1,hi.2⟩

theorem Indices.constraints {R s : ℝ} (I : Indices R s) (hr : 345 ≤ R) (hu : R ≤ 460) :
    Bounds R s I.n I.z I.y I.x I.top.k ∧
    Bounds R s I.n I.z I.x I.y I.right.k ∧
    Bounds R s I.n I.z (-I.x) I.y I.left.k ∧
    Bounds R s I.n I.z (-I.y) I.x I.bottom.k := by
  have hy : 0 ≤ I.y := I.x_pos.trans I.xy
  have hx' := I.xy.trans I.y_bound
  exact ⟨I.top.bounds hr hu I.x_pos hx' (by linarith [I.z_eq]),
    I.right.bounds hr hu hy I.y_bound I.z_eq,
    I.left.bounds hr hu hy I.y_bound (by linarith [I.z_eq]),
    I.bottom.bounds hr hu I.x_pos hx' (by linarith [I.z_eq])⟩

theorem Indices.z_bounds {R s : ℝ} (I : Indices R s) :
    R-I.n ≤ I.z ∧ I.z ≤ R-I.n+0.002 := by
  have hn : 0 < I.n := by linarith [I.n_lo]
  have h₁ : 0.5 ≤ R-I.n := by linarith [I.top.thick,I.bottom.thick]
  have h₂ : R-I.n ≤ 0.854 := by linarith [I.top.thin,I.bottom.thin]
  have hy : 0 ≤ I.y := I.x_pos.trans I.xy
  have h₃ := pow_le_pow_left₀ I.x_pos (I.xy.trans I.y_bound) 2
  have h₄ := pow_le_pow_left₀ hy I.y_bound 2
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*I.n by positivity)
    nlinarith [I.z_eq, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5) h₁ 2]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*I.n by positivity)
    nlinarith [I.z_eq, pow_le_pow_left₀ (by linarith : 0 ≤ R-I.n) h₂ 2,
      sq_nonneg I.x, sq_nonneg I.y, I.n_lo]

end FourIndices
end GlobalOptimality
