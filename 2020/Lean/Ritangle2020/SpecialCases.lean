module

public import Ritangle2020.TreeEstimates
public import Ritangle2020.Connector

@[expose] public section

/-! Four-leaf trees in the wide rectangle. Reflections are applied to
the actual arms and connector, retaining their lengths and signed moments. -/
namespace Ritangle2020.ReducedGraph.OrderedArms
open Set Real Side
open scoped Classical
noncomputable section

def Box (p : MixedPath) := ∀ t ∈ Icc (0:ℝ) 1, p.s t ∈ Icc 0 1 ∧ p.z t ∈ Icc 0 2

private theorem box_flipS {p : MixedPath} (h : Box p) : Box (p.flipS 1) := by
  intro t ht
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h t ht
  exact ⟨⟨sub_nonneg.mpr h₂,sub_le_self _ h₁⟩,h₃⟩

private theorem box_flipZ {p : MixedPath} (h : Box p) : Box (p.flipZ 2) := by
  intro t ht
  obtain ⟨h₁,⟨h₂,h₃⟩⟩ := h t ht
  exact ⟨h₁,⟨sub_nonneg.mpr h₃,sub_le_self _ h₂⟩⟩

/-- Coordinates pointing from the wall towards each branch. The paths
b, r, c, d meet bottom, right, top-right and top-left respectively.
The connector k runs from the left branch to the right branch. -/
private theorem mixed_raw (b r c d k : MixedPath)
    (hb : Box b) (hr : Box r) (hc : Box c) (hd : Box d) (hk : Box k)
    (hb₀ : b.s 0 = 0) (hr₀ : r.z 0 = 2) (hc₀ : c.s 0 = 1) (hd₀ : d.s 0 = 1)
    (hP : b.s 1 = k.s 0 ∧ d.s 1 = k.s 0 ∧ d.z 1 = k.z 0)
    (hQ : c.s 1 = k.s 1 ∧ c.z 1 = k.z 1 ∧ r.z 1 = k.z 1 ∧ r.s 1 = k.s 1)
    (hA : b.moment - d.moment = d.z 0 - 1/2)
    (hB : c.moment - d.moment - k.moment = 1/2 + d.z 0 - c.z 0)
    (hC : r.moment - c.moment = 1/2 + c.z 0 - 2)
    (htop : √π ≤ d.length + k.length + c.length)
    (hcorner : √(π/2) ≤ c.length + r.length) :
    wideLength < b.length + r.length + c.length + d.length + k.length := by
  let g : MixedPaths := {
    AD := b
    AB := d.flipS 1
    BC := c.flipS 1
    CD := r.swap.flipS 2
    PQ := k.flipS 1
    AD_start := hb₀
    AB_start := sub_eq_zero.mpr hd₀.symm
    BC_start := sub_eq_zero.mpr hc₀.symm
    CD_start := sub_eq_zero.mpr hr₀.symm
    AD_range := fun t ht => (hb t ht).1
    AB_range := fun t ht => (box_flipS hd t ht).1
    BC_range := fun t ht => (box_flipS hc t ht).1
    CD_range := fun t ht => ⟨sub_nonneg.mpr (hr t ht).2.2,sub_le_self _ (hr t ht).2.1⟩
    PQ_range := fun t ht => (box_flipS hk t ht).1
    P_height := by simp [MixedPath.flipS,hP.1]
    P_top := by simp [MixedPath.flipS,hP.2.1]
    Q_top := by simp [MixedPath.flipS,hQ.1]
    Q_right := by simp [MixedPath.flipS,MixedPath.swap,hQ.2.2.1]
    areaA := by
      rw [MixedPath.flipS_moment]
      simp only [MixedPath.flipS,hP.2.2]
      linarith
    areaB := by
      rw [MixedPath.flipS_moment,MixedPath.flipS_moment,MixedPath.flipS_moment]
      rw [hP.2.2,hQ.2.1]
      linarith
    areaC := by
      rw [MixedPath.flipS_moment,MixedPath.flipS_moment,MixedPath.swap_moment]
      simp only [MixedPath.flipS,MixedPath.swap,hQ.2.1,hQ.2.2.1,hQ.2.2.2,hr₀]
      linear_combination -hC
    top_perim := by simpa using htop
    corner_perim := by simpa using hcorner }
  have h := g.lower
  dsimp [MixedPaths.L,g] at h
  simp only [MixedPath.flipS_length,MixedPath.swap_length] at h
  linarith

variable {D : Dissection 2} {R : ReducedGraph D} (A : R.OrderedArms 4)

private def inArm (i : Fin 4) := (A.arm i).P.reverse.coords

private theorem arm_box (i : Fin 4) : Box (inArm A i) := by
  intro t ht
  have h := A.arm_rect i (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact ⟨h.2.2,⟨h.1,h.2.1⟩⟩

private theorem arm_in (i : Fin 4) :
    (inArm A i).z 1 = (A.branch i).val 0 ∧ (inArm A i).s 1 = (A.branch i).val 1 := by
  rw [← A.start_x,← A.start_y]
  simp [inArm,Curve.coords,Curve.reverse,Curve.x,Curve.y,p]

private theorem arm_out (i : Fin 4) :
    (inArm A i).z 0 = frame 2 (A.s i) 0 ∧ (inArm A i).s 0 = frame 2 (A.s i) 1 := by
  rw [← A.finish_x,← A.finish_y]
  simp [inArm,Curve.coords,Curve.reverse,Curve.x,Curve.y,p]

private theorem arm_length (i : Fin 4) : (inArm A i).length = A.len i :=
  (A.arm i).P.reverse_length

private theorem area_step (hwall : R.WallContact) {i j : Fin 4} (hij : i < j)
    (h : j.val = i.val + 1) :
    (inArm A i).moment - (inArm A j).moment + A.bridgeMoment (A.branch i) (A.branch j) =
      1/2 + wallPrimitive 2 (A.s j) - wallPrimitive 2 (A.s i) := by
  have ht := A.area_four hwall hij
  change (A.route i j hij.ne).P.moment - (wallPrimitive 2 (A.s j) - wallPrimitive 2 (A.s i)) = _ at ht
  rw [A.route_moment,h,Nat.cast_add,Nat.cast_one] at ht
  have hm (k : Fin 4) : (inArm A k).moment = -(A.arm k).P.moment :=
    (A.arm k).P.reverse_moment
  rw [hm,hm]
  linarith

private theorem area_span (hwall : R.WallContact) :
    (inArm A 0).moment - (inArm A 3).moment + A.bridgeMoment (A.branch 0) (A.branch 3) =
      3/2 + wallPrimitive 2 (A.s 3) - wallPrimitive 2 (A.s 0) := by
  have ht := A.area_four hwall (show (0 : Fin 4) < 3 by decide)
  change (A.route 0 3 (by decide)).P.moment - (wallPrimitive 2 (A.s 3) - wallPrimitive 2 (A.s 0)) = _ at ht
  rw [A.route_moment] at ht
  norm_num at ht
  have hm (k : Fin 4) : (inArm A k).moment = -(A.arm k).P.moment :=
    (A.arm k).P.reverse_moment
  rw [hm,hm]
  linarith

structure Bridge (i j : Fin 4) (L : ℝ) where
  P : Curve
  simple : InjOn P.f (Icc 0 1)
  start : P.start = (A.branch i).val
  finish : P.finish = (A.branch j).val
  rect : Box P.coords
  length : P.length = L
  moment : P.moment = A.bridgeMoment (A.branch i) (A.branch j)
  opposite : -P.moment = A.bridgeMoment (A.branch j) (A.branch i)

private theorem bridge_rect {x y : R.InteriorVertex} {c : R.Path}
    (B : R.ChainArm A.U (.inl x) (.inl y) c) : Box B.P.coords := by
  intro t ht
  have h : B.P.f t ∈ rectangle 2 := by
    rcases ht.1.eq_or_lt with h|h
    · subst t
      change B.P.start ∈ rectangle 2
      rw [B.start]
      exact interior_subset x.property.2
    rcases ht.2.eq_or_lt with h'|h'
    · subst t
      change B.P.finish ∈ rectangle 2
      rw [B.finish]
      exact interior_subset y.property.2
    exact interior_subset (B.inside ⟨t,⟨h,h'⟩,rfl⟩)
  exact ⟨h.2.2,⟨h.1,h.2.1⟩⟩

theorem choose_bridge {x y : R.InteriorVertex} {c : R.Path}
    (B : R.ChainArm A.U (.inl x) (.inl y) c)
    (hx' : ∀ i, A.branch i = x ∨ A.branch i = y) (hne : x ≠ y)
    (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment)
    {i j : Fin 4} (hij : A.branch i ≠ A.branch j) : Nonempty (Bridge A i j B.P.length) := by
  rcases hx' i with hi|hi <;> rcases hx' j with hj|hj
  · exact (hij (hi.trans hj.symm)).elim
  · exact ⟨⟨B.P,B.simple,hi.symm ▸ B.start,hj.symm ▸ B.finish,bridge_rect A B,rfl,
      by simp [hM,hi,hj,hne],by simp [hM,hi,hj,hne.symm]⟩⟩
  · exact ⟨⟨B.P.reverse,B.P.reverse_simple B.simple,hi.symm ▸ B.rev.start,hj.symm ▸ B.rev.finish,
      bridge_rect A B.rev,B.P.reverse_length,by simp [hM,hi,hj,hne.symm,Curve.reverse_moment],
      by simp [hM,hi,hj,hne,Curve.reverse_moment]⟩⟩
  · exact (hij (hi.trans hj.symm)).elim

private theorem bridge_ends {i j : Fin 4} {L : ℝ} (B : Bridge A i j L) :
    B.P.coords.z 0 = (A.branch i).val 0 ∧ B.P.coords.s 0 = (A.branch i).val 1 ∧
    B.P.coords.z 1 = (A.branch j).val 0 ∧ B.P.coords.s 1 = (A.branch j).val 1 :=
  ⟨congrArg (· 0) B.start,congrArg (· 1) B.start,congrArg (· 0) B.finish,congrArg (· 1) B.finish⟩

private theorem wall_bottom {i : Fin 4} (h : A.side i = bottom) :
    (inArm A i).s 0 = 0 ∧ wallPrimitive 2 (A.s i) = 0 := by
  rw [(arm_out A i).2]
  exact bottom_values (h ▸ A.on i)

private theorem wall_right {i : Fin 4} (h : A.side i = right) :
    (inArm A i).z 0 = 2 ∧ wallPrimitive 2 (A.s i) = 0 := by
  rw [(arm_out A i).1]
  exact right_values (h ▸ A.on i)

private theorem wall_top {i : Fin 4} (h : A.side i = top) :
    (inArm A i).s 0 = 1 ∧ wallPrimitive 2 (A.s i) = (inArm A i).z 0 - 2 := by
  rw [(arm_out A i).2,(arm_out A i).1]
  exact top_values (h ▸ A.on i)

private theorem wall_left {i : Fin 4} (h : A.side i = left) :
    (inArm A i).z 0 = 0 ∧ wallPrimitive 2 (A.s i) = -2 := by
  rw [(arm_out A i).1]
  exact left_values (h ▸ A.on i)

private theorem coord_length (P : Curve) : P.coords.length = P.length := rfl
private theorem coord_moment (P : Curve) : P.coords.moment = P.moment := rfl

private theorem perimeter {i j : Fin 4} (hwall : R.WallContact) (hij : i < j)
    (h : A.side i = A.side j) (hn : A.branch i ≠ A.branch j) :
    √π ≤ A.len i + A.len j + A.bridgeLength := by
  have h' := A.pair_same_wall hwall hij h
  rw [pair,ite_eq_right hn,show (2*π*(2/4)) = π by ring] at h'
  exact h'

private theorem corner {i j : Fin 4} (hwall : R.WallContact) (hij : i < j)
    (h : (A.side i).index + 1 = (A.side j).index) (he : A.branch i = A.branch j) :
    √(π/2) ≤ A.len i + A.len j := by
  have h' := A.pair_corner hwall hij h
  rw [A.pair_same he,show π*(2/4) = π/2 by ring] at h'
  exact h'

variable {x y : R.InteriorVertex} {c : R.Path}

/-- Bottom, right, top, top. -/
theorem mixed_BRTT (hwall : R.WallContact)
    (hside : A.side 0 = bottom ∧ A.side 1 = right ∧ A.side 2 = top ∧ A.side 3 = top)
    (hpair : A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2) (hn : A.branch 0 ≠ A.branch 1)
    (B : R.ChainArm A.U (.inl x) (.inl y) c) (hL : A.bridgeLength = B.P.length)
    (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment)
    (hx' : ∀ i, A.branch i = x ∨ A.branch i = y) (hne : x ≠ y) :
    wideLength < A.total R + B.P.length := by
  obtain ⟨K⟩ := choose_bridge A B hx' hne hM hn
  obtain ⟨h0,h0'⟩ := wall_bottom A hside.1
  obtain ⟨h1,h1'⟩ := wall_right A hside.2.1
  obtain ⟨h2,h2'⟩ := wall_top A hside.2.2.1
  obtain ⟨h3,h3'⟩ := wall_top A hside.2.2.2
  obtain ⟨kp,ks,kq,kt⟩ := bridge_ends A K
  have mA := area_span A hwall
  have mB := area_step A hwall (show (2 : Fin 4) < 3 by decide) (by decide)
  have mC := area_step A hwall (show (1 : Fin 4) < 2 by decide) (by decide)
  rw [h0',h3',← hpair.1,A.bridge_zero] at mA
  rw [h2',h3',← hpair.1,← hpair.2,← K.opposite] at mB
  rw [h1',h2',← hpair.2,A.bridge_zero] at mC
  have htop := perimeter A hwall (show (2 : Fin 4) < 3 by decide)
    (hside.2.2.1.trans hside.2.2.2.symm) (by rw [← hpair.1,← hpair.2]; exact hn.symm)
  have hcorner := corner A hwall (show (1 : Fin 4) < 2 by decide)
    (by rw [hside.2.1,hside.2.2.1]; rfl) hpair.2
  have h := mixed_raw (inArm A 0) (inArm A 1) (inArm A 2) (inArm A 3) K.P.coords
    (arm_box A _) (arm_box A _) (arm_box A _) (arm_box A _) K.rect h0 h1 h2 h3
    (by simp [arm_in,ks,kp,hpair.1])
    (by simp [arm_in,kt,kq,hpair.2]) (by linarith) (by rw [coord_moment]; linarith) (by linarith)
    (by simp only [arm_length,coord_length,K.length]; linarith)
    (by simp only [arm_length]; linarith)
  rw [A.len_sum_four]
  simp only [arm_length,coord_length,K.length] at h
  linarith


/-- Bottom, top, top, left. Reflect the horizontal coordinate. -/
theorem mixed_BTTL (hwall : R.WallContact)
    (hside : A.side 0 = bottom ∧ A.side 1 = top ∧ A.side 2 = top ∧ A.side 3 = left)
    (hpair : A.branch 0 = A.branch 1 ∧ A.branch 2 = A.branch 3) (hn : A.branch 0 ≠ A.branch 3)
    (B : R.ChainArm A.U (.inl x) (.inl y) c) (hL : A.bridgeLength = B.P.length)
    (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment)
    (hx' : ∀ i, A.branch i = x ∨ A.branch i = y) (hne : x ≠ y) :
    wideLength < A.total R + B.P.length := by
  obtain ⟨K⟩ := choose_bridge A B hx' hne hM hn
  obtain ⟨h0,h0'⟩ := wall_bottom A hside.1
  obtain ⟨h1,h1'⟩ := wall_top A hside.2.1
  obtain ⟨h2,h2'⟩ := wall_top A hside.2.2.1
  obtain ⟨h3,h3'⟩ := wall_left A hside.2.2.2
  obtain ⟨kp,ks,kq,kt⟩ := bridge_ends A K
  have mA := area_step A hwall (show (0 : Fin 4) < 1 by decide) (by decide)
  have mB := area_step A hwall (show (1 : Fin 4) < 2 by decide) (by decide)
  have mC := area_step A hwall (show (2 : Fin 4) < 3 by decide) (by decide)
  rw [h0',h1',← hpair.1,A.bridge_zero] at mA
  rw [h1',h2',← hpair.1,hpair.2,← K.moment] at mB
  rw [h2',h3',hpair.2,A.bridge_zero] at mC
  have htop := perimeter A hwall (show (1 : Fin 4) < 2 by decide)
    (hside.2.1.trans hside.2.2.1.symm) (by rw [← hpair.1,hpair.2]; exact hn)
  have hcorner := corner A hwall (show (2 : Fin 4) < 3 by decide)
    (by rw [hside.2.2.1,hside.2.2.2]; rfl) hpair.2
  have h := mixed_raw ((inArm A 0).flipZ 2) ((inArm A 3).flipZ 2)
    ((inArm A 2).flipZ 2) ((inArm A 1).flipZ 2) (K.P.coords.flipZ 2)
    (box_flipZ (arm_box A _)) (box_flipZ (arm_box A _)) (box_flipZ (arm_box A _))
    (box_flipZ (arm_box A _)) (box_flipZ K.rect) h0 (by simp [MixedPath.flipZ,h3]) h2 h1
    (by simp [MixedPath.flipZ,arm_in,ks,kp,hpair.1])
    (by simp [MixedPath.flipZ,arm_in,kt,kq,hpair.2])
    (by rw [MixedPath.flipZ_moment,MixedPath.flipZ_moment]; simp only [MixedPath.flipZ]; linarith)
    (by rw [MixedPath.flipZ_moment,MixedPath.flipZ_moment,MixedPath.flipZ_moment,coord_moment]; simp only [MixedPath.flipZ]; linarith)
    (by rw [MixedPath.flipZ_moment,MixedPath.flipZ_moment]; simp only [MixedPath.flipZ]; linarith)
    (by simp only [MixedPath.flipZ_length,arm_length,coord_length,K.length]; linarith)
    (by simp only [MixedPath.flipZ_length,arm_length]; linarith)
  rw [A.len_sum_four]
  simp only [MixedPath.flipZ_length,arm_length,coord_length,K.length] at h
  linarith

/-- Bottom, bottom, right, top. Reflect the vertical coordinate. -/
theorem mixed_BBRT (hwall : R.WallContact)
    (hside : A.side 0 = bottom ∧ A.side 1 = bottom ∧ A.side 2 = right ∧ A.side 3 = top)
    (hpair : A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2) (hn : A.branch 0 ≠ A.branch 1)
    (B : R.ChainArm A.U (.inl x) (.inl y) c) (hL : A.bridgeLength = B.P.length)
    (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment)
    (hx' : ∀ i, A.branch i = x ∨ A.branch i = y) (hne : x ≠ y) :
    wideLength < A.total R + B.P.length := by
  obtain ⟨K⟩ := choose_bridge A B hx' hne hM hn
  obtain ⟨h0,h0'⟩ := wall_bottom A hside.1
  obtain ⟨h1,h1'⟩ := wall_bottom A hside.2.1
  obtain ⟨h2,h2'⟩ := wall_right A hside.2.2.1
  obtain ⟨h3,h3'⟩ := wall_top A hside.2.2.2
  obtain ⟨kp,ks,kq,kt⟩ := bridge_ends A K
  have mA := area_span A hwall
  have mB := area_step A hwall (show (0 : Fin 4) < 1 by decide) (by decide)
  have mC := area_step A hwall (show (1 : Fin 4) < 2 by decide) (by decide)
  rw [h0',h3',← hpair.1,A.bridge_zero] at mA
  rw [h0',h1',← K.moment] at mB
  rw [h1',h2',← hpair.2,A.bridge_zero] at mC
  have htop := perimeter A hwall (show (0 : Fin 4) < 1 by decide)
    (hside.1.trans hside.2.1.symm) hn
  have hcorner := corner A hwall (show (1 : Fin 4) < 2 by decide)
    (by rw [hside.2.1,hside.2.2.1]; rfl) hpair.2
  have h := mixed_raw ((inArm A 3).flipS 1) ((inArm A 2).flipS 1)
    ((inArm A 1).flipS 1) ((inArm A 0).flipS 1) (K.P.coords.flipS 1)
    (box_flipS (arm_box A _)) (box_flipS (arm_box A _)) (box_flipS (arm_box A _))
    (box_flipS (arm_box A _)) (box_flipS K.rect) (by simp [MixedPath.flipS,h3]) h2
    (by simp [MixedPath.flipS,h1]) (by simp [MixedPath.flipS,h0])
    (by simp [MixedPath.flipS,arm_in,ks,kp,hpair.1])
    (by simp [MixedPath.flipS,arm_in,kt,kq,hpair.2])
    (by rw [MixedPath.flipS_moment,MixedPath.flipS_moment]; simp only [MixedPath.flipS,arm_in,hpair.1]; linarith)
    (by rw [MixedPath.flipS_moment,MixedPath.flipS_moment,MixedPath.flipS_moment,coord_moment]; simp only [MixedPath.flipS,arm_in,kp,kq]; linarith)
    (by rw [MixedPath.flipS_moment,MixedPath.flipS_moment]; simp only [MixedPath.flipS,arm_in,hpair.2,h2]; linarith)
    (by simp only [MixedPath.flipS_length,arm_length,coord_length,K.length]; linarith)
    (by simp only [MixedPath.flipS_length,arm_length]; linarith)
  rw [A.len_sum_four]
  simp only [MixedPath.flipS_length,arm_length,coord_length,K.length] at h
  linarith


/-- Bottom, bottom, top, left. Reflect both coordinates. -/
theorem mixed_BBTL (hwall : R.WallContact)
    (hside : A.side 0 = bottom ∧ A.side 1 = bottom ∧ A.side 2 = top ∧ A.side 3 = left)
    (hpair : A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2) (hn : A.branch 0 ≠ A.branch 1)
    (B : R.ChainArm A.U (.inl x) (.inl y) c) (hL : A.bridgeLength = B.P.length)
    (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment)
    (hx' : ∀ i, A.branch i = x ∨ A.branch i = y) (hne : x ≠ y) :
    wideLength < A.total R + B.P.length := by
  obtain ⟨K⟩ := choose_bridge A B hx' hne hM hn.symm
  obtain ⟨h0,h0'⟩ := wall_bottom A hside.1
  obtain ⟨h1,h1'⟩ := wall_bottom A hside.2.1
  obtain ⟨h2,h2'⟩ := wall_top A hside.2.2.1
  obtain ⟨h3,h3'⟩ := wall_left A hside.2.2.2
  obtain ⟨kp,ks,kq,kt⟩ := bridge_ends A K
  have mA := area_step A hwall (show (1 : Fin 4) < 2 by decide) (by decide)
  have mB := area_step A hwall (show (0 : Fin 4) < 1 by decide) (by decide)
  have mC := area_span A hwall
  rw [h1',h2',← hpair.2,A.bridge_zero] at mA
  rw [h0',h1',← K.opposite] at mB
  rw [h0',h3',← hpair.1,A.bridge_zero] at mC
  have htop := perimeter A hwall (show (0 : Fin 4) < 1 by decide)
    (hside.1.trans hside.2.1.symm) hn
  have hcorner := A.across hwall (show (0 : Fin 4) < 3 by decide) hside.1 hside.2.2.2
  rw [A.pair_same hpair.1,show π*(2/4) = π/2 by ring] at hcorner
  have h := mixed_raw (((inArm A 2).flipS 1).flipZ 2) (((inArm A 3).flipS 1).flipZ 2)
    (((inArm A 0).flipS 1).flipZ 2) (((inArm A 1).flipS 1).flipZ 2) ((K.P.coords.flipS 1).flipZ 2)
    (box_flipZ (box_flipS (arm_box A _))) (box_flipZ (box_flipS (arm_box A _)))
    (box_flipZ (box_flipS (arm_box A _))) (box_flipZ (box_flipS (arm_box A _)))
    (box_flipZ (box_flipS K.rect)) (by simp [MixedPath.flipS,MixedPath.flipZ,h2])
    (by simp [MixedPath.flipS,MixedPath.flipZ,h3]) (by simp [MixedPath.flipS,MixedPath.flipZ,h0])
    (by simp [MixedPath.flipS,MixedPath.flipZ,h1])
    (by simp [MixedPath.flipS,MixedPath.flipZ,arm_in,ks,kp,hpair.2])
    (by simp [MixedPath.flipS,MixedPath.flipZ,arm_in,kt,kq,hpair.1])
    (by
      simp only [MixedPath.flipZ_moment,MixedPath.flipS_moment]
      simp only [MixedPath.flipZ,MixedPath.flipS,arm_in,hpair.2]
      linarith)
    (by
      simp only [MixedPath.flipZ_moment,MixedPath.flipS_moment,coord_moment]
      simp only [MixedPath.flipZ,MixedPath.flipS,arm_in,kp,kq]
      linarith)
    (by
      simp only [MixedPath.flipZ_moment,MixedPath.flipS_moment]
      simp only [MixedPath.flipZ,MixedPath.flipS,arm_in,hpair.1,h3]
      linarith)
    (by simp only [MixedPath.flipZ_length,MixedPath.flipS_length,arm_length,coord_length,K.length]; linarith)
    (by simp only [MixedPath.flipZ_length,MixedPath.flipS_length,arm_length]; linarith)
  rw [A.len_sum_four]
  simp only [MixedPath.flipZ_length,MixedPath.flipS_length,arm_length,coord_length,K.length] at h
  linarith


/-- Two leaves on each horizontal wall, paired across the ends. -/
theorem end_BBTT (hwall : R.WallContact)
    (hside : A.side 0 = bottom ∧ A.side 1 = bottom ∧ A.side 2 = top ∧ A.side 3 = top)
    (hpair : A.branch 0 = A.branch 3 ∧ A.branch 1 = A.branch 2) (hn : A.branch 0 ≠ A.branch 1)
    (B : R.ChainArm A.U (.inl x) (.inl y) c) (hL : A.bridgeLength = B.P.length)
    (hM : ∀ u v, A.bridgeMoment u v = if u = v then 0 else if u = x then B.P.moment else -B.P.moment)
    (hx' : ∀ i, A.branch i = x ∨ A.branch i = y) (hne : x ≠ y) :
    wideLength ≤ A.total R + B.P.length := by
  obtain ⟨K⟩ := choose_bridge A B hx' hne hM hn
  obtain ⟨h0,h0'⟩ := wall_bottom A hside.1
  obtain ⟨h1,h1'⟩ := wall_bottom A hside.2.1
  obtain ⟨h2,h2'⟩ := wall_top A hside.2.2.1
  obtain ⟨h3,h3'⟩ := wall_top A hside.2.2.2
  have mB := area_step A hwall (show (0 : Fin 4) < 1 by decide) (by decide)
  have mT := area_step A hwall (show (2 : Fin 4) < 3 by decide) (by decide)
  rw [h0',h1',← K.moment] at mB
  rw [h2',h3',← hpair.1,← hpair.2,← K.opposite] at mT
  have hbottom := perimeter A hwall (show (0 : Fin 4) < 1 by decide)
    (hside.1.trans hside.2.1.symm) hn
  have htop := perimeter A hwall (show (2 : Fin 4) < 3 by decide)
    (hside.2.2.1.trans hside.2.2.2.symm) (by rw [← hpair.1,← hpair.2]; exact hn.symm)
  let p := (A.branch 0).val
  let q := (A.branch 1).val
  have hpoint (z : Plane) : z = Wide.point (z 0) (z 1) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  obtain ⟨X,Z,hX,hZ,hX₀,hX₁,hZ₀,hZ₁,hunit,hm⟩ := K.P.connector K.simple
    (K.start.trans (hpoint p)) (K.finish.trans (hpoint q))
  let g : EndPaths := {
    B₁ := inArm A 0
    B₂ := (inArm A 1).flipZ 2
    T₁ := (inArm A 3).flipS 1
    T₂ := ((inArm A 2).flipS 1).flipZ 2
    h₁ := p 1
    h₂ := q 1
    d := q 0 - p 0
    c := K.P.length
    X := X
    Z := Z
    b₁_start := h0
    b₂_start := h1
    t₁_start := sub_eq_zero.mpr h3.symm
    t₂_start := sub_eq_zero.mpr h2.symm
    b₁_end := (arm_in A 0).2
    b₂_end := (arm_in A 1).2
    t₁_end := by simp [MixedPath.flipS,arm_in,p,hpair.1]
    t₂_end := by simp [MixedPath.flipZ,MixedPath.flipS,arm_in,q,hpair.2]
    b₁_range := fun t ht => (arm_box A _ t ht).1
    b₂_range := fun t ht => (arm_box A _ t ht).1
    t₁_range := fun t ht => (box_flipS (arm_box A _) t ht).1
    t₂_range := fun t ht => (box_flipS (arm_box A _) t ht).1
    bottom_perim := by
      simp only [MixedPath.flipZ_length,arm_length,K.length]
      linarith
    top_perim := by
      simp only [MixedPath.flipZ_length,MixedPath.flipS_length,arm_length,K.length]
      linarith
    hc := K.P.length_nonneg
    hX := hX
    hZ := hZ
    x_start := hX₀
    x_end := by rw [hX₁,show (q 1 - p 1)^2 = (p 1 - q 1)^2 by ring]
    z_start := hZ₀
    z_end := hZ₁
    unit_speed := hunit
    bottom_area := by
      rw [MixedPath.flipZ_moment]
      dsimp [p,q] at *
      linear_combination mB - hm
    top_area := by
      rw [MixedPath.flipZ_moment,MixedPath.flipS_moment,MixedPath.flipS_moment]
      simp only [arm_in,← hpair.1,← hpair.2]
      dsimp [p,q] at *
      linear_combination mT + hm }
  have h := g.lower
  dsimp [EndPaths.length,g] at h
  simp only [MixedPath.flipZ_length,MixedPath.flipS_length,arm_length,K.length] at h
  rw [A.len_sum_four]
  linarith

end
end Ritangle2020.ReducedGraph.OrderedArms
