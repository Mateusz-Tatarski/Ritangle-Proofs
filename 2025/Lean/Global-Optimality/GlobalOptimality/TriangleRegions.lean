import GlobalOptimality.SupportTurns

/-! # Physical triangle regions

The open and closed triangles have the same area. The open region is
the intersection of the three strict left half planes, and its closure
contains all three vertices.
-/

namespace GlobalOptimality.SupportedPacking
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def poly (x y z : ℂ) : Set ℂ :=
  {a | 0 ≤ turn x y a ∧ 0 ≤ turn y z a ∧ 0 ≤ turn z x a}

def inner (x y z : ℂ) : Set ℂ :=
  {a | 0 < turn x y a ∧ 0 < turn y z a ∧ 0 < turn z x a}

theorem turn_cont (x y : ℂ) : Continuous (turn x y) := by unfold turn det; fun_prop

theorem poly_closed (x y z : ℂ) : IsClosed (poly x y z) :=
  (isClosed_le continuous_const (turn_cont x y)).inter
    ((isClosed_le continuous_const (turn_cont y z)).inter (isClosed_le continuous_const (turn_cont z x)))

theorem inner_open (x y z : ℂ) : IsOpen (inner x y z) :=
  (isOpen_lt (continuous_const (y := 0)) (turn_cont x y)).inter
    ((isOpen_lt (continuous_const (y := 0)) (turn_cont y z)).inter (isOpen_lt (continuous_const (y := 0)) (turn_cont z x)))

theorem inner_subset_poly (x y z : ℂ) : inner x y z ⊆ poly x y z :=
  fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem inner_cycle (x y z : ℂ) : inner x y z = inner y z x := by
  ext
  simp only [inner,mem_ofPred_eq]
  tauto

theorem poly_cycle (x y z : ℂ) : poly x y z = poly y z x := by
  ext
  simp only [poly,mem_ofPred_eq]
  tauto

theorem poly_shift (x y z g : ℂ) :
    poly (g+x) (g+y) (g+z) = (fun w => g+w) '' poly x y z := by
  ext a
  constructor
  · intro ha
    refine ⟨a-g,?_,add_sub_cancel g a⟩
    rw [← show g+(a-g) = a by rw [add_sub_cancel]] at ha
    simpa only [poly,mem_ofPred_eq,turn_translate] using ha
  · rintro ⟨a,ha,rfl⟩
    simpa only [poly,mem_ofPred_eq,turn_translate] using ha

theorem inner_shift (x y z g : ℂ) :
    inner (g+x) (g+y) (g+z) = (fun w => g+w) '' inner x y z := by
  ext a
  constructor
  · intro ha
    refine ⟨a-g,?_,add_sub_cancel g a⟩
    rw [← show g+(a-g) = a by rw [add_sub_cancel]] at ha
    simpa only [inner,mem_ofPred_eq,turn_translate] using ha
  · rintro ⟨a,ha,rfl⟩
    simpa only [inner,mem_ofPred_eq,turn_translate] using ha

theorem turn_linear (x y z w : ℂ) (t u : ℝ) (htu : t+u=1) :
    turn x y (t • z + u • w) = t * turn x y z + u * turn x y w := by
  simp [turn,det]
  linear_combination (-x.re*y.im+x.im*y.re)*htu

theorem inner_convex (x y z : ℂ) : Convex ℝ (inner x y z) := by
  intro a ha b hb t u ht hu htu
  have h {c d : ℂ} (h₁ : 0 < turn c d a) (h₂ : 0 < turn c d b) :
      0 < turn c d (t • a + u • b) := by
    rw [turn_linear _ _ _ _ _ _ htu]
    rcases ht.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht h₁.le) (mul_pos (by linarith) h₂)
    · exact add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg hu h₂.le)
  exact ⟨h ha.1 hb.1,h ha.2.1 hb.2.1,h ha.2.2 hb.2.2⟩

theorem poly_contains {x y z : ℂ} (h : 0 < turn x y z) : x ∈ poly x y z := by
  have h' := h.le
  rw [turn_cyclic] at h'
  exact ⟨by simp [turn,det],h',by simp [turn,det,mul_comm]⟩

theorem inner_point {x y z : ℂ} (h : 0 < turn x y z) :
    (inner x y z).Nonempty := by
  refine ⟨(1/3:ℝ) • (x+y+z),?_⟩
  have h₁ (a b c : ℂ) : turn a b ((1/3:ℝ) • (a+b+c)) = turn a b c / 3 := by
    simp [turn,det]
    ring
  refine ⟨by rw [h₁];positivity,?_,?_⟩
  · rw [show x+y+z = y+z+x by abel,h₁,← turn_cyclic x y z]
    positivity
  · rw [show x+y+z = z+x+y by abel,h₁,← turn_cyclic y z x,← turn_cyclic x y z]
    positivity

theorem poly_closure {x y z : ℂ} (h : 0 < turn x y z) :
    closure (inner x y z) = poly x y z := by
  apply Subset.antisymm (closure_minimal (inner_subset_poly x y z) (poly_closed x y z))
  intro a ha
  obtain ⟨b,hb⟩ := inner_point h
  let f := fun t : ℝ => (1-t) • a + t • b
  have hc : Continuous f := by unfold f; fun_prop
  have hs : Ioo (0:ℝ) 1 ⊆ f ⁻¹' inner x y z := by
    intro t ht
    have hpos {u v : ℂ} (h₁ : 0 ≤ turn u v a) (h₂ : 0 < turn u v b) :
        0 < turn u v (f t) := by
      unfold f
      rw [turn_linear _ _ _ _ _ _ (by ring)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) h₁) (mul_pos ht.1 h₂)
    exact ⟨hpos ha.1 hb.1,hpos ha.2.1 hb.2.1,hpos ha.2.2 hb.2.2⟩
  have he := closure_minimal (hs.trans (preimage_mono subset_closure))
    (isClosed_closure.preimage hc)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at he
  have hl : f 0 ∈ closure (inner x y z) := he ⟨le_rfl,zero_le_one⟩
  simpa [f] using hl

theorem poly_hull {x y z : ℂ} (h : 0 < turn x y z) :
    poly x y z ⊆ convexHull ℝ ({x,y,z} : Set ℂ) := by
  intro a ha
  let D := turn x y z
  let s := turn y z a / D
  let t := turn z x a / D
  let u := turn x y a / D
  have hs : 0 ≤ s := div_nonneg ha.2.1 h.le
  have ht : 0 ≤ t := div_nonneg ha.2.2 h.le
  have hu : 0 ≤ u := div_nonneg ha.1 h.le
  have he : s+t+u = 1 := by
    unfold s t u
    rw [← add_div,← add_div,div_eq_one_iff_eq h.ne']
    simp only [turn,det,Complex.sub_re,Complex.sub_im]
    ring
  have hcomb : a = s • x + t • y + u • z := by
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
      unfold s t u D
      field_simp [h.ne']
      simp only [turn,det,Complex.sub_re,Complex.sub_im]
      ring
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
      unfold s t u D
      field_simp [h.ne']
      simp only [turn,det,Complex.sub_re,Complex.sub_im]
      ring
  let C := convexHull ℝ ({x,y,z} : Set ℂ)
  have hc : Convex ℝ C := convex_convexHull _ _
  have hx : x ∈ C := subset_convexHull _ _ (by simp)
  have hy : y ∈ C := subset_convexHull _ _ (by simp)
  have hz : z ∈ C := subset_convexHull _ _ (by simp)
  rw [hcomb]
  by_cases h₁ : s+t = 0
  · rw [show s = 0 by linarith,show t = 0 by linarith,show u = 1 by linarith]
    simpa using hz
  have hp : 0 < s+t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm h₁)
  have hxy := hc hx hy (div_nonneg hs hp.le) (div_nonneg ht hp.le)
    (show s/(s+t) + t/(s+t) = 1 by rw [← add_div,div_self h₁])
  have hxyz := hc hxy hz hp.le hu he
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h₁,mul_div_cancel₀ _ h₁] at hxyz
  exact hxyz

theorem poly_ball {x y z : ℂ} (h : 0 < turn x y z) {p : ℂ} {r : ℝ}
    (hx : x ∈ Metric.closedBall p r) (hy : y ∈ Metric.closedBall p r)
    (hz : z ∈ Metric.closedBall p r) :
    poly x y z ⊆ Metric.closedBall p r := by
  apply (poly_hull h).trans
  apply convexHull_min _ (convex_closedBall _ _)
  intro a ha
  rcases ha with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

theorem inner_ne_vertex {x y z : ℂ} : x ∉ inner x y z := by
  intro h
  have hh := h.1
  exact hh.not_ge (by simp [turn,det])


theorem side_zero {x y z a : ℂ} (h : 0 < turn x y z)
    (ha : a ∈ poly x y z) (hx : a ≠ x) (hy : a ≠ y) (h₀ : turn x y a = 0) :
    0 < turn y z a ∧ 0 < turn z x a := by
  have hxy : x ≠ y := by intro he; rw [he] at h; simp [turn,det] at h
  obtain ⟨t,rfl⟩ := turn_zero_line hxy h₀
  have he : x + t • (y-x) = (1-t) • x + t • y := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  have h₁ : turn y z (x + t • (y-x)) = (1-t)*turn x y z := by
    rw [he,turn_linear _ _ _ _ _ _ (by ring),← turn_cyclic x y z]
    simp [turn,det,mul_comm]
  have h₂ : turn z x (x + t • (y-x)) = t*turn x y z := by
    rw [he,turn_linear _ _ _ _ _ _ (by ring),← turn_cyclic y z x,← turn_cyclic x y z]
    simp [turn,det,mul_comm]
  have h₃ := ha.2.1
  have h₄ := ha.2.2
  rw [h₁] at h₃
  rw [h₂] at h₄
  have ht : t ≠ 0 := by intro he; apply hx; simp [he]
  have ht' : t ≠ 1 := by intro he; apply hy; simp [he]
  exact ⟨lt_of_le_of_ne ha.2.1 (fun he => (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ht')) h.ne')
    (h₁.symm.trans he.symm)),lt_of_le_of_ne ha.2.2
    (fun he => (mul_ne_zero ht h.ne') (h₂.symm.trans he.symm))⟩

theorem double_side {x y z w a : ℂ} (h : 0 < turn x y z)
    (h' : 0 < turn y x w) (ha : a ∈ poly x y z) (hx : a ≠ x) (hy : a ≠ y)
    (h₀ : turn x y a = 0) : a ∈ interior (poly x y z ∪ poly y x w) := by
  have h₁ := side_zero h ha hx hy h₀
  have h₂ : a ∈ poly y x w := by
    obtain ⟨t,ht⟩ := turn_zero_line (by intro he; rw [he] at h; simp [turn,det] at h) h₀
    have ht₀ : 0 ≤ t := by
      have hh := ha.2.2
      rw [ht, show x + t • (y-x) = (1-t) • x + t • y by
        rw [smul_sub,sub_smul,one_smul]; abel,turn_linear _ _ _ _ _ _ (by ring),
        ← turn_cyclic y z x,← turn_cyclic x y z] at hh
      rw [show turn z x x = 0 by simp [turn,det,mul_comm],mul_zero,zero_add] at hh
      exact nonneg_of_mul_nonneg_left hh h
    have ht₁ : 0 ≤ 1-t := by
      have hh := ha.2.1
      rw [ht, show x + t • (y-x) = (1-t) • x + t • y by
        rw [smul_sub,sub_smul,one_smul]; abel,turn_linear _ _ _ _ _ _ (by ring),
        ← turn_cyclic x y z] at hh
      rw [show turn y z y = 0 by simp [turn,det],mul_zero,add_zero] at hh
      exact nonneg_of_mul_nonneg_left hh h
    have he : a = (1-t) • x + t • y := by
      rw [ht,smul_sub,sub_smul,one_smul]
      abel
    refine ⟨?_,?_,?_⟩
    · rw [turn_cyclic,turn_swap,h₀,neg_zero]
    · rw [he,turn_linear _ _ _ _ _ _ (by ring),← turn_cyclic y x w]
      simpa [turn,det,mul_comm] using mul_nonneg ht₀ h'.le
    · rw [he,turn_linear _ _ _ _ _ _ (by ring),← turn_cyclic x w y,← turn_cyclic y x w]
      simpa [turn,det,mul_comm] using mul_nonneg ht₁ h'.le
  have h₃ := side_zero h' h₂ hy hx (by rw [turn_cyclic,turn_swap,h₀,neg_zero])
  let U := {u | 0 < turn y z u ∧ 0 < turn z x u ∧ 0 < turn x w u ∧ 0 < turn w y u}
  have ho : IsOpen U := (isOpen_lt (continuous_const (y := 0)) (turn_cont y z)).inter
    ((isOpen_lt (continuous_const (y := 0)) (turn_cont z x)).inter
      ((isOpen_lt (continuous_const (y := 0)) (turn_cont x w)).inter
        (isOpen_lt (continuous_const (y := 0)) (turn_cont w y))))
  apply interior_maximal _ ho ⟨h₁.1,h₁.2,h₃.1,h₃.2⟩
  intro u hu
  rcases le_total 0 (turn x y u) with h|h
  · exact Or.inl ⟨h,hu.1.le,hu.2.1.le⟩
  · exact Or.inr ⟨by rw [turn_cyclic,turn_swap];linarith,hu.2.2.1.le,hu.2.2.2.le⟩

theorem triangle_frame {x y z : ℂ} (h : 0 < turn x y z) :
    ∃ e : ℂ, x ≠ e ∧
      let f := normalFrame x e
      let d := (f y).re
      0 < d ∧ (f z).re = d ∧ d * ((f z).im - (f y).im) = turn x y z := by
  let u := -Complex.I * (z-y)
  let e := x+u
  have hne : y ≠ z := by intro he; rw [he] at h; simp [turn,det,mul_comm] at h
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (mul_ne_zero (by simp) (sub_ne_zero.mpr hne.symm))
  have hxe : x ≠ e := fun he => (norm_pos_iff.mp hu) (add_left_cancel (he.symm.trans (add_zero _).symm))
  let f := normalFrame x e
  have hrot : normalRotation x e = point (u.re/‖u‖) (-u.im/‖u‖) := by
    rw [normalRotation,dist_comm,dist_eq_norm,show e-x = u by unfold e;rw [add_sub_cancel_left]]
    simp [e]
  have h₁ : (f y).re = turn x y z / ‖u‖ := by
    unfold f normalFrame
    rw [hrot]
    simp only [Complex.mul_re,point,Complex.sub_re,Complex.sub_im]
    unfold u
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      turn,det,Complex.sub_re,Complex.sub_im]
    ring
  have h₂ : (f z).re = (f y).re := by
    unfold f normalFrame
    rw [hrot]
    simp only [Complex.mul_re,point,Complex.sub_re,Complex.sub_im]
    unfold u
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.sub_re,Complex.sub_im]
    ring
  have h₃ : (f z).im - (f y).im = ‖u‖ := by
    have hsq := planeDot_norm_sq u
    unfold f normalFrame
    rw [hrot]
    simp only [Complex.mul_im,point,Complex.sub_re,Complex.sub_im]
    field_simp
    unfold u at hsq ⊢
    simp only [planeDot,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.sub_re,Complex.sub_im] at hsq ⊢
    linarith
  refine ⟨e,hxe,by rw [h₁];exact div_pos h hu,h₂,?_⟩
  rw [h₁,h₃,div_mul_cancel₀ _ hu.ne']

theorem frame_turn {c e : ℂ} (hne : c ≠ e) (a b d : ℂ) :
    turn (normalFrame c e a) (normalFrame c e b) (normalFrame c e d) = turn a b d := by
  have h := planeDot_norm_sq (normalRotation c e)
  rw [normalRotation_norm hne,one_pow] at h
  simp only [turn,det,normalFrame,planeDot,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im] at h ⊢
  linear_combination ((b.re-a.re)*(d.im-a.im) - (b.im-a.im)*(d.re-a.re)) * h

theorem inner_volume {x y z : ℂ} (h : 0 < turn x y z) :
    volume (inner x y z) = ENNReal.ofReal (turn x y z / 2) := by
  obtain ⟨e,hxe,hd,hz,ht⟩ := triangle_frame h
  let f := normalFrame x e
  let d := (f y).re
  let l := (f y).im / d
  let r := (f z).im / d
  have hpos : 0 < d := hd
  have hy : (f y).im = d*l := (mul_div_cancel₀ _ hpos.ne').symm
  have hz' : (f z).im = d*r := (mul_div_cancel₀ _ hpos.ne').symm
  have hr : l < r := by
    have hm : 0 < d * ((f z).im - (f y).im) := ht.symm ▸ h
    exact div_lt_div_of_pos_right (sub_pos.mp (pos_of_mul_pos_right hm hpos.le)) hpos
  let T := physicalSideTriangle x e d l r
  have ht' (u : ℂ) : u ∈ inner x y z ↔
      0 < (f u).re ∧ (f u).re < d ∧ (f u).re*l < (f u).im ∧ (f u).im < (f u).re*r := by
    have hf : normalFrame x e x = 0 := normalFrame_center _ _
    have h₁ : turn x y u = d * ((f u).im - (f u).re*l) := by
      rw [← frame_turn hxe, hf]
      simp only [turn,det,sub_zero]
      rw [hy]
      ring
    have h₂ : turn y z u = (d-(f u).re)*((f z).im - (f y).im) := by
      rw [← frame_turn hxe]
      simp only [turn,det,Complex.sub_re,Complex.sub_im]
      rw [hz]
      ring
    have h₃ : turn z x u = d * ((f u).re*r - (f u).im) := by
      rw [← frame_turn hxe, hf]
      simp only [turn,det,Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im]
      rw [hz,hz']
      ring
    have hm : 0 < (f z).im - (f y).im :=
      pos_of_mul_pos_right (show 0 < d * ((f z).im - (f y).im) by rw [ht];exact h) hpos.le
    change 0 < turn x y u ∧ 0 < turn y z u ∧ 0 < turn z x u ↔ _
    rw [h₁,h₂,h₃,mul_pos_iff_of_pos_left hpos,mul_pos_iff_of_pos_right hm,
      mul_pos_iff_of_pos_left hpos,sub_pos,sub_pos,sub_pos]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨?_,h₂,h₁,h₃⟩
      exact pos_of_mul_pos_left (sub_pos.mpr (h₁.trans h₃) |>.trans_eq
        (show (f u).re*r - (f u).re*l = (f u).re*(r-l) by ring)) (sub_pos.mpr hr).le
    · exact fun h => ⟨h.2.2.1,h.2.1,h.2.2.2⟩
  have hsub : inner x y z ⊆ T := fun u hu =>
    let h' := (ht' u).mp hu
    ⟨⟨h'.1,h'.2.1.le⟩,h'.2.2⟩
  have hnull : volume (T \ inner x y z) = 0 := by
    apply measure_mono_null _ (through_line_null y z)
    intro u hu
    have h₁ : (f u).re = d := le_antisymm hu.1.1.2
      (le_of_not_gt fun he => hu.2 ((ht' u).mpr ⟨hu.1.1.1,he,hu.1.2⟩))
    have hne : y ≠ z := by intro he; rw [he] at h; simp [turn,det,mul_comm] at h
    have hzero : turn y z u = 0 := by
      rw [← frame_turn hxe]
      simp only [turn,det,Complex.sub_re,Complex.sub_im]
      rw [hz,h₁]
      ring
    obtain ⟨t,ht⟩ := turn_zero_line hne hzero
    exact ⟨t,ht⟩
  have hvol := physicalSideTriangle_volume hxe hpos.le hr.le
  have hvol' : volume (inner x y z) = volume T := by
    classical
    apply le_antisymm (measure_mono hsub)
    apply (measure_mono (show T ⊆ (T \ inner x y z) ∪ inner x y z from
      fun a ha => if h : a ∈ inner x y z then Or.inr h else Or.inl ⟨ha,h⟩)).trans
    exact (measure_union_le _ _).trans (by rw [hnull,zero_add])
  rw [hvol',hvol]
  congr 1
  rw [← ht]
  change d^2*(r-l)/2 = d*((f z).im - (f y).im)/2
  rw [hz',hy]
  ring

variable {A : Arrangement} {ι : Type} (P : SupportedPacking A ι)

abbrev Lifted := P.Face × Period

def vertexAt (f : P.Lifted) (i : Fin 3) := shift f.2 (f.1.corner i)

def positionAt (f : P.Lifted) (i : Fin 3) := P.position (P.vertexAt f i)

def region (f : P.Lifted) :=
  inner (P.positionAt f 0) (P.positionAt f 1) (P.positionAt f 2)

def closedRegion (f : P.Lifted) :=
  poly (P.positionAt f 0) (P.positionAt f 1) (P.positionAt f 2)

theorem positiveAt (f : P.Lifted) (i : Fin 3) :
    0 < turn (P.positionAt f i) (P.positionAt f (i+1)) (P.positionAt f (i+2)) := by
  simp only [positionAt,vertexAt,position_shift,turn_translate]
  exact f.1.positive i

theorem region_cycle (f : P.Lifted) (i : Fin 3) :
    P.region f = inner (P.positionAt f i) (P.positionAt f (i+1)) (P.positionAt f (i+2)) := by
  fin_cases i
  · rfl
  · exact inner_cycle _ _ _
  · exact (inner_cycle _ _ _).trans (inner_cycle _ _ _)

theorem closedRegion_cycle (f : P.Lifted) (i : Fin 3) :
    P.closedRegion f = poly (P.positionAt f i) (P.positionAt f (i+1)) (P.positionAt f (i+2)) := by
  fin_cases i
  · rfl
  · exact poly_cycle _ _ _
  · exact (poly_cycle _ _ _).trans (poly_cycle _ _ _)

theorem region_closure (f : P.Lifted) : closure (P.region f) = P.closedRegion f :=
  poly_closure (P.positiveAt f 0)

theorem region_open (f : P.Lifted) : IsOpen (P.region f) := inner_open _ _ _

theorem region_convex (f : P.Lifted) : Convex ℝ (P.region f) := inner_convex _ _ _

theorem closedRegion_closed (f : P.Lifted) : IsClosed (P.closedRegion f) := poly_closed _ _ _

theorem region_subset (f : P.Lifted) : P.region f ⊆ P.closedRegion f := inner_subset_poly _ _ _

theorem vertex_in (f : P.Lifted) (i : Fin 3) : P.positionAt f i ∈ P.closedRegion f := by
  rw [P.closedRegion_cycle f i]
  exact poly_contains (P.positiveAt f i)

theorem not_vertex_in (f : P.Lifted) (i : Fin 3) : P.positionAt f i ∉ P.region f := by
  rw [P.region_cycle f i]
  exact inner_ne_vertex

theorem lifted_support (f : P.Lifted) :
    ∃ z r, P.Support z r ∧ ∀ i, P.tangent z r (P.vertexAt f i) := by
  obtain ⟨hs,ht⟩ := f.1.support
  refine ⟨A.periodTranslation f.2 + f.1.centre,P.clearance (f.1.corner 0) f.1.centre,
    ⟨hs.toLocalSupport,?_⟩,?_⟩
  · intro d
    obtain ⟨a,rfl⟩ : ∃ a, shift f.2 a = d := ⟨shift (-f.2) d,by simp [shift_shift,shift_zero]⟩
    rw [P.position_shift,dist_add_left]
    exact hs.empty a
  · intro i
    rw [tangent,vertexAt,P.position_shift,dist_add_left]
    exact ht i

theorem no_foreign (f : P.Lifted) {a : Address ι} (ha : P.position a ∈ P.closedRegion f) :
    ∃ i, P.vertexAt f i = a := by
  obtain ⟨z,r,hs,ht⟩ := P.lifted_support f
  by_contra hn
  have hne : a ∉ range (P.vertexAt f) := by rintro ⟨i,hi⟩;exact hn ⟨i,hi⟩
  have hc : P.position a ∈ convexHull ℝ (P.position '' range (P.vertexAt f)) := by
    have hsub : ({P.positionAt f 0,P.positionAt f 1,P.positionAt f 2} : Set ℂ) ⊆
        P.position '' range (P.vertexAt f) := by
      intro x hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨_,⟨0,rfl⟩,rfl⟩
      · exact ⟨_,⟨1,rfl⟩,rfl⟩
      · exact ⟨_,⟨2,rfl⟩,rfl⟩
    exact convexHull_mono hsub (poly_hull (P.positiveAt f 0) ha)
  have he := P.support_foreign hs hne (by rintro _ ⟨i,rfl⟩;exact ht i) hc
  exact (P.size_pos a).not_ge (he.le.trans (dist_self _).le)

theorem no_centre (f : P.Lifted) (a : Address ι) : P.position a ∉ P.region f := by
  intro h
  obtain ⟨i,hi⟩ := P.no_foreign f (P.region_subset f h)
  exact P.not_vertex_in f i (by rw [positionAt,hi]; exact h)

theorem ray_in_sector {x y z a : ℂ} (h : 0 < turn x y z) (ha : a ∈ inner x y z) :
    Complex.arg ((a-x)/(y-x)) ∈ Set.Ioo 0 (Complex.arg ((z-x)/(y-x))) := by
  have hxy : y-x ≠ 0 := by
    intro he
    have h₁ := ha.1
    unfold turn at h₁
    rw [he] at h₁
    simp [det] at h₁
  have hxa : a-x ≠ 0 := by
    intro he
    have h₁ := ha.1
    unfold turn at h₁
    rw [he] at h₁
    simp [det] at h₁
  have hxz : z-x ≠ 0 := by
    intro he
    unfold turn at h
    rw [he] at h
    simp [det] at h
  have hpos {u v : ℂ} (hu : u ≠ 0) (h : 0 < det u v) : Complex.arg (v/u) ∈ Ioo 0 Real.pi := by
    have him : 0 < (v/u).im := by
      rw [Complex.div_im,← sub_div]
      apply div_pos _ (Complex.normSq_pos.mpr hu)
      unfold det at h
      linarith
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) (fun he =>
      him.ne (Complex.arg_eq_zero_iff.mp he.symm).2.symm),
      lt_of_le_of_ne (Complex.arg_le_pi _) (fun he => him.ne (Complex.arg_eq_pi_iff.mp he).2.symm)⟩
  have h₁ := hpos hxy ha.1
  have h₂ := hpos hxy h
  have h₃ : 0 < det (a-x) (z-x) := by
    have h' := ha.2.2
    rw [turn_cyclic] at h'
    exact h'
  have hh := hpos hxa h₃
  have he := arg_ratio (div_ne_zero hxa hxy) (div_ne_zero hxz hxy)
    ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩
  rw [div_div_div_cancel_right₀ hxy] at he
  exact ⟨h₁.1,sub_pos.mp (he ▸ hh.1)⟩

theorem on_corner_sector (f : P.Lifted) (i : Fin 3) {x : ℂ} (hx : x ∈ P.region f) :
    (x-P.positionAt f i) / (‖x-P.positionAt f i‖:ℂ) ∈ P.cornerSector (f.1,i) := by
  rw [P.region_cycle f i] at hx
  have h := ray_in_sector (P.positiveAt f i) hx
  have hp : 0 < ‖x-P.positionAt f i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro he
    rw [he] at hx
    exact inner_ne_vertex hx))
  refine ⟨?_,?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_self hp.ne']
    exact ⟨zero_lt_one,le_rfl⟩
  · rw [div_right_comm,Complex.arg_div_ofReal _ hp,P.corner_angle_arg]
    simp only [positionAt,vertexAt,position_shift,add_sub_add_left_eq_sub] at h ⊢
    exact h

variable [Fintype ι]

theorem common_corner_disjoint {f g : P.Lifted} (hne : f ≠ g)
    {i k : Fin 3} (h : P.vertexAt f i = P.vertexAt g k) :
    Disjoint (P.region f) (P.region g) := by
  have h₁ : (f.1,i) ≠ (g.1,k) := by
    intro he
    have hf := congrArg Prod.fst he
    have hi := congrArg Prod.snd he
    change f.1 = g.1 at hf
    change i = k at hi
    unfold vertexAt at h
    rw [hf,hi] at h
    exact hne (Prod.ext hf (add_right_cancel (congrArg Prod.snd h)))
  have h₂ := congrArg (fun a : Address ι => a.1) h
  have hdis := P.sector_disjoint (j := (f.1,i)) (k := (g.1,k)) h₂ h₁
  rw [Set.disjoint_left]
  intro x hx hy
  have h₃ := P.on_corner_sector f i hx
  have h₄ := P.on_corner_sector g k hy
  rw [show P.positionAt f i = P.positionAt g k from congrArg P.position h] at h₃
  exact Set.disjoint_left.mp hdis h₃ h₄

omit [Fintype ι] in
theorem bounded_region (f : P.Lifted) {R : ℝ} (hR : ∀ a, P.size a ≤ R) :
    P.closedRegion f ⊆ Metric.closedBall (P.positionAt f 0) (2*R + 2*P.b) := by
  obtain ⟨z,r,hs,ht⟩ := P.lifted_support f
  have hb (i : Fin 3) : P.positionAt f i ∈ Metric.closedBall (P.positionAt f 0) (2*R + 2*P.b) := by
    rw [Metric.mem_closedBall]
    have h := P.supported_side hs (ht i) (ht 0)
    exact h.le.trans (by linarith [hR (P.vertexAt f i),hR (P.vertexAt f 0)])
  exact poly_ball (P.positiveAt f 0) (hb 0) (hb 1) (hb 2)

theorem finite_regions (x : ℂ) :
    {f : P.Lifted | (P.closedRegion f ∩ Metric.ball x 1).Nonempty}.Finite := by
  obtain ⟨R,_,hR⟩ := P.radius_bounded
  let S := {a : Address ι | dist x (P.position a) ≤ 1+2*R+2*P.b}
  have hS : S.Finite := P.finite_near _ _
  let T := {f : P.Lifted | (P.closedRegion f ∩ Metric.ball x 1).Nonempty}
  let g := fun f : P.Lifted => (f.1,P.vertexAt f 0)
  have hi : Function.Injective g := by
    intro f k he
    have hf : f.1 = k.1 := congrArg (fun t : P.Face × Address ι => t.1) he
    have hv : P.vertexAt f 0 = P.vertexAt k 0 := congrArg (fun t : P.Face × Address ι => t.2) he
    unfold vertexAt at hv
    rw [hf] at hv
    exact Prod.ext hf (add_right_cancel (congrArg Prod.snd hv))
  apply Set.Finite.of_finite_image (f := g) _ hi.injOn
  apply (Set.finite_univ.prod hS).subset
  rintro _ ⟨f,⟨y,hy,hy'⟩,rfl⟩
  have hd := Metric.mem_closedBall.mp (P.bounded_region f hR hy)
  have hb := Metric.mem_ball.mp hy'
  have ht := dist_triangle x y (P.positionAt f 0)
  rw [dist_comm x y] at ht
  exact ⟨mem_univ _,show dist x (P.positionAt f 0) ≤ 1 + 2*R + 2*P.b by linarith⟩


theorem closed_regions (S : Set P.Lifted) : IsClosed (⋃ f ∈ S, P.closedRegion f) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  let T := {f : P.Lifted | (P.closedRegion f ∩ Metric.ball x 1).Nonempty}
  have hT : (T ∩ S).Finite := (P.finite_regions x).subset inter_subset_left
  have hc : IsClosed (⋃ f ∈ T ∩ S, P.closedRegion f) :=
    hT.isClosed_biUnion (fun f _ => P.closedRegion_closed f)
  have hx' : x ∈ (⋃ f ∈ T ∩ S, P.closedRegion f)ᶜ := by
    intro h
    obtain ⟨f,hf,hf'⟩ := mem_iUnion₂.mp h
    exact hx (mem_iUnion₂.mpr ⟨f,hf.2,hf'⟩)
  apply Filter.mem_of_superset (Filter.inter_mem (hc.isOpen_compl.mem_nhds hx')
    (Metric.ball_mem_nhds x zero_lt_one))
  intro y hy h
  obtain ⟨f,hf,hf'⟩ := mem_iUnion₂.mp h
  exact hy.1 (mem_iUnion₂.mpr ⟨f,⟨⟨y,hf',hy.2⟩,hf⟩,hf'⟩)

theorem adjacent_region (f : P.Lifted) (i : Fin 3) :
    ∃ g : P.Lifted, ∃ k : Fin 3, P.positionAt g k = P.positionAt f (i+1) ∧
      P.positionAt g (k+1) = P.positionAt f i := by
  let j : P.Incidence := (f.1,i)
  let k := P.pairing j
  let g : P.Lifted := (k.1,f.2 + P.edgeShift j)
  refine ⟨g,k.2,?_,?_⟩
  · change P.position (shift (f.2+P.edgeShift j) k.first) = P.position (shift f.2 j.second)
    rw [← shift_shift,P.pairing_first]
  · change P.position (shift (f.2+P.edgeShift j) k.second) = P.position (shift f.2 j.first)
    rw [← shift_shift,P.pairing_second]

omit [Fintype ι] in
theorem opposite_along {f g : P.Lifted} {i k : Fin 3}
    (h₁ : P.positionAt g k = P.positionAt f (i+1))
    (h₂ : P.positionAt g (k+1) = P.positionAt f i)
    {x : ℂ} (hx : x ∈ P.closedRegion f)
    (h : turn (P.positionAt f i) (P.positionAt f (i+1)) x = 0)
    (hn : ∀ a, x ≠ P.position a) :
    x ∈ interior (P.closedRegion f ∪ P.closedRegion g) := by
  rw [P.closedRegion_cycle f i,P.closedRegion_cycle g k,h₁,h₂]
  have hg := P.positiveAt g k
  rw [h₁,h₂] at hg
  rw [P.closedRegion_cycle f i] at hx
  exact double_side (P.positiveAt f i) hg hx (hn _) (hn _) h

theorem closed_at_nonvertex (f : P.Lifted) {x : ℂ}
    (hx : x ∈ P.closedRegion f) (hn : ∀ a, x ≠ P.position a) :
    x ∈ interior (P.closedRegion f) ∨
      ∃ g, x ∈ interior (P.closedRegion f ∪ P.closedRegion g) ∧
        x ∉ P.region g := by
  have h (i : Fin 3) (he : turn (P.positionAt f i) (P.positionAt f (i+1)) x = 0) :
      ∃ g, x ∈ interior (P.closedRegion f ∪ P.closedRegion g) ∧ x ∉ P.region g := by
    obtain ⟨g,k,h₁,h₂⟩ := P.adjacent_region f i
    refine ⟨g,P.opposite_along h₁ h₂ hx he hn,?_⟩
    rw [P.region_cycle g k,h₁,h₂]
    intro hx'
    have h₃ := hx'.1
    rw [turn_cyclic,turn_swap,he,neg_zero] at h₃
    exact lt_irrefl _ h₃
  by_cases h₀ : x ∈ P.region f
  · exact Or.inl (interior_maximal (P.region_subset f) (P.region_open f) h₀)
  right
  by_contra he
  apply h₀
  have hp (i : Fin 3) : 0 < turn (P.positionAt f i) (P.positionAt f (i+1)) x := by
    have h₁ := hx
    rw [P.closedRegion_cycle f i] at h₁
    exact lt_of_le_of_ne h₁.1 (fun he' => he (h i he'.symm))
  exact ⟨hp 0,hp 1,hp 2⟩

theorem region_disjoint {f g : P.Lifted} (hne : f ≠ g) :
    Disjoint (P.region f) (P.region g) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  let U := ⋃ k ∈ {k : P.Lifted | k ≠ f}, P.closedRegion k
  have hc : IsClosed U := P.closed_regions _
  have hsub : P.region f ⊆ interior U := by
    apply (P.region_convex f).isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · exact ⟨x,hx,interior_maximal ((P.region_subset g).trans
        (show P.closedRegion g ⊆ U from fun y hy => mem_iUnion₂.mpr ⟨g,hne.symm,hy⟩))
        (P.region_open g) hx'⟩
    · intro y hy
      have hy' : y ∈ U := closure_minimal interior_subset hc hy.1
      obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp hy'
      have h₁ : P.closedRegion k ⊆ U := fun z hz => mem_iUnion₂.mpr ⟨k,hk,hz⟩
      rcases P.closed_at_nonvertex k hk' (fun a he => P.no_centre f a (he ▸ hy.2)) with h|⟨l,hl,hl'⟩
      · exact interior_mono h₁ h
      · have hl'' : l ≠ f := fun he => hl' (he ▸ hy.2)
        exact interior_mono (union_subset h₁
          (fun z hz => mem_iUnion₂.mpr ⟨l,hl'',hz⟩)) hl

  let V := ⋃ k ∈ {k : P.Lifted | P.positionAt f 0 ∉ P.closedRegion k}, P.closedRegion k
  have hV : IsClosed V := P.closed_regions _
  have hsub' : P.region f ⊆ V := by
    intro y hy
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp (interior_subset (hsub hy))
    refine mem_iUnion₂.mpr ⟨k,?_,hk'⟩
    intro he
    obtain ⟨i,hi⟩ := P.no_foreign k he
    have hd := P.common_corner_disjoint (Ne.symm hk) hi.symm
    have h₁ : y ∈ closure (P.region k) := by rw [P.region_closure];exact hk'
    have h₂ := mem_closure_iff.mp h₁ (P.region f) (P.region_open f) hy
    exact (Set.disjoint_left.mp hd h₂.choose_spec.1 h₂.choose_spec.2)
  have h₀ : P.positionAt f 0 ∈ V := by
    apply closure_minimal hsub' hV
    rw [P.region_closure]
    exact P.vertex_in f 0
  obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp h₀
  exact hk hk'

end
end GlobalOptimality.SupportedPacking

