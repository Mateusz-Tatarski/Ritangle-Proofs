import GlobalOptimality.PeakDistance

/-! # Excluding the remaining small-area triples of peaks

The squared lengths of the integer proxy triangle are sums of two
squares, and its doubled area is an integer. The short finite check
below uses just these conditions and Heron's identity. -/

namespace GlobalOptimality.Cells
noncomputable section
set_option maxHeartbeats 1000000

namespace Peak

def possible (i : Fin 14) : ℤ := match i.val with
  | 0 => 41 | 1 => 45 | 2 => 49 | 3 => 50 | 4 => 52 | 5 => 53
  | 6 => 58 | 7 => 61 | 8 => 64 | 9 => 65 | 10 => 68 | 11 => 72 | 12 => 73 | _ => 74

private theorem listed {z : Lattice} (hl : 41 ≤ norm2 z) (hu : norm2 z ≤ 74) :
    ∃ i, norm2 z = possible i := by
  have ok : ∀ i j : Fin 9, let u := (i.val:ℤ)^2+(j.val:ℤ)^2
    41 ≤ u → u ≤ 74 → ∃ k, u = possible k := by decide +kernel
  have x : z.1.natAbs < 9 := by
    have hx : z.1.natAbs^2 ≤ 74 := by
      unfold norm2 at hu
      exact_mod_cast (by simpa only [Int.natCast_pow,Int.natCast_natAbs,sq_abs] using
        (show z.1^2 ≤ 74 by linarith [sq_nonneg z.2]) : ((z.1.natAbs^2:ℕ):ℤ) ≤ 74)
    nlinarith
  have y : z.2.natAbs < 9 := by
    have hy : z.2.natAbs^2 ≤ 74 := by
      unfold norm2 at hu
      exact_mod_cast (by simpa only [Int.natCast_pow,Int.natCast_natAbs,sq_abs] using
        (show z.2^2 ≤ 74 by linarith [sq_nonneg z.1]) : ((z.2.natAbs^2:ℕ):ℤ) ≤ 74)
    nlinarith
  have he := ok ⟨z.1.natAbs,x⟩ ⟨z.2.natAbs,y⟩
  simpa only [norm2,Int.natCast_natAbs,sq_abs] using he (by simpa [norm2] using hl)
    (by simpa [norm2] using hu)

private theorem forbidden : ∀ i j k : Fin 14,
    let a := possible i
    let b := possible j
    let c := possible k
    let H := 4*a*b-(a+b-c)^2
    H ≠ 4*37^2 ∧ H ≠ 4*38^2 := by decide +kernel

def area (A B C : Pt) := (A.1-B.1)*(A.2-C.2)-(A.2-B.2)*(A.1-C.1)

def integer (a b c : Lattice) :=
  (a.1-b.1)*(a.2-c.2)-(a.2-b.2)*(a.1-c.1)

private theorem no_integer {a b c : Lattice}
    (hab : 41 ≤ norm2 (a-b) ∧ norm2 (a-b) ≤ 74)
    (hac : 41 ≤ norm2 (a-c) ∧ norm2 (a-c) ≤ 74)
    (hbc : 41 ≤ norm2 (b-c) ∧ norm2 (b-c) ≤ 74) :
    |integer a b c| ≠ 37 ∧ |integer a b c| ≠ 38 := by
  obtain ⟨i,hi⟩ := listed hab.1 hab.2
  obtain ⟨j,hj⟩ := listed hac.1 hac.2
  obtain ⟨k,hk⟩ := listed hbc.1 hbc.2
  have he : 4*possible i*possible j-(possible i+possible j-possible k)^2 = 4*|integer a b c|^2 := by
    rw [← hi,← hj,← hk,sq_abs]
    simp only [norm2,integer,Prod.fst_sub,Prod.snd_sub]
    ring
  have h := forbidden i j k
  dsimp only at h
  rw [he] at h
  exact ⟨fun h₁ => h.1 (by rw [h₁]),fun h₂ => h.2 (by rw [h₂])⟩

variable {A B C : Pt} {S T V : Finset Lattice} {d : ℝ}
    (a : Peak A S d) (b : Peak B T d) (c : Peak C V d)

private theorem close_product {u v x y : ℝ}
    (hu : |u-x| ≤ 1/32) (hv : |v-y| ≤ 1/32) (hx : u^2 ≤ 8.5^2) (hy : v^2 ≤ 8.5^2) :
    |u*v-x*y| ≤ 0.54 := by
  have hu' : |u| ≤ 8.5 := by nlinarith [sq_abs u]
  have hv' : |v| ≤ 8.5 := by nlinarith [sq_abs v]
  have hu'' : |x| ≤ 8.6 := by
    have h := abs_sub_abs_le_abs_sub x u
    rw [abs_sub_comm x] at h
    linarith
  rw [show u*v-x*y=(u-x)*v+x*(v-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hu hv' (abs_nonneg _) (by norm_num))
    (mul_le_mul hu'' hv (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem upper (hd : d ≤ 1/64) (hu : sqdist A B ≤ 8.5^2) : norm2 (a.z-b.z) ≤ 74 := by
  obtain ⟨hx,hy⟩ := a.close b hd
  rw [abs_sub_comm] at hx hy
  have h₁ := sq_padding hx (show (0:ℝ) < 0.006 by norm_num)
  have h₂ := sq_padding hy (show (0:ℝ) < 0.006 by norm_num)
  have hh : (norm2 (a.z-b.z):ℝ) ≤ 74 := by
    rw [← point_dist]
    simp only [point,sqdist] at hu ⊢
    linarith only [hu,h₁,h₂]
  exact_mod_cast hh

theorem close_area (hd : d ≤ 1/64) (hb : sqdist A B ≤ 8.5^2) (hc : sqdist A C ≤ 8.5^2) :
    |area A B C - integer a.z b.z c.z| ≤ 1.08 := by
  obtain ⟨hx,hy⟩ := a.close b hd
  obtain ⟨hu,hv⟩ := a.close c hd
  unfold sqdist at hb hc
  have h₁ := close_product hx hv (by linarith [sq_nonneg (A.2-B.2)]) (by linarith [sq_nonneg (A.1-C.1)])
  have h₂ := close_product hy hu (by linarith [sq_nonneg (A.1-B.1)]) (by linarith [sq_nonneg (A.2-C.2)])
  simp only [area,integer,Int.cast_sub,Int.cast_mul,abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

include a b c in
theorem impossible (hd : d ≤ 1/64)
    (he : 37.24 ≤ |area A B C|) (hf : |area A B C| ≤ 37.52)
    (hab : 41 ≤ norm2 (a.z-b.z)) (hac : 41 ≤ norm2 (a.z-c.z)) (hbc : 41 ≤ norm2 (b.z-c.z))
    (ha : sqdist B C ≤ 8.5^2) (hb : sqdist A C ≤ 8.5^2) (hc : sqdist A B ≤ 8.5^2) :
    False := by
  have h := a.close_area b c hd hc hb
  have ha' := abs_abs_sub_abs_le_abs_sub (area A B C) (integer a.z b.z c.z:ℝ)
  rw [abs_le,← Int.cast_abs] at ha'
  have hl : 36 < |integer a.z b.z c.z| := by
    exact_mod_cast (show (36:ℝ) < ↑|integer a.z b.z c.z| by linarith)
  have hu : |integer a.z b.z c.z| < 39 := by
    exact_mod_cast (show (↑|integer a.z b.z c.z|:ℝ) < 39 by linarith)
  have hn := no_integer ⟨hab,a.upper b hd hc⟩ ⟨hac,a.upper c hd hb⟩ ⟨hbc,b.upper c hd ha⟩
  omega

end Peak
end
end GlobalOptimality.Cells
