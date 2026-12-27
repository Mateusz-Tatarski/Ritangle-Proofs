import GlobalOptimality.PeakResolution

/-! # The large-area test on an actual ordered face -/
namespace GlobalOptimality.Cells
open MeshWords Finset
noncomputable section
set_option maxHeartbeats 800000

structure Sample (r : Raster) (A : Pt) (S : Finset Lattice) (u : Lattice) (n : ℕ) : Prop where
  pos : Plot.placed r.m u A
  foot : Foot r u S
  size : S.card = n

structure Survey (j : Job) (t : Plot) (n : Counts) where
  u : Lattice
  v : Lattice
  w : Lattice
  a : Sample j.mesh t.A t.a u n.a
  b : Sample j.mesh t.B t.b v n.b
  c : Sample j.mesh t.C t.c w n.c
  valid : j.mesh.Valid
  high : n.a ≤ j.N

def Survey.direction {j : Job} {t : Plot} {n : Counts} (s : Survey j t n) : Direction :=
  ⟨t.p,s.v-s.u,s.w-s.u,s.w-s.v⟩

private theorem estimate {a z : ℤ} {x : ℝ}
    (hl : a ≤ 128*x) (hu : 128*x ≤ a+1) :
    (128*(x-z))^2 ≤ 1.01*(Raster.gap 128 a z:ℝ)^2+101 := by
  have h := Raster.allowed (le_refl (Raster.gap 128 a z))
  have h₁ : (a:ℝ)-Raster.gap 128 a z ≤ 128*z := by exact_mod_cast h.1
  have h₂ : 128*(z:ℝ) ≤ a+1+Raster.gap 128 a z := by exact_mod_cast h.2
  have h₃ : |128*(x-z)| ≤ Raster.gap 128 a z+1 := abs_le.mpr (by constructor <;> linarith)
  have he := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at he
  linarith only [he,sq_nonneg ((Raster.gap 128 a z:ℝ)-100)]

theorem Sample.peak {r : Raster} {A : Pt} {S : Finset Lattice} {u : Lattice} {n k : ℕ}
    (s : Sample r A S u n) (hr : r.Valid) (hm : r.m = 128) (hq : 10*r.q ≤ 101*128*128)
    (hk : k ≤ 2) (hc : centreTest r k = true) (hn : n = 37) :
    Nonempty (Peak A S (k/128)) := by
  apply peak_of_cell hr hm s.pos s.foot (s.size.trans hn) _ hk hc
  intro z hz
  have ha := (s.foot _).mp hz
  simp only [Raster.has,hm] at ha
  have hh : 10*((Raster.gap 128 u.1 z.1:ℝ)^2+(Raster.gap 128 u.2 z.2:ℝ)^2) ≤ 101*128*128 :=
    by exact_mod_cast (Nat.mul_le_mul_left 10 ha).trans hq
  have hp := s.pos
  simp only [Plot.placed,hm,Nat.cast_ofNat] at hp
  simp only [sqdist,point]
  linarith only [hh,estimate (z := z.1) hp.1 hp.2.1,estimate (z := z.2) hp.2.2.1 hp.2.2.2]

variable {j : Job} {t : Plot} {n : Counts} {a b c D l : ℝ}

theorem Survey.far (s : Survey j t n) (G : Peak.TriangleData t l D a b c)
    (hl : 0 < l) (hL : (j.L:ℝ) ≤ j.factor*l^2) (hf : 0 < j.factor)
    (hD : 0.931*(j.L:ℝ) ≤ j.factor*D) (ht : (j.far || j.peak) = true) :
    invoice j n s.direction (a/Real.pi) (b/Real.pi) (c/Real.pi) ≤
      j.p*D+j.g*(t.sharedCount:ℝ) := by
  rcases Bool.or_eq_true_iff.mp ht with h | h
  · exact (far_invoice (fractions G.ha G.hb G.hc G.hs) s.high _ hf hD h).trans
      (le_add_of_nonneg_right (by positivity))
  simp only [Job.peak,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨hn,hm,hg,hk,hp,h₁,hq,h₂,h₃,h₄,h₅⟩,hc⟩ := h
  have hfp : (0:ℝ) < j.factor := by exact_mod_cast hf
  have h₁' : 40*(j.factor:ℝ) ≤ j.L := by exact_mod_cast h₁
  have hs : 40 ≤ l^2 := by
    apply le_of_mul_le_mul_left _ hfp
    linarith only [h₁',hL]
  have hlow : 37.24 ≤ D := by
    apply le_of_mul_le_mul_left _ hfp
    linarith only [h₁',hD]
  have cost : 101670000+(j.T.global 137416 36:ℝ) ≤ 2709982*D+3099330 := by
    have ha : 1000*(j.factor:ℝ)*(101670000+j.T.global 137416 36) ≤
        931*2709982*(j.L:ℝ)+1000*j.factor*3099330 := by exact_mod_cast h₅
    apply le_of_mul_le_mul_left _ hfp
    linarith only [ha,hD]
  have ht : Peak.Terms j D := ⟨hg,hk,hp,h₂,h₃,h₄,cost,hlow⟩
  obtain ⟨k,hk,hc,hr⟩ : ∃ k, k ≤ 2 ∧ centreTest j.mesh k = true ∧ Peak.Range (k/128) l := by
    rcases hc with h | ⟨h,h'⟩
    · exact ⟨1,by decide,h,⟨by norm_num,.inl ⟨by norm_num,by nlinarith only [hs,hl]⟩⟩⟩
    have h'₁ : 643*(j.factor:ℝ) ≤ 16*j.L := by exact_mod_cast h
    have h'₂ : 643/16 ≤ l^2 := by
      apply le_of_mul_le_mul_left _ hfp
      linarith only [h'₁,hL]
    exact ⟨2,by decide,h',⟨by norm_num,.inr (by nlinarith only [h'₂,hl])⟩⟩
  exact Peak.resolve G hr hs ht (s.high.trans_eq hn) (s.a.peak s.valid hm hq hk hc)
    (s.b.peak s.valid hm hq hk hc) (s.c.peak s.valid hm hq hk hc)

end
end GlobalOptimality.Cells
