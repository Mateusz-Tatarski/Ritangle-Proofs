import GlobalOptimality.InitialTables

/-! # Mesh bounds used in the initial comparison

The stop of a middle interval is an upper bound for 16384 r².
Small intervals use thousandths of the radius itself.
-/

namespace GlobalOptimality.Initial
noncomputable section

structure Fence where
  stop : ℕ
  cap : ℕ
  m : ℕ
  deriving DecidableEq

def Fence.test (f : Fence) : Bool :=
  if f.m = 0 then decide (f.stop ≤ 139264 ∧ 28 ≤ f.cap) else
    decide (f.stop ≤ 16384*14^2) &&
      MeshCount.check f.m 14 ((f.stop*f.m^2+16383)/16384) f.cap

def Fence.valid (f : Fence) : Prop :=
  ∀ r : ℝ, 16384*r^2 < f.stop → SiteCap r f.cap

private theorem mesh {x : ℝ} {n m B q : ℕ}
    (hm : 0 < m) (h : MeshCount.check m B ((q*m^2+16383)/16384) n = true)
    (hx : x ≤ B) (h₁ : 16384*x^2 < q) : SiteCap x n := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : (q:ℝ)*(m:ℝ)^2 ≤ 16384*(((q*m^2+16383)/16384:ℕ):ℝ) := by
    exact_mod_cast (show q*m^2 ≤ 16384*((q*m^2+16383)/16384) by omega)
  intro c
  apply Nat.cast_le.mpr
  apply MeshCount.check_sound hm h hx
  linarith only [hd,mul_lt_mul_of_pos_right h₁ (pow_pos hp 2)]

theorem Fence.sound {f : Fence} (h : f.test = true) : f.valid := by
  intro r hr
  unfold test at h
  split_ifs at h with hm
  · obtain ⟨hx,hy⟩ := of_decide_eq_true h
    have hx' : (f.stop:ℝ) ≤ 139264 := by exact_mod_cast hx
    exact (SiteCap.under_critical (by linarith : r^2 < 17/2)).mono le_rfl (by exact_mod_cast hy)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hx' : (f.stop:ℝ) ≤ 16384*14^2 := by exact_mod_cast h.1
    exact mesh (by omega) h.2 (by norm_num; nlinarith only [hr,hx']) hr

structure Small where
  low : ℕ
  high : ℕ
  k : ℕ
  m : ℕ
  deriving DecidableEq

def Small.test (s : Small) : Bool :=
  decide (0 < s.m ∧ s.high ≤ 4000) &&
    MeshCount.check s.m 4 ((((s.high^2*16384+999999)/1000000)*s.m^2+16383)/16384) s.k

def Small.valid (s : Small) : Prop :=
  ∀ x : ℝ, 0 ≤ x → 1000*x < s.high → SiteCap x s.k

theorem Small.sound {s : Small} (h : s.test = true) : s.valid := by
  intro x hx hx'
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : (s.high:ℝ) ≤ 4000 := by exact_mod_cast h.1.2
  apply mesh h.1.1 h.2 (by norm_num; linarith)
  have h₁ : (s.high:ℝ)^2*16384 ≤ 1000000*(((s.high^2*16384+999999)/1000000:ℕ):ℝ) := by
    exact_mod_cast (show s.high^2*16384 ≤ 1000000*((s.high^2*16384+999999)/1000000) by omega)
  linarith only [h₁,pow_lt_pow_left₀ hx' (by positivity) (by decide : 2 ≠ 0)]

end
end GlobalOptimality.Initial
