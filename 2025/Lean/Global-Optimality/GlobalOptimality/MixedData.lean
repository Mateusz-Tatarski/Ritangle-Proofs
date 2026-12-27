import GlobalOptimality.MixedBoxes

/-! # One-large comparisons for each type of neighbour

The figures 0.885 and 0.98 are the two comparison radii used with
a unit real middle radius. At most one of the neighbours is free
in the cases requiring a charge.
-/

namespace GlobalOptimality.Mixed
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

inductive Scale
  | weighted
  | wide

inductive Mode
  | pair
  | close
  | near
  | far

def Scale.base : Scale → ℚ
  | .weighted => 0.885
  | .wide => 0.98
def Scale.loss : Scale → ℚ
  | .weighted => 0.18
  | .wide => 0.17
def Scale.top : Scale → ℚ
  | .weighted => 3.81
  | .wide => 3.56
def Scale.transverse : Scale → ℚ
  | .weighted => 1.460446
  | .wide => 1.685705

def Mode.info (a : Scale) : Mode → Shape
  | .pair => ⟨a.base,1,1,a.transverse,a.loss,1,1,a.top⟩
  | .close => ⟨a.base,1,a.base,1.732051,a.loss,1/2,2/3,a.top⟩
  | .near => ⟨a.base,1,a.base,1.732051,a.loss,1/2,5/6,a.top⟩
  | .far => ⟨a.base,a.base,a.base,1.732051,a.loss,0,1/2,a.top⟩

def Mode.lo : Mode → ℚ
  | .pair => 1/20
  | .near => 1/5
  | _ => 0

def Mode.hi : Mode → ℚ
  | .close => 1/5
  | _ => 1

private def parts : Scale → Mode → Shape.Split
  | .weighted, .pair =>
    (.height (21/40)
    (.height (23/80)
    (.use (47889/50000))
    (.use (8511/10000)))
    (.height (61/80)
    (.height (103/160)
    (.use (76523/100000))
    (.use (32349/50000)))
    (.use (15021/25000))))
  | .weighted, .close =>
    (.use (8621/10000))
  | .weighted, .near =>
    (.height (3/5)
    (.height (2/5)
    (.use (2467/3125))
    (.use (13011/20000)))
    (.height (4/5)
    (.height (7/10)
    (.height (13/20)
    (.use (3003/5000))
    (.use (1083/2000)))
    (.height (3/4)
    (.height (29/40)
    (.ratio (1/15)
    (.use (25377/50000))
    (.height (57/80)
    (.use (26247/50000))
    (.ratio (1/10)
    (.height (23/32)
    (.use (10327/20000))
    (.use (25377/50000)))
    (.height (23/32)
    (.ratio (7/60)
    (.use (10327/20000))
    (.height (229/320)
    (.use (52067/100000))
    (.use (6483/12500))))
    (.ratio (7/60)
    (.use (51559/100000))
    (.use (6501/12500)))))))
    (.ratio (1/15)
    (.height (59/80)
    (.ratio (1/30)
    (.use (1223/2500))
    (.use (3111/6250)))
    (.use (49219/100000)))
    (.height (59/80)
    (.ratio (1/10)
    (.use (10177/20000))
    (.use (10371/20000)))
    (.use (10303/20000)))))
    (.height (31/40)
    (.ratio (1/15)
    (.use (2497/5000))
    (.use (52143/100000)))
    (.use (6423/12500)))))
    (.use (52827/100000))))
  | .weighted, .far =>
    (.height (1/2)
    (.use (36511/50000))
    (.height (3/4)
    (.use (46981/100000))
    (.use (43301/100000))))
  | .wide, .pair =>
    (.height (21/40)
    (.height (23/80)
    (.use (47889/50000))
    (.use (8511/10000)))
    (.height (61/80)
    (.height (103/160)
    (.use (76523/100000))
    (.use (32349/50000)))
    (.height (141/160)
    (.height (263/320)
    (.height (507/640)
    (.use (61027/100000))
    (.use (28483/50000)))
    (.height (109/128)
    (.height (1071/1280)
    (.ratio (1/15)
    (.use (54763/100000))
    (.height (2123/2560)
    (.use (1397/2500))
    (.ratio (1/10)
    (.height (853/1024)
    (.use (27663/50000))
    (.use (54763/100000)))
    (.height (853/1024)
    (.ratio (7/60)
    (.use (27663/50000))
    (.height (8511/10240)
    (.ratio (1/8)
    (.use (13901/25000))
    (.use (349/625)))
    (.use (13911/25000))))
    (.ratio (7/60)
    (.height (8549/10240)
    (.ratio (13/120)
    (.use (6893/12500))
    (.use (27721/50000)))
    (.use (1726/3125)))
    (.use (5573/10000)))))))
    (.ratio (1/15)
    (.height (2161/2560)
    (.ratio (1/30)
    (.use (13403/25000))
    (.height (4303/5120)
    (.use (3387/6250))
    (.use (13403/25000))))
    (.ratio (1/30)
    (.height (4341/5120)
    (.use (53023/100000))
    (.use (2097/4000)))
    (.height (4341/5120)
    (.ratio (1/20)
    (.use (53023/100000))
    (.use (26857/50000)))
    (.ratio (1/20)
    (.use (53163/100000))
    (.use (5391/10000))))))
    (.height (2161/2560)
    (.ratio (1/10)
    (.height (4303/5120)
    (.ratio (1/12)
    (.use (3387/6250))
    (.use (547/1000)))
    (.ratio (1/12)
    (.use (2169/4000))
    (.use (13721/25000))))
    (.height (4303/5120)
    (.ratio (7/60)
    (.use (55321/100000))
    (.use (27951/50000)))
    (.use (55499/100000))))
    (.ratio (1/10)
    (.height (4341/5120)
    (.ratio (1/12)
    (.use (10883/20000))
    (.use (55067/100000)))
    (.use (13651/25000)))
    (.use (13919/25000))))))
    (.height (1109/1280)
    (.ratio (1/15)
    (.height (2199/2560)
    (.ratio (1/30)
    (.height (4379/5120)
    (.ratio (1/60)
    (.use (51817/100000))
    (.use (6571/12500)))
    (.ratio (1/60)
    (.use (51923/100000))
    (.use (2639/5000))))
    (.use (53367/100000)))
    (.ratio (1/30)
    (.use (52143/100000))
    (.use (2151/4000))))
    (.height (2199/2560)
    (.ratio (1/10)
    (.use (27397/50000))
    (.use (5603/10000)))
    (.use (55173/100000))))
    (.ratio (1/15)
    (.height (2237/2560)
    (.ratio (1/30)
    (.use (52583/100000))
    (.use (27091/50000)))
    (.use (53023/100000)))
    (.use (1736/3125))))))
    (.height (301/320)
    (.height (583/640)
    (.height (1147/1280)
    (.ratio (1/15)
    (.use (6683/12500))
    (.use (14077/25000)))
    (.use (6793/12500)))
    (.use (2209/4000)))
    (.use (28493/50000))))))
  | .wide, .close =>
    (.use (95937/100000))
  | .wide, .near =>
    (.height (3/5)
    (.use (15497/20000))
    (.height (4/5)
    (.use (56603/100000))
    (.height (9/10)
    (.height (17/20)
    (.use (24387/50000))
    (.use (50229/100000)))
    (.use (13279/25000)))))
  | .wide, .far =>
    (.height (1/2)
    (.use (16857/20000))
    (.height (3/4)
    (.use (63079/100000))
    (.use (43301/100000))))

theorem valid (a : Scale) (j : Mode) : (j.info a).valid = true := by
  cases a <;> cases j <;> decide +kernel

private theorem checked (a : Scale) (j : Mode) :
    (j.info a).check j.lo j.hi 0 (2/15) (parts a j) = true := by
  cases a <;> cases j <;> decide +kernel

theorem compare (a : Scale) (j : Mode) {W v t q : ℝ}
    (hW : 3.46 ≤ W) (hW' : W ≤ a.top) (hv : 0 ≤ v) (hv' : v ≤ 2/15)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 2)
    (hclose : j = .close → t ≤ 1/5) (hnear : j = .near → 1/5 ≤ t)
    (hm : ((j.info a).m:ℝ)^2 ≤ q^2+t^2)
    (hg : gap ((j.info a).b:ℝ) (j.info a).x (j.info a).k t q v ≤ 0) :
    0 ≤ (j.info a).pay W v t q := by
  have htop : (j.info a).W = a.top := by cases j <;> rfl
  have h : (j.info a).InBox W v q :=
    ⟨valid a j,hW,by rwa [htop],hv,hv',hq,hq'⟩
  by_cases hlo : (j.lo:ℝ) ≤ t
  · have hhi : t ≤ (j.hi:ℝ) := by
      cases j <;> norm_num [Mode.hi] at hclose ⊢ <;> first | exact ht' | exact hclose
    exact Shape.sound h (checked a j) hlo hhi (by simpa using hv) (by simpa using hv') hm hg
  have he : j = .pair := by
    cases j <;> norm_num [Mode.lo] at hlo hnear ⊢ <;> linarith
  subst j
  have hc : (Mode.pair.info a).endpoints 0 1 0 (2/15) = true ∧
      (Mode.pair.info a).endpoints 0 2 0 (2/15) = true := by
    cases a <;> decide +kernel
  have hp := Shape.endpoints_sound h hc.1 (by simpa using hv) (by simpa using hv')
  have hu := Shape.endpoints_sound h hc.2 (by simpa using hv) (by simpa using hv')
  have hr := h.ranges
  norm_num [Mode.lo,Mode.info,Shape.pay] at hlo hm hp hu hr ⊢
  exact hr.tangent ht hlo.le hq hm hq' hp hu

end
end GlobalOptimality.Mixed
