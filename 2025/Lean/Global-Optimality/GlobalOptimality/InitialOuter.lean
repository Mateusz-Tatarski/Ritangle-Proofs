import GlobalOptimality.InitialEnvelope

/-! # Packed counts for translated discs from 10 to 75 -/

namespace GlobalOptimality.Initial
set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

theorem envelope_0 : Outer.valid ⟨100,196,16000000⟩ :=
  Outer.of_check _ 12 14 36 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_1 : Outer.valid ⟨196,400,19000000⟩ :=
  Outer.of_check _ 12 20 36 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_2 : Outer.valid ⟨400,900,29000000⟩ :=
  Outer.of_check _ 12 30 36 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_3 : Outer.valid ⟨900,1600,31000000⟩ :=
  Outer.of_check _ 12 40 36 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_4 : Outer.valid ⟨1600,2116,35000000⟩ :=
  Outer.of_check _ 12 46 36 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_5 : Outer.valid ⟨2116,2304,30250000⟩ :=
  Outer.of_check _ 20 48 50 8
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_6 : Outer.valid ⟨2304,2401,25520000⟩ :=
  Outer.of_check _ 32 49 64 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_7 : Outer.valid ⟨2401,2601,28600000⟩ :=
  Outer.of_check _ 24 51 64 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_8 : Outer.valid ⟨2601,3364,35100000⟩ :=
  Outer.of_check _ 24 58 64 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_9 : Outer.valid ⟨3364,3600,37000000⟩ :=
  Outer.of_check _ 24 60 64 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_10 : Outer.valid ⟨3600,4489,39000000⟩ :=
  Outer.of_check _ 24 67 64 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_11 : Outer.valid ⟨4489,4900,39000000⟩ :=
  Outer.of_check _ 24 70 64 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_12 : Outer.valid ⟨4900,5535,43800000⟩ :=
  Outer.of_check _ 24 75 64 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem envelope_13 : Outer.valid ⟨5535,5625,40000000⟩ :=
  Outer.of_check _ 24 75 64 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

def outside : List Outer := [
  ⟨100,196,16000000⟩,
  ⟨196,400,19000000⟩,
  ⟨400,900,29000000⟩,
  ⟨900,1600,31000000⟩,
  ⟨1600,2116,35000000⟩,
  ⟨2116,2304,30250000⟩,
  ⟨2304,2401,25520000⟩,
  ⟨2401,2601,28600000⟩,
  ⟨2601,3364,35100000⟩,
  ⟨3364,3600,37000000⟩,
  ⟨3600,4489,39000000⟩,
  ⟨4489,4900,39000000⟩,
  ⟨4900,5535,43800000⟩,
  ⟨5535,5625,40000000⟩]

theorem outside_valid (o : Outer) (h : o ∈ outside) : o.valid := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact envelope_0
  · exact envelope_1
  · exact envelope_2
  · exact envelope_3
  · exact envelope_4
  · exact envelope_5
  · exact envelope_6
  · exact envelope_7
  · exact envelope_8
  · exact envelope_9
  · exact envelope_10
  · exact envelope_11
  · exact envelope_12
  · exact envelope_13

end GlobalOptimality.Initial
