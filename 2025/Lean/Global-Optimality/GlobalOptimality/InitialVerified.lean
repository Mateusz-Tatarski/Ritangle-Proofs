import GlobalOptimality.InitialCases.Group0
import GlobalOptimality.InitialCases.Group1
import GlobalOptimality.InitialCases.Group2
import GlobalOptimality.InitialCases.Group3
import GlobalOptimality.InitialCases.Group4
import GlobalOptimality.InitialCases.Group5
import GlobalOptimality.InitialCases.Group6
import GlobalOptimality.InitialCases.Group7
import GlobalOptimality.InitialCases.Group8
import GlobalOptimality.InitialCases.Group9
import GlobalOptimality.InitialCases.Group10
import GlobalOptimality.InitialCases.Group11
import GlobalOptimality.InitialCases.Group12
import GlobalOptimality.InitialCases.Group13
import GlobalOptimality.InitialCases.Group14
import GlobalOptimality.InitialCases.Group15

/-! # Unconditional initial exclusion

For each small-disc band and each large-disc discrepancy interval,
the cases below 14 are certified by a tree. The continuous comparison
in the tail lemma handles the remaining middle radii.
-/

namespace GlobalOptimality.Initial

private theorem group_0 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨0,1000,4,4⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_0_0
  · exact resolved_0_1
  · exact resolved_0_2
  · exact resolved_0_3
  · exact resolved_0_4
  · exact resolved_0_5
  · exact resolved_0_6
  · exact resolved_0_7
  · exact resolved_0_8
  · exact resolved_0_9
  · exact resolved_0_10
  · exact resolved_0_11
  · exact resolved_0_12
  · exact resolved_0_13

private theorem group_1 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨1000,1118,5,8⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_1_0
  · exact resolved_1_1
  · exact resolved_1_2
  · exact resolved_1_3
  · exact resolved_1_4
  · exact resolved_1_5
  · exact resolved_1_6
  · exact resolved_1_7
  · exact resolved_1_8
  · exact resolved_1_9
  · exact resolved_1_10
  · exact resolved_1_11
  · exact resolved_1_12
  · exact resolved_1_13

private theorem group_2 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨1118,1250,6,4⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_2_0
  · exact resolved_2_1
  · exact resolved_2_2
  · exact resolved_2_3
  · exact resolved_2_4
  · exact resolved_2_5
  · exact resolved_2_6
  · exact resolved_2_7
  · exact resolved_2_8
  · exact resolved_2_9
  · exact resolved_2_10
  · exact resolved_2_11
  · exact resolved_2_12
  · exact resolved_2_13

private theorem group_3 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨1250,1408,7,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_3_0
  · exact resolved_3_1
  · exact resolved_3_2
  · exact resolved_3_3
  · exact resolved_3_4
  · exact resolved_3_5
  · exact resolved_3_6
  · exact resolved_3_7
  · exact resolved_3_8
  · exact resolved_3_9
  · exact resolved_3_10
  · exact resolved_3_11
  · exact resolved_3_12
  · exact resolved_3_13

private theorem group_4 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨1408,1578,9,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_4_0
  · exact resolved_4_1
  · exact resolved_4_2
  · exact resolved_4_3
  · exact resolved_4_4
  · exact resolved_4_5
  · exact resolved_4_6
  · exact resolved_4_7
  · exact resolved_4_8
  · exact resolved_4_9
  · exact resolved_4_10
  · exact resolved_4_11
  · exact resolved_4_12
  · exact resolved_4_13

private theorem group_5 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨1578,1834,12,64⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_5_0
  · exact resolved_5_1
  · exact resolved_5_2
  · exact resolved_5_3
  · exact resolved_5_4
  · exact resolved_5_5
  · exact resolved_5_6
  · exact resolved_5_7
  · exact resolved_5_8
  · exact resolved_5_9
  · exact resolved_5_10
  · exact resolved_5_11
  · exact resolved_5_12
  · exact resolved_5_13

private theorem group_6 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨1834,2057,14,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_6_0
  · exact resolved_6_1
  · exact resolved_6_2
  · exact resolved_6_3
  · exact resolved_6_4
  · exact resolved_6_5
  · exact resolved_6_6
  · exact resolved_6_7
  · exact resolved_6_8
  · exact resolved_6_9
  · exact resolved_6_10
  · exact resolved_6_11
  · exact resolved_6_12
  · exact resolved_6_13

private theorem group_7 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨2057,2164,16,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_7_0
  · exact resolved_7_1
  · exact resolved_7_2
  · exact resolved_7_3
  · exact resolved_7_4
  · exact resolved_7_5
  · exact resolved_7_6
  · exact resolved_7_7
  · exact resolved_7_8
  · exact resolved_7_9
  · exact resolved_7_10
  · exact resolved_7_11
  · exact resolved_7_12
  · exact resolved_7_13

private theorem group_8 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨2164,2500,21,32⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_8_0
  · exact resolved_8_1
  · exact resolved_8_2
  · exact resolved_8_3
  · exact resolved_8_4
  · exact resolved_8_5
  · exact resolved_8_6
  · exact resolved_8_7
  · exact resolved_8_8
  · exact resolved_8_9
  · exact resolved_8_10
  · exact resolved_8_11
  · exact resolved_8_12
  · exact resolved_8_13

private theorem group_9 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨2500,2688,24,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_9_0
  · exact resolved_9_1
  · exact resolved_9_2
  · exact resolved_9_3
  · exact resolved_9_4
  · exact resolved_9_5
  · exact resolved_9_6
  · exact resolved_9_7
  · exact resolved_9_8
  · exact resolved_9_9
  · exact resolved_9_10
  · exact resolved_9_11
  · exact resolved_9_12
  · exact resolved_9_13

private theorem group_10 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨2688,2910,28,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_10_0
  · exact resolved_10_1
  · exact resolved_10_2
  · exact resolved_10_3
  · exact resolved_10_4
  · exact resolved_10_5
  · exact resolved_10_6
  · exact resolved_10_7
  · exact resolved_10_8
  · exact resolved_10_9
  · exact resolved_10_10
  · exact resolved_10_11
  · exact resolved_10_12
  · exact resolved_10_13

private theorem group_11 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨2910,3097,32,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_11_0
  · exact resolved_11_1
  · exact resolved_11_2
  · exact resolved_11_3
  · exact resolved_11_4
  · exact resolved_11_5
  · exact resolved_11_6
  · exact resolved_11_7
  · exact resolved_11_8
  · exact resolved_11_9
  · exact resolved_11_10
  · exact resolved_11_11
  · exact resolved_11_12
  · exact resolved_11_13

private theorem group_12 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨3097,3354,37,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_12_0
  · exact resolved_12_1
  · exact resolved_12_2
  · exact resolved_12_3
  · exact resolved_12_4
  · exact resolved_12_5
  · exact resolved_12_6
  · exact resolved_12_7
  · exact resolved_12_8
  · exact resolved_12_9
  · exact resolved_12_10
  · exact resolved_12_11
  · exact resolved_12_12
  · exact resolved_12_13

private theorem group_13 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨3354,3535,41,16⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_13_0
  · exact resolved_13_1
  · exact resolved_13_2
  · exact resolved_13_3
  · exact resolved_13_4
  · exact resolved_13_5
  · exact resolved_13_6
  · exact resolved_13_7
  · exact resolved_13_8
  · exact resolved_13_9
  · exact resolved_13_10
  · exact resolved_13_11
  · exact resolved_13_12
  · exact resolved_13_13

private theorem group_14 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨3535,3605,44,8⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_14_0
  · exact resolved_14_1
  · exact resolved_14_2
  · exact resolved_14_3
  · exact resolved_14_4
  · exact resolved_14_5
  · exact resolved_14_6
  · exact resolved_14_7
  · exact resolved_14_8
  · exact resolved_14_9
  · exact resolved_14_10
  · exact resolved_14_11
  · exact resolved_14_12
  · exact resolved_14_13

private theorem group_15 (o : Outer) (ho : o ∈ outside) :
    Resolved ⟨3605,3800,48,128⟩ o := by
  simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact resolved_15_0
  · exact resolved_15_1
  · exact resolved_15_2
  · exact resolved_15_3
  · exact resolved_15_4
  · exact resolved_15_5
  · exact resolved_15_6
  · exact resolved_15_7
  · exact resolved_15_8
  · exact resolved_15_9
  · exact resolved_15_10
  · exact resolved_15_11
  · exact resolved_15_12
  · exact resolved_15_13

theorem all_resolved (s : Small) (hs : s ∈ smalls) (o : Outer) (ho : o ∈ outside) :
    Resolved s o := by
  have list_eq : smalls = [
    ⟨0,1000,4,4⟩,
    ⟨1000,1118,5,8⟩,
    ⟨1118,1250,6,4⟩,
    ⟨1250,1408,7,128⟩,
    ⟨1408,1578,9,128⟩,
    ⟨1578,1834,12,64⟩,
    ⟨1834,2057,14,128⟩,
    ⟨2057,2164,16,128⟩,
    ⟨2164,2500,21,32⟩,
    ⟨2500,2688,24,128⟩,
    ⟨2688,2910,28,128⟩,
    ⟨2910,3097,32,128⟩,
    ⟨3097,3354,37,128⟩,
    ⟨3354,3535,41,16⟩,
    ⟨3535,3605,44,8⟩,
    ⟨3605,3800,48,128⟩] := by decide +kernel
  simp only [list_eq,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @group_0 o ho
  · exact @group_1 o ho
  · exact @group_2 o ho
  · exact @group_3 o ho
  · exact @group_4 o ho
  · exact @group_5 o ho
  · exact @group_6 o ho
  · exact @group_7 o ho
  · exact @group_8 o ho
  · exact @group_9 o ho
  · exact @group_10 o ho
  · exact @group_11 o ho
  · exact @group_12 o ho
  · exact @group_13 o ho
  · exact @group_14 o ho
  · exact @group_15 o ho

/-- The initial tables only require a score of 322, and include R = 75. -/
theorem exclude {A : Arrangement} (C : Classes A) (hd : 322 ≤ A.score)
    (hloR : 10 ≤ C.R) (hhiR : C.R ≤ 75) (hs : C.s < 3.8) : False := by
  obtain ⟨s,hs',hlo,hhi⟩ := small_cover C.hs hs
  rcases lt_or_ge C.r 14 with hr|hr
  · obtain ⟨o,ho,h₁,h₂,hcap⟩ := outer_cap hloR hhiR
    have H : Cell s o C :=
      ⟨hd,hhiR,hlo,hhi,smalls_valid s hs' C.s C.hs.le hhi,hcap⟩
    exact all_resolved s hs' o ho C H hr h₁ h₂
  exact tail C hd hr hhiR hs' hlo hhi

theorem verified : InitialExclusion := by
  intro A hs C hR
  exact exclude C (by linarith [bound_gt]) hR.lower.le hR.upper.le hR.small

/-- Proposition 4.1. The largest radius strictly exceeds 75. -/
theorem largest_gt_75 {A : Arrangement} (hs : 322 ≤ A.score) (i : Fin A.orbitCount)
    (hmax : ∀ j, A.radius j ≤ A.radius i) : 75 < A.radius i := by
  obtain ⟨j,hj⟩ := A.exists_radius_gt_ten hs
  have hR := hj.trans_le (hmax j)
  obtain ⟨C,he,hsmall⟩ := A.initial_classes i hmax hR (A.exists_radius_lt_38 hs)
  rw [← he] at hR ⊢
  exact lt_of_not_ge fun h => exclude C hs hR.le h hsmall

end GlobalOptimality.Initial
