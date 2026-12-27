import Solution.Inside

/-!
# Remove nesting

Select a largest ball and split the others into those inside and those
externally separated from it. Recurse on both lists. This needs no
assumption about how many levels of nesting the input uses.
-/
namespace Ritangle2021.Proof

theorem largest {l : List Ball} (h : l ≠ []) : ∃ a ∈ l, ∀ t ∈ l, t.r ≤ a.r := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨a,by simp,by simp⟩
    obtain ⟨t,ht,hm⟩ := ih hl
    rcases le_total t.r a.r with e|e
    · refine ⟨a,by simp,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact le_rfl
      · exact (hm u hu).trans e
    · refine ⟨t,by simp [ht],fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact e
      · exact hm u hu

theorem proper_child {a t : Ball} (hp : 0 < t.r) (hm : t.r ≤ a.r) (hg : good a t)
    (hn : ¬sep a t) : child a t := by
  have hd := hg.2.resolve_left hn
  rw [Nat.dist_eq_sub_of_le_right hm] at hd
  refine ⟨hp, lt_of_le_of_ne hm ?_, hg.1, hd⟩
  intro e
  rw [e,Nat.sub_self] at hd
  obtain ⟨hx,hy,hz⟩ := coord_le hd
  have ex := Nat.eq_of_dist_eq_zero (Nat.eq_zero_of_le_zero hx)
  have ey := Nat.eq_of_dist_eq_zero (Nat.eq_zero_of_le_zero hy)
  have ez := Nat.eq_of_dist_eq_zero (Nat.eq_zero_of_le_zero hz)
  exact hg.1 (by rw [← show P.mk a.p.x a.p.y a.p.z = a.p from rfl,ex,ey,ez])

theorem reduce {l : List Ball} (hr : ∀ a ∈ l, 0 < a.r ∧ a.r ≤ 8) (hg : l.Pairwise good) :
    ∃ m ⊆ l, m.Pairwise sep ∧ raw l ≤ score m := by
  classical
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨[],by simp,by simp,le_rfl⟩
    obtain ⟨a,ha,hm⟩ := largest hl
    let t := l.erase a
    have hp : l.Perm (a::t) := List.perm_cons_erase ha
    have ht : t ⊆ l := fun _ hu => hp.mem_iff.mpr (List.mem_cons_of_mem _ hu)
    have hlen : t.length < n := by
      have := hp.length_eq
      simp only [List.length_cons] at this
      omega
    obtain ⟨g,gt⟩ := List.pairwise_cons.mp ((hp.pairwise_iff good_symm).mp hg)
    let outside := t.filter (fun u => decide (sep a u))
    let within := t.filter (fun u => decide (¬sep a u))
    have sub (p : Ball → Bool) : t.filter p ⊆ l := fun _ hu => ht (List.mem_filter.mp hu).1
    obtain ⟨o,ho,so,bo⟩ := ih outside.length
      (lt_of_le_of_lt (List.length_filter_le _ _) hlen)
      (l := outside) (fun u hu => hr u (sub _ hu)) (gt.filter _) rfl
    obtain ⟨i,hi,si,bi⟩ := ih within.length
      (lt_of_le_of_lt (List.length_filter_le _ _) hlen)
      (l := within) (fun u hu => hr u (sub _ hu)) (gt.filter _) rfl
    have ch : ∀ u ∈ i, child a u := by
      intro u hu
      obtain ⟨um,un⟩ := List.mem_filter.mp (hi hu)
      exact proper_child (hr u (ht um)).1 (hm u (ht um)) (g u um) (of_decide_eq_true un)
    have hpay := inside (hr a ha).1 (hr a ha).2 ch si
    refine ⟨a::o, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ha
      · exact sub _ (ho hu)
    · exact List.pairwise_cons.mpr ⟨fun u hu => of_decide_eq_true (List.mem_filter.mp (ho hu)).2, so⟩
    · have eq : raw outside + raw within = raw t :=
        List.sum_map_filter_add_sum_map_filter_not (fun u => sep a u) (fun u => u.r^3) t
      have er : raw l = a.r^3 + raw t := by
        simpa only [raw,List.map_cons,List.sum_cons] using (hp.map (fun u : Ball => u.r^3)).sum_eq
      have es : score (a::o) = value a.r + score o := by simp [score]
      omega

end Ritangle2021.Proof
