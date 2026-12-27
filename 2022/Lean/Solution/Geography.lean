import Solution.Graph

/-! Exhaustive enumeration and a lower bound for each possible shore leg. -/
namespace Ritangle2022.Proof

def grid : List Point :=
  (List.range 29).flatMap fun x => (List.range 29).map fun y => ⟨x,y⟩

theorem on_grid {p : Point} (hx : p.x < 29) (hy : p.y < 29) : p ∈ grid := by
  exact List.mem_flatMap.mpr ⟨p.x,List.mem_range.mpr hx,List.mem_map.mpr ⟨p.y,List.mem_range.mpr hy,rfl⟩⟩

def shoreTest (q : Point) : Bool :=
  decide (28 ^ 2 ≤ q.x ^ 2 + q.y ^ 2 ∧
    ((0 < q.x ∧ (q.x - 1) ^ 2 + q.y ^ 2 < 28 ^ 2) ∨
     (0 < q.y ∧ q.x ^ 2 + (q.y - 1) ^ 2 < 28 ^ 2)))

def coast := grid.filter shoreTest
def fromPoint (p : Point) : Peak := ⟨p,Nat.sqrt (734 - (p.x^2 + p.y^2))⟩
def summitTest (p : Peak) := decide (0 < p.point.x ∧ 0 < p.point.y ∧ 0 < p.c ∧
  p.point.x ^ 2 + p.point.y ^ 2 + p.c ^ 2 = 734)

theorem small {x : ℕ} (h : x^2 < 28^2) : x < 28 := by
  exact lt_of_not_ge (fun e => h.not_ge (Nat.pow_le_pow_left e 2))

theorem mem_coast {q : Point} : q ∈ coast ↔ Shore q := by
  rw [coast, List.mem_filter]
  constructor
  · intro h
    unfold Shore
    exact of_decide_eq_true h.2
  · intro h
    refine ⟨?_,decide_eq_true h⟩
    rcases h.2 with h|h
    · have := small (x := q.x - 1) (by omega)
      have := small (x := q.y) (by omega)
      apply on_grid <;> omega
    · have := small (x := q.x) (by omega)
      have := small (x := q.y - 1) (by omega)
      apply on_grid <;> omega

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem mem_sites {p : Peak} : p ∈ sites ↔ Summit p := by
  have h : sites = (grid.map fromPoint).filter summitTest := by decide +kernel
  rw [h,List.mem_filter]
  constructor
  · intro hp
    unfold Summit
    exact of_decide_eq_true hp.2
  · intro hp
    refine ⟨List.mem_map.mpr ⟨p.point,?_,?_⟩,decide_eq_true hp⟩
    · obtain ⟨_,_,_,he⟩ := hp
      have := small (x := p.point.x) (by omega)
      have := small (x := p.point.y) (by omega)
      apply on_grid <;> omega
    · have hc : 734 - (p.point.x^2+p.point.y^2) = p.c^2 := by
        have := hp.2.2.2
        omega
      rw [fromPoint,hc,Nat.sqrt_eq']

theorem sites_nd : sites.Nodup := by decide +kernel
theorem codes : sites.map code = vertices := by decide +kernel

theorem decode {p : Peak} (hp : p ∈ sites) : site (code p) = p := by
  have h : sites.all (fun q => decide (site (code q) = q)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem code_mem {p : Peak} (hp : p ∈ sites) : code p ∈ vertices := by
  rw [← codes]
  exact List.mem_map_of_mem hp

theorem code_pos {p : Peak} (hp : p ∈ sites) : 0 < code p := by
  have hc := (mem_sites.mp hp).2.2.1
  simp [code, Nat.ne_of_gt hc]

theorem near_bound {p : Peak} {q : Point} (hp : p ∈ sites) (hq : Shore q) :
    nearSq.getD (code p) 0 ≤ d2 q p.point := by
  have h : sites.all (fun a => coast.all fun b =>
      decide (nearSq.getD (code a) 0 ≤ d2 b a.point)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q
    (mem_coast.mpr hq))

end Ritangle2022.Proof
