import Solution.Geography
import Solution.Physics

/-! Express the original zipped list of stops as a path of pairs of peaks.
An endpoint at sea is represented by a peak with c equal to zero. -/
namespace Ritangle2022.Proof

abbrev Leg := Peak × Peak
def legs (r : Route) := path Prod.mk (sea r.start) r.peaks (sea r.finish)
def actual (e : Leg) := raw e.1 e.2
def compressed (e : Leg) := edge (code e.1) (code e.2)
def run (e : Leg) := canRun e.1 e.2

theorem code_sea (p : Point) : code (sea p) = 0 := rfl
theorem stop_sea (p : Point) : (sea p).stop = ⟨p,0⟩ := by simp [sea,Peak.stop]

noncomputable def stations (a : Peak) (l : List Peak) (b : Peak) : List Stop :=
  a.stop :: (l.map Peak.stop ++ [b.stop])

theorem stops_eq (r : Route) :
    r.stops = stations (sea r.start) r.peaks (sea r.finish) := by
  simp only [stations, Route.stops, stop_sea]

theorem runs (a b : Peak) (l : List Peak) :
    (stations a l b).IsChain (Allowed speeds) ↔ (path Prod.mk a l b).all run = true := by
  induction l generalizing a with
  | nil => simp [stations, path, run, allowed_iff]
  | cons x xs ih =>
    change (a.stop :: stations x xs b).IsChain _ ↔ (path Prod.mk a (x :: xs) b).all _ = _
    unfold stations at ih ⊢
    simp only [List.isChain_cons_cons, ih, allowed_iff, path, List.all_cons, run, Bool.and_eq_true]

theorem legs_eq (r : Route) : r.stops.IsChain (Allowed speeds) ↔ (legs r).all run = true := by
  rw [stops_eq, runs, legs]

theorem time_path (a b : Peak) (l : List Peak) :
    (((stations a l b).zip (stations a l b).tail).map
      fun e => legSeconds speeds e.1 e.2).sum =
    125/4 * (((path Prod.mk a l b).map actual).map value).sum +
      375/4 * ((b.c : ℝ) - a.c) := by
  induction l generalizing a with
  | nil => simp [stations, path, actual, leg_eq]
  | cons x xs ih =>
    change legSeconds speeds a.stop x.stop +
        (((stations x xs b).zip (stations x xs b).tail).map
          fun e => legSeconds speeds e.1 e.2).sum = _
    rw [ih,leg_eq,path]
    simp only [List.map_cons,List.sum_cons,actual]
    ring

theorem time_eq (r : Route) :
    seconds speeds r = 125/4 * (((legs r).map actual).map value).sum := by
  unfold seconds legs
  rw [stops_eq,time_path]
  simp only [sea,Nat.cast_zero,sub_self,mul_zero,add_zero]

theorem compressed_path (a b : Peak) (l : List Peak) :
    (path Prod.mk a l b).map compressed = path edge (code a) (l.map code) (code b) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [path, List.map_cons, ih, compressed]

theorem compressed_eq (r : Route) : (legs r).map compressed = tour (r.peaks.map code) := by
  rw [legs,compressed_path,code_sea,code_sea,tour]

theorem perm_sites {r : Route} (h : Valid speeds r) : r.peaks.Perm sites :=
  (List.perm_ext_iff_of_nodup h.2.2.1 sites_nd).mpr fun p =>
    (h.2.2.2.1 p).trans mem_sites.symm

theorem perm_codes {r : Route} (h : Valid speeds r) : (r.peaks.map code).Perm vertices :=
  codes ▸ (perm_sites h).map code

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem winning_valid : Valid speeds winningRoute := by
  have hp : winningRoute.peaks.Perm sites := by
    apply List.isPerm_iff.mp
    decide +kernel
  refine ⟨?_,?_,hp.nodup_iff.mpr sites_nd,fun p => hp.mem_iff.trans mem_sites, ?_⟩
  · unfold Shore
    decide +kernel
  · unfold Shore
    decide +kernel
  · apply (legs_eq _).mpr
    decide +kernel

theorem winning_time :
    seconds speeds winningRoute = 125/4 * ((first.map key).map value).sum := by
  have h : (legs winningRoute).map actual = first.map key := by decide +kernel
  rw [time_eq, h]

end Ritangle2022.Proof
