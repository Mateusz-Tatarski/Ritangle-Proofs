import GlobalOptimality.PriceData
import GlobalOptimality.WeightedIntervals

/-! # Contents of the finite comparisons

The lists in these equations are the witnesses of the coverage and
face estimates themselves. The counts refer to the Lean partitions.
-/
namespace GlobalOptimality
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Cells.WeightedCases

/-- The direct and weighted intervals cover the full gap between the
critical bound 581/64 and 100 in units of 1/4096. -/
theorem inventory :
    strips.length = 128 ∧ rows.length = 195 ∧
    spans (patched strips rows) 37184 409600 = true ∧
    strips.all Strip.test = true ∧ ∀ w ∈ rows, w.Verified :=
  ⟨by decide +kernel,by decide +kernel,complete,direct,checked⟩

end Cells.WeightedCases

namespace Prices

def Region.rectangles (d : Region) : ℕ := (d.rows.map (·.columns.length)).sum

/-- The capacity, the lower bound in thousandths, the large-radius
cutoff, the two endpoints of 4q, the row count and rectangle count. -/
def Region.summary (d : Region) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (d.band.k,d.band.S,d.band.upper,d.lo/65536,d.hi/65536,d.rows.length,d.rectangles)

theorem region_inventory :
    regions.map Region.summary = [
      (4,707,460,38,50,22,48),
      (4,707,460,529,784,1,1),
      (4,707,345,50,784,125,341),
      (5,1000,235,38,3600,114,264),
      (6,1118,235,38,50,9,16),
      (6,1118,190,50,2304,115,260),
      (7,1250,135,38,1156,75,129),
      (9,1408,95,38,576,63,63)] ∧
    regions.all (fun d => d.lo % 65536 == 0 && d.hi % 65536 == 0) = true := by
  constructor
  · rfl
  · decide +kernel

def allRows : List Row := regions.flatMap Region.rows

def Row.discCount (r : Row) : Bool := match r.source with
  | .disc .. => true
  | _ => false

def Row.faceCount (r : Row) : Bool := match r.source with
  | .refined .. => true
  | _ => false

def Row.ratioCount (r : Row) : Bool := match r.source with
  | .ratio .. => true
  | _ => false

/-- All the stated totals use the same lists as the proof of Tables. -/
theorem inventory :
    allRows.length = 524 ∧ (allRows.map (·.columns.length)).sum = 1122 ∧
    (allRows.filter Row.discCount).length = 376 ∧
    (allRows.filter Row.faceCount).length = 142 ∧
    (allRows.filter Row.ratioCount).length = 6 ∧
    ∀ d ∈ regions, Complete d.band d.lo d.hi ∧ ∀ r ∈ d.rows, r.verified d.band := by
  refine ⟨?_,?_,?_,?_,?_,fun d _ => ⟨d.complete,d.checked⟩⟩ <;> decide +kernel

end Prices
end
end GlobalOptimality
