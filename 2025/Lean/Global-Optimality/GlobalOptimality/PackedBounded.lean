import GlobalOptimality.Packed7580
import GlobalOptimality.Packed80
import GlobalOptimality.Packed90
import GlobalOptimality.Packed100
import GlobalOptimality.Packed120
import GlobalOptimality.Packed150
import GlobalOptimality.Packed200
import GlobalOptimality.Packed300
import GlobalOptimality.Packed400
import GlobalOptimality.Packed500
import GlobalOptimality.Packed600
import GlobalOptimality.Packed750

namespace GlobalOptimality.MeshCount.Packed

/-- The translated-disc discrepancy bound on the complete bounded range. -/
theorem bounded {R : ℝ} (hR : 75 ≤ R) (hR' : R ≤ 900) :
    SiteCap R (3.141592 * R^2 + 0.54*R) := by
  by_cases h1 : R < 80
  · exact bound_75_80 hR h1.le
  by_cases h2 : R < 90
  · exact bound_80_90 (le_of_not_gt h1) h2.le
  by_cases h3 : R < 100
  · exact bound_90_100 (le_of_not_gt h2) h3.le
  by_cases h4 : R < 120
  · exact bound_100_120 (le_of_not_gt h3) h4.le
  by_cases h5 : R < 150
  · exact bound_120_150 (le_of_not_gt h4) h5.le
  by_cases h6 : R < 200
  · exact bound_150_200 (le_of_not_gt h5) h6.le
  by_cases h7 : R < 300
  · exact bound_200_300 (le_of_not_gt h6) h7.le
  by_cases h8 : R < 400
  · exact bound_300_400 (le_of_not_gt h7) h8.le
  by_cases h9 : R < 500
  · exact bound_400_500 (le_of_not_gt h8) h9.le
  by_cases h10 : R < 600
  · exact bound_500_600 (le_of_not_gt h9) h10.le
  by_cases h11 : R < 750
  · exact bound_600_750 (le_of_not_gt h10) h11.le
  exact bound_750_900 (le_of_not_gt h11) hR'

end GlobalOptimality.MeshCount.Packed
