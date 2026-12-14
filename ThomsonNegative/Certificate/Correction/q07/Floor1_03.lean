import ThomsonNegative.Certificate.Correction.q07.BlockData


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem floor1_3_checked : rowCheckAt 384 5 majorant1 weight1 3=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.q07
