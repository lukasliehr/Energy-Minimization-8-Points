import ThomsonNegative.Certificate.Correction.q07.BlockData


namespace ThomsonNegative.Certificate.Correction.q07
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem floor7_10_checked : rowCheckAt 384 11 majorant7 weight7 10=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.q07
