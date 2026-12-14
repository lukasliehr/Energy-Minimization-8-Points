import ThomsonNegative.Structure.Concrete.NullKernel

namespace ThomsonNegative.Structure.Concrete.NullKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem source3_row0 : sourceRowCheck 3 0=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.NullKernel
