import ThomsonNegative.Structure.Concrete.BasisKernel

namespace ThomsonNegative.Structure.Concrete.BasisKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem block4_row0 : rowCheck 4 0 2=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.BasisKernel
