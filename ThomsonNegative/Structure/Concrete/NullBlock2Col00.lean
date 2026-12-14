import ThomsonNegative.Structure.Concrete.NullKernel

namespace ThomsonNegative.Structure.Concrete.NullKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem null2_col0 : nullColumnCheck 2 0=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.NullKernel
