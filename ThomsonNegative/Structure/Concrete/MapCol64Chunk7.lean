import ThomsonNegative.Structure.Concrete.MapKernel

namespace ThomsonNegative.Structure.Concrete.MapKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem col64_chunk7 : chunkCheck 64 7=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.MapKernel
