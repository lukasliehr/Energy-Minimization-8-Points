import ThomsonNegative.Structure.Concrete.MapKernel

namespace ThomsonNegative.Structure.Concrete.MapKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem col4_chunk6 : chunkCheck 4 6=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.MapKernel
