import ThomsonNegative.Structure.Concrete.MapKernel

namespace ThomsonNegative.Structure.Concrete.MapKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem col30_chunk4 : chunkCheck 30 4=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.MapKernel
