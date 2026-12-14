import ThomsonNegative.Structure.Concrete.MapKernel

namespace ThomsonNegative.Structure.Concrete.MapKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem col50_chunk4 : chunkCheck 50 4=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.MapKernel
