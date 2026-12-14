import ThomsonNegative.Structure.Concrete.MapKernel

namespace ThomsonNegative.Structure.Concrete.MapKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem col23_chunk5 : chunkCheck 23 5=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.MapKernel
