import ThomsonNegative.Structure.Concrete.MapKernel

namespace ThomsonNegative.Structure.Concrete.MapKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem col41_chunk3 : chunkCheck 41 3=true := by decide +kernel
end ThomsonNegative.Structure.Concrete.MapKernel
