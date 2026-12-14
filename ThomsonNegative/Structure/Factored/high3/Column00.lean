import ThomsonNegative.Structure.Factored.high3.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.high3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 0 to 2 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_0_2 : ThomsonNegative.Structure.Exact.allBelow 3 (fun j => columnCheck (Nat.add 0 j))=true := by decide +kernel
theorem column_0 : columnCheck 0=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 3 (fun j => columnCheck (Nat.add 0 j)) columns_0_2 0 (by decide)
theorem column_1 : columnCheck 1=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 3 (fun j => columnCheck (Nat.add 0 j)) columns_0_2 1 (by decide)
theorem column_2 : columnCheck 2=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 3 (fun j => columnCheck (Nat.add 0 j)) columns_0_2 2 (by decide)
end ThomsonNegative.Structure.Factored.high3
