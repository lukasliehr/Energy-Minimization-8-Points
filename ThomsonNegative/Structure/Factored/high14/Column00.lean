import ThomsonNegative.Structure.Factored.high14.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.high14
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 0 to 6 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_0_6 : ThomsonNegative.Structure.Exact.allBelow 7 (fun j => columnCheck (Nat.add 0 j))=true := by decide +kernel
theorem column_0 : columnCheck 0=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 0 j)) columns_0_6 0 (by decide)
theorem column_1 : columnCheck 1=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 0 j)) columns_0_6 1 (by decide)
theorem column_2 : columnCheck 2=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 0 j)) columns_0_6 2 (by decide)
theorem column_3 : columnCheck 3=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 0 j)) columns_0_6 3 (by decide)
theorem column_4 : columnCheck 4=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 0 j)) columns_0_6 4 (by decide)
theorem column_5 : columnCheck 5=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 0 j)) columns_0_6 5 (by decide)
theorem column_6 : columnCheck 6=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 0 j)) columns_0_6 6 (by decide)
end ThomsonNegative.Structure.Factored.high14
