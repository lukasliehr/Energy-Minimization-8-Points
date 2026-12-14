import ThomsonNegative.Structure.Factored.high14.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.high14
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 7 to 13 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_7_13 : ThomsonNegative.Structure.Exact.allBelow 7 (fun j => columnCheck (Nat.add 7 j))=true := by decide +kernel
theorem column_7 : columnCheck 7=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 7 j)) columns_7_13 0 (by decide)
theorem column_8 : columnCheck 8=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 7 j)) columns_7_13 1 (by decide)
theorem column_9 : columnCheck 9=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 7 j)) columns_7_13 2 (by decide)
theorem column_10 : columnCheck 10=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 7 j)) columns_7_13 3 (by decide)
theorem column_11 : columnCheck 11=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 7 j)) columns_7_13 4 (by decide)
theorem column_12 : columnCheck 12=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 7 j)) columns_7_13 5 (by decide)
theorem column_13 : columnCheck 13=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 7 j)) columns_7_13 6 (by decide)
end ThomsonNegative.Structure.Factored.high14
