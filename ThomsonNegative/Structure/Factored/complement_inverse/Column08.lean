import ThomsonNegative.Structure.Factored.complement_inverse.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.complement_inverse
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 8 to 14 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_8_14 : ThomsonNegative.Structure.Exact.allBelow 7 (fun j => columnCheck (Nat.add 8 j))=true := by decide +kernel
theorem column_8 : columnCheck 8=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 8 j)) columns_8_14 0 (by decide)
theorem column_9 : columnCheck 9=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 8 j)) columns_8_14 1 (by decide)
theorem column_10 : columnCheck 10=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 8 j)) columns_8_14 2 (by decide)
theorem column_11 : columnCheck 11=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 8 j)) columns_8_14 3 (by decide)
theorem column_12 : columnCheck 12=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 8 j)) columns_8_14 4 (by decide)
theorem column_13 : columnCheck 13=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 8 j)) columns_8_14 5 (by decide)
theorem column_14 : columnCheck 14=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 7 (fun j => columnCheck (Nat.add 8 j)) columns_8_14 6 (by decide)
end ThomsonNegative.Structure.Factored.complement_inverse
