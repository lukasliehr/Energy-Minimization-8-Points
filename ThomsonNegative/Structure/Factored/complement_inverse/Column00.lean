import ThomsonNegative.Structure.Factored.complement_inverse.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.complement_inverse
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 0 to 7 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_0_7 : ThomsonNegative.Structure.Exact.allBelow 8 (fun j => columnCheck (Nat.add 0 j))=true := by decide +kernel
theorem column_0 : columnCheck 0=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 0 (by decide)
theorem column_1 : columnCheck 1=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 1 (by decide)
theorem column_2 : columnCheck 2=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 2 (by decide)
theorem column_3 : columnCheck 3=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 3 (by decide)
theorem column_4 : columnCheck 4=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 4 (by decide)
theorem column_5 : columnCheck 5=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 5 (by decide)
theorem column_6 : columnCheck 6=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 6 (by decide)
theorem column_7 : columnCheck 7=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 8 (fun j => columnCheck (Nat.add 0 j)) columns_0_7 7 (by decide)
end ThomsonNegative.Structure.Factored.complement_inverse
