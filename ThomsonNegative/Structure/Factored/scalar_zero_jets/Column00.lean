import ThomsonNegative.Structure.Factored.scalar_zero_jets.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.scalar_zero_jets
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 0 to 11 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_0_11 : ThomsonNegative.Structure.Exact.allBelow 12 (fun j => columnCheck (Nat.add 0 j))=true := by decide +kernel
theorem column_0 : columnCheck 0=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 0 (by decide)
theorem column_1 : columnCheck 1=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 1 (by decide)
theorem column_2 : columnCheck 2=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 2 (by decide)
theorem column_3 : columnCheck 3=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 3 (by decide)
theorem column_4 : columnCheck 4=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 4 (by decide)
theorem column_5 : columnCheck 5=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 5 (by decide)
theorem column_6 : columnCheck 6=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 6 (by decide)
theorem column_7 : columnCheck 7=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 7 (by decide)
theorem column_8 : columnCheck 8=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 8 (by decide)
theorem column_9 : columnCheck 9=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 9 (by decide)
theorem column_10 : columnCheck 10=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 10 (by decide)
theorem column_11 : columnCheck 11=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 0 j)) columns_0_11 11 (by decide)
end ThomsonNegative.Structure.Factored.scalar_zero_jets
