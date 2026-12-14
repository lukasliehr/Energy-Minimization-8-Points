import ThomsonNegative.Structure.Factored.scalar_zero_jets.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.scalar_zero_jets
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 12 to 23 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_12_23 : ThomsonNegative.Structure.Exact.allBelow 12 (fun j => columnCheck (Nat.add 12 j))=true := by decide +kernel
theorem column_12 : columnCheck 12=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 0 (by decide)
theorem column_13 : columnCheck 13=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 1 (by decide)
theorem column_14 : columnCheck 14=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 2 (by decide)
theorem column_15 : columnCheck 15=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 3 (by decide)
theorem column_16 : columnCheck 16=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 4 (by decide)
theorem column_17 : columnCheck 17=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 5 (by decide)
theorem column_18 : columnCheck 18=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 6 (by decide)
theorem column_19 : columnCheck 19=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 7 (by decide)
theorem column_20 : columnCheck 20=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 8 (by decide)
theorem column_21 : columnCheck 21=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 9 (by decide)
theorem column_22 : columnCheck 22=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 10 (by decide)
theorem column_23 : columnCheck 23=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 12 j)) columns_12_23 11 (by decide)
end ThomsonNegative.Structure.Factored.scalar_zero_jets
