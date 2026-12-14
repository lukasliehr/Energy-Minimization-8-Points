import ThomsonNegative.Structure.Factored.scalar_zero_jets.Config
import ThomsonNegative.Structure.Packed.AllBelowAt

namespace ThomsonNegative.Structure.Factored.scalar_zero_jets
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- the columns 24 to 35 in one declaration (`tools/pilot/negcolumns.py`) -/
theorem columns_24_35 : ThomsonNegative.Structure.Exact.allBelow 12 (fun j => columnCheck (Nat.add 24 j))=true := by decide +kernel
theorem column_24 : columnCheck 24=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 0 (by decide)
theorem column_25 : columnCheck 25=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 1 (by decide)
theorem column_26 : columnCheck 26=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 2 (by decide)
theorem column_27 : columnCheck 27=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 3 (by decide)
theorem column_28 : columnCheck 28=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 4 (by decide)
theorem column_29 : columnCheck 29=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 5 (by decide)
theorem column_30 : columnCheck 30=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 6 (by decide)
theorem column_31 : columnCheck 31=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 7 (by decide)
theorem column_32 : columnCheck 32=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 8 (by decide)
theorem column_33 : columnCheck 33=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 9 (by decide)
theorem column_34 : columnCheck 34=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 10 (by decide)
theorem column_35 : columnCheck 35=true :=
  ThomsonNegative.Structure.Exact.allBelow_at 12 (fun j => columnCheck (Nat.add 24 j)) columns_24_35 11 (by decide)
end ThomsonNegative.Structure.Factored.scalar_zero_jets
