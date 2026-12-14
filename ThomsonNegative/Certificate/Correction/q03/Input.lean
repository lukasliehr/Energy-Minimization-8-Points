import ThomsonNegative.Certificate.Correction.CenterKernel
import ThomsonNegative.Certificate.StoredKernel
import ThomsonNegative.Compact.Target.Cells.Q03
import ThomsonNegative.Certificate.Cells.q03.ResidualData


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Compact.Packed
open ThomsonNegative.Certificate
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

noncomputable def argument : TM := ⟨(nat_lit 0x3b99e600d417fac9a3df106b7adbaeb2bbbd19dcb9c3b5c216ded03e241192e4ce4e4a80cfc67b3cd9cb4ed78f58c0), (nat_lit 0x3b99e600d417fac9a3df106b7adbaeb2bbbd19dcb9c3b5c216ded03e241192e4ce4e4a80cfc67b3cd9cb4ed78f58c0), (nat_lit 0x3b99e600d417fac9a3df106b7adbaeb2bbbd19dcb9c3b5c216ded03e241192e4ce4e4a80cfc67b3cd9cb4ed78f58c0), (nat_lit 0x3889f3de2368f60f6e02a5b83edc0add3ed785efbda90d215d3f6861789c8a168a56efdcce0af1a64b18971473452a), true⟩
noncomputable def heightBall : TM := collapseAt sourceContext context false (nat_lit 0x533b99e600d417fac9a3df106b7adbaeb2bbbd19dcb9c3b5c216ded03e241192e4ce4e4a80cfc67b3cd9cb4ed78f58c0) Compact.Target.Cells.Q03.data.heightCheckpoint
noncomputable def argumentComputed : TM := refresh context (addC context true (nat_lit 0x530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1 heightBall)
theorem argument_checked : sameTM argumentComputed argument=true := by decide +kernel
noncomputable def residual (j : Nat) : TM := (ThomsonNegative.Certificate.Cells.q03.residualCheckpoint).getD j zeroTM
end ThomsonNegative.Certificate.Correction.q03
