import ThomsonNegative.Certificate.Correction.q03.Input
import ThomsonNegative.Certificate.Correction.SourceData03


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Compact.Packed
open ThomsonNegative.Certificate
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

noncomputable def norm12 : Nat := 0x2
noncomputable def inverse12 : TM := ⟨(nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), 0x4, true⟩
theorem inverse12_checked : sameTM (denominatorInverse context argument Source.r12d norm12) inverse12=true := by decide +kernel
theorem norm12_positive : 0 < norm12 := by decide +kernel
noncomputable def columns12 : List Nat := [0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, (nat_lit 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014), (nat_lit 0x3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010), (nat_lit 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006)]
theorem columns12_checked : allBelowC 68 (fun j => let M := ratioTM context argument inverse12 (Source.r12n j) norm12 1; M.ok && Nat.beq (rangeX context M) (columns12.getD j 0))=true := by decide +kernel
noncomputable def center12_0 : Nat := (nat_lit 0xe9c1edb3a5ca1cc99f1a1da2a942dfffffffffffffffffffffffffffffffffffffffffffffffffffff414e01000)
noncomputable def model12_0 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff74e0f6d9d2e50e64cf8d0ed154a16fffffffffffffffffffffffffffffffffffffffffffffffffffffa), (nat_lit 0x8b1f09262d1af19b3072f12eab5e9000000000000000000000000000000000000000000000000000006), (nat_lit 0x8b1f09262d1af19b3072f12eab5e9000000000000000000000000000000000000000000000000000006), 0x4, true⟩
noncomputable def center12_1 : Nat := (nat_lit 0xab7e5f058642deb673f64ce34db7ffffffffffffffffffffffffffffffffffffffffffffffffffffea14d01000)
noncomputable def model12_1 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff855bf2f82c3216f5b39fb2671a6dbfffffffffffffffffffffffffffffffffffffffffffffffffffff5), (nat_lit 0x7aa40d07d3cde90a4c604d98e592400000000000000000000000000000000000000000000000000000b), (nat_lit 0x7aa40d07d3cde90a4c604d98e592400000000000000000000000000000000000000000000000000000b), 0x4, true⟩
noncomputable def center12_2 : Nat := (nat_lit 0x2ba6580d52c2680da31059c888659fffffffffffffffffffffffffffffffffffffffffffffffffffffc14c01000)
noncomputable def model12_2 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd5d32c06a9613406d1882ce44432cfffffffffffffffffffffffffffffffffffffffffffffffffffffe), (nat_lit 0x2a2cd3f9569ecbf92e77d31bbbcd3000000000000000000000000000000000000000000000000000002), (nat_lit 0x2a2cd3f9569ecbf92e77d31bbbcd3000000000000000000000000000000000000000000000000000002), 0x4, true⟩
noncomputable def center12_3 : Nat := (nat_lit 0x630df8e20570060315d581208c529ffffffffffffffffffffffffffffffffffffffffffffffffffffff614f01000)
noncomputable def model12_3 : TM := ⟨(nat_lit 0x1186fc7102b803018aeac09046294ffffffffffffffffffffffffffffffffffffffffffffffffffffffb), (nat_lit 0x1186fc7102b803018aeac09046294ffffffffffffffffffffffffffffffffffffffffffffffffffffffb), (nat_lit 0x1186fc7102b803018aeac09046294ffffffffffffffffffffffffffffffffffffffffffffffffffffffb), 0x4, true⟩
noncomputable def center12_4 : Nat := (nat_lit 0x79caba44ec720a8f8a59845fce8ebfffffffffffffffffffffffffffffffffffffffffffffffffffff814b01000)
noncomputable def model12_4 : TM := ⟨(nat_lit 0x1ce55d2276390547c52cc22fe7475fffffffffffffffffffffffffffffffffffffffffffffffffffffc), (nat_lit 0x1ce55d2276390547c52cc22fe7475fffffffffffffffffffffffffffffffffffffffffffffffffffffc), (nat_lit 0x1ce55d2276390547c52cc22fe7475fffffffffffffffffffffffffffffffffffffffffffffffffffffc), 0x4, true⟩
noncomputable def center12_5 : Nat := (nat_lit 0xbbf8ff71d0bfdab0b94592c31b38ffffffffffffffffffffffffffffffffffffffffffffffffffffffe14f01000)
noncomputable def model12_5 : TM := ⟨(nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe5dfc7fb8e85fed585ca2c9618d9c7ffffffffffffffffffffffffffffffffffffffffffffffffffffff), (nat_lit 0x1a203804717a012a7a35d369e72638000000000000000000000000000000000000000000000000000001), (nat_lit 0x1a203804717a012a7a35d369e72638000000000000000000000000000000000000000000000000000001), 0x4, true⟩
noncomputable def center12_6 : Nat := (nat_lit 0xdb05717aefe458652d3ac66c271400000000000000000000000000000000000000000000000000000a14801000)
noncomputable def model12_6 : TM := ⟨(nat_lit 0x2d82b8bd77f22c32969d6336138a000000000000000000000000000000000000000000000000000005), (nat_lit 0x2d82b8bd77f22c32969d6336138a000000000000000000000000000000000000000000000000000005), (nat_lit 0x2d82b8bd77f22c32969d6336138a000000000000000000000000000000000000000000000000000005), 0x4, true⟩
noncomputable def center12_7 : Nat := (nat_lit 0x69367b1254d47a15164a929303ec2000000000000000000000000000000000000000000000000000000414f01000)
noncomputable def model12_7 : TM := ⟨(nat_lit 0x149b3d892a6a3d0a8b25494981f610000000000000000000000000000000000000000000000000000002), (nat_lit 0x149b3d892a6a3d0a8b25494981f610000000000000000000000000000000000000000000000000000002), (nat_lit 0x149b3d892a6a3d0a8b25494981f610000000000000000000000000000000000000000000000000000002), 0x4, true⟩
noncomputable def center12_8 : Nat := (nat_lit 0x1665c3593b82416e2e5fc0a5c19c5fffffffffffffffffffffffffffffffffffffffffffffffffffffc14b01000)
noncomputable def model12_8 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeb32e1ac9dc120b7172fe052e0ce2fffffffffffffffffffffffffffffffffffffffffffffffffffffe), (nat_lit 0x14cd1e53623edf48e8d01fad1f31d000000000000000000000000000000000000000000000000000002), (nat_lit 0x14cd1e53623edf48e8d01fad1f31d000000000000000000000000000000000000000000000000000002), 0x4, true⟩
noncomputable def center12_9 : Nat := (nat_lit 0x4277f20b928cac40c08ba0e29c5f800000000000000000000000000000000000000000000000000000a14d01000)
noncomputable def model12_9 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa13bf905c94656206045d0714e2fc000000000000000000000000000000000000000000000000000005), (nat_lit 0x5ec406fa36b9a9df9fba2f8eb1d03fffffffffffffffffffffffffffffffffffffffffffffffffffffb), (nat_lit 0x5ec406fa36b9a9df9fba2f8eb1d03fffffffffffffffffffffffffffffffffffffffffffffffffffffb), 0x4, true⟩
noncomputable def center12_10 : Nat := (nat_lit 0x7ff104b2871be9d7516d34de5bb200000000000000000000000000000000000000000000000000000014b01000)
noncomputable def model12_10 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3ff88259438df4eba8b69a6f2dd9000000000000000000000000000000000000000000000000000000), (nat_lit 0x1c0077da6bc720b1457496590d227000000000000000000000000000000000000000000000000000000), (nat_lit 0x1c0077da6bc720b1457496590d227000000000000000000000000000000000000000000000000000000), 0x4, true⟩
noncomputable def centers12 : Nat → Nat
  | 0 => center12_0
  | 1 => center12_1
  | 2 => center12_2
  | 3 => center12_3
  | 4 => center12_4
  | 5 => center12_5
  | 6 => center12_6
  | 7 => center12_7
  | 8 => center12_8
  | 9 => center12_9
  | 10 => center12_10
  | _ => 0x100000
noncomputable def models12 : Nat → TM
  | 0 => model12_0
  | 1 => model12_1
  | 2 => model12_2
  | 3 => model12_3
  | 4 => model12_4
  | 5 => model12_5
  | 6 => model12_6
  | 7 => model12_7
  | 8 => model12_8
  | 9 => model12_9
  | 10 => model12_10
  | _ => zeroTM
theorem centers12_checked : allBelowC 11 (fun k => sameTM (ratioTM context argument inverse12 (centers12 k) norm12 (Nat.pow 2 384)) (models12 k))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.q03
