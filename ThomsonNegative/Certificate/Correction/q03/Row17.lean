import ThomsonNegative.Certificate.Correction.q03.Input
import ThomsonNegative.Certificate.Correction.SourceData04


namespace ThomsonNegative.Certificate.Correction.q03
open ThomsonNegative.Compact.Packed
open ThomsonNegative.Certificate
open ThomsonNegative.Certificate.Correction
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

noncomputable def norm17 : Nat := 0x2
noncomputable def inverse17 : TM := ⟨(nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), 0x4, true⟩
theorem inverse17_checked : sameTM (denominatorInverse context argument Source.r17d norm17) inverse17=true := by decide +kernel
theorem norm17_positive : 0 < norm17 := by decide +kernel
noncomputable def columns17 : List Nat := [0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, (nat_lit 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014), 0x1, (nat_lit 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006)]
theorem columns17_checked : allBelowC 68 (fun j => let M := ratioTM context argument inverse17 (Source.r17n j) norm17 1; M.ok && Nat.beq (rangeX context M) (columns17.getD j 0))=true := by decide +kernel
noncomputable def center17_0 : Nat := (nat_lit 0x9131536cf668c50dd7ddcf0a1aaa77ffffffffffffffffffffffffffffffffffffffffffffffffffff014e01000)
noncomputable def model17_0 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4898a9b67b346286ebeee7850d553bffffffffffffffffffffffffffffffffffffffffffffffffffff8), (nat_lit 0xb767564984cb9d791411187af2aac400000000000000000000000000000000000000000000000000008), (nat_lit 0xb767564984cb9d791411187af2aac400000000000000000000000000000000000000000000000000008), 0x4, true⟩
noncomputable def center17_1 : Nat := (nat_lit 0xd8aca671323ac359b92cec4e7822affffffffffffffffffffffffffffffffffffffffffffffffffffe214e01000)
noncomputable def model17_1 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6c565338991d61acdc9676273c1157ffffffffffffffffffffffffffffffffffffffffffffffffffff1), (nat_lit 0x93a9acc766e29e53236989d8c3eea80000000000000000000000000000000000000000000000000000f), (nat_lit 0x93a9acc766e29e53236989d8c3eea80000000000000000000000000000000000000000000000000000f), 0x4, true⟩
noncomputable def center17_2 : Nat := (nat_lit 0x74dc36af697c39f1fe19fe2ad38757ffffffffffffffffffffffffffffffffffffffffffffffffffffc14d01000)
noncomputable def model17_2 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffba6e1b57b4be1cf8ff0cff1569c3abffffffffffffffffffffffffffffffffffffffffffffffffffffe), (nat_lit 0x4591e4a84b41e30700f300ea963c5400000000000000000000000000000000000000000000000000002), (nat_lit 0x4591e4a84b41e30700f300ea963c5400000000000000000000000000000000000000000000000000002), 0x4, true⟩
noncomputable def center17_3 : Nat := (nat_lit 0x6deee7db73148f0404e86f1eef9d83fffffffffffffffffffffffffffffffffffffffffffffffffffff614f01000)
noncomputable def model17_3 : TM := ⟨(nat_lit 0x16f773edb98a47820274378f77cec1fffffffffffffffffffffffffffffffffffffffffffffffffffffb), (nat_lit 0x16f773edb98a47820274378f77cec1fffffffffffffffffffffffffffffffffffffffffffffffffffffb), (nat_lit 0x16f773edb98a47820274378f77cec1fffffffffffffffffffffffffffffffffffffffffffffffffffffb), 0x4, true⟩
noncomputable def center17_4 : Nat := (nat_lit 0x1c55cf86edff6fceaadb14abc5b946fffffffffffffffffffffffffffffffffffffffffffffffffffff214d01000)
noncomputable def model17_4 : TM := ⟨(nat_lit 0x62ae7c376ffb7e7556d8a55e2dca37ffffffffffffffffffffffffffffffffffffffffffffffffffff9), (nat_lit 0x62ae7c376ffb7e7556d8a55e2dca37ffffffffffffffffffffffffffffffffffffffffffffffffffff9), (nat_lit 0x62ae7c376ffb7e7556d8a55e2dca37ffffffffffffffffffffffffffffffffffffffffffffffffffff9), 0x4, true⟩
noncomputable def center17_5 : Nat := (nat_lit 0x3681ae247f65ada782f91fe496858200000000000000000000000000000000000000000000000000000415001000)
noncomputable def model17_5 : TM := ⟨(nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb40d7123fb2d6d3c17c8ff24b42c1000000000000000000000000000000000000000000000000000002), (nat_lit 0x24bf28edc04d292c3e83700db4bd3efffffffffffffffffffffffffffffffffffffffffffffffffffffe), (nat_lit 0x24bf28edc04d292c3e83700db4bd3efffffffffffffffffffffffffffffffffffffffffffffffffffffe), 0x4, true⟩
noncomputable def center17_6 : Nat := (nat_lit 0x3c90f9e98c4c3802dd5ed20b230f00000000000000000000000000000000000000000000000000000a14901000)
noncomputable def model17_6 : TM := ⟨(nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9e487cf4c6261c016eaf69059187800000000000000000000000000000000000000000000000000005), (nat_lit 0x61b7830b39d9e3fe915096fa6e787ffffffffffffffffffffffffffffffffffffffffffffffffffffb), (nat_lit 0x61b7830b39d9e3fe915096fa6e787ffffffffffffffffffffffffffffffffffffffffffffffffffffb), 0x4, true⟩
noncomputable def center17_7 : Nat := (nat_lit 0x76fbfd6fecb6209d61af1e1baeb9c400000000000000000000000000000000000000000000000000000414f01000)
noncomputable def model17_7 : TM := ⟨(nat_lit 0x1b7dfeb7f65b104eb0d78f0dd75ce2000000000000000000000000000000000000000000000000000002), (nat_lit 0x1b7dfeb7f65b104eb0d78f0dd75ce2000000000000000000000000000000000000000000000000000002), (nat_lit 0x1b7dfeb7f65b104eb0d78f0dd75ce2000000000000000000000000000000000000000000000000000002), 0x4, true⟩
noncomputable def center17_8 : Nat := (nat_lit 0x885be328a92e5f94563761f07a717ffffffffffffffffffffffffffffffffffffffffffffffffffffc14c01000)
noncomputable def model17_8 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc442df19454972fca2b1bb0f83d38bffffffffffffffffffffffffffffffffffffffffffffffffffffe), (nat_lit 0x3bbd20e6bab68d035d4e44f07c2c7400000000000000000000000000000000000000000000000000002), (nat_lit 0x3bbd20e6bab68d035d4e44f07c2c7400000000000000000000000000000000000000000000000000002), 0x4, true⟩
noncomputable def center17_9 : Nat := (nat_lit 0x174caf1d18ea2c237420c881a940b00000000000000000000000000000000000000000000000000000014d01000)
noncomputable def model17_9 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ba6578e8c751611ba106440d4a05800000000000000000000000000000000000000000000000000000), (nat_lit 0x7459a871738ae9ee45ef9bbf2b5fa800000000000000000000000000000000000000000000000000000), (nat_lit 0x7459a871738ae9ee45ef9bbf2b5fa800000000000000000000000000000000000000000000000000000), 0x4, true⟩
noncomputable def center17_10 : Nat := (nat_lit 0x3ea67cb763f07cd54cd40bb47ff1b80000000000000000000000000000000000000000000000000000614c01000)
noncomputable def model17_10 : TM := ⟨(nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdf533e5bb1f83e6aa66a05da3ff8dc00000000000000000000000000000000000000000000000000003), (nat_lit 0x20acc1a44e07c1955995fa25c00723ffffffffffffffffffffffffffffffffffffffffffffffffffffd), (nat_lit 0x20acc1a44e07c1955995fa25c00723ffffffffffffffffffffffffffffffffffffffffffffffffffffd), 0x4, true⟩
noncomputable def centers17 : Nat → Nat
  | 0 => center17_0
  | 1 => center17_1
  | 2 => center17_2
  | 3 => center17_3
  | 4 => center17_4
  | 5 => center17_5
  | 6 => center17_6
  | 7 => center17_7
  | 8 => center17_8
  | 9 => center17_9
  | 10 => center17_10
  | _ => 0x100000
noncomputable def models17 : Nat → TM
  | 0 => model17_0
  | 1 => model17_1
  | 2 => model17_2
  | 3 => model17_3
  | 4 => model17_4
  | 5 => model17_5
  | 6 => model17_6
  | 7 => model17_7
  | 8 => model17_8
  | 9 => model17_9
  | 10 => model17_10
  | _ => zeroTM
theorem centers17_checked : allBelowC 11 (fun k => sameTM (ratioTM context argument inverse17 (centers17 k) norm17 (Nat.pow 2 384)) (models17 k))=true := by decide +kernel
end ThomsonNegative.Certificate.Correction.q03
