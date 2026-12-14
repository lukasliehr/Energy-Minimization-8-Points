import ThomsonNegative.Structure.Factored.Data
import ThomsonNegative.Structure.Packed.ChainKernel


namespace ThomsonNegative.Structure.Factored.DenData
open ThomsonNegative.Structure.Exact

noncomputable def factor_0 : Nat := 0x700202000
noncomputable def factor_1 : Nat := 0x1f00302000
noncomputable def factor_2 : Nat := 0x7d00402000
noncomputable def factor_3 : Nat := 0xb00202000
noncomputable def factor_4 : Nat := 0x1f6b700603000
noncomputable def factor_5 : Nat := 0x7af00403000
noncomputable def factor_6 : Nat := 0x215b100603000
noncomputable def factor_7 : Nat := 0x9e900403000
noncomputable def factor_8 : Nat := 0x10d16300703000
noncomputable def factor_9 : Nat := 0x7b549e300704000
noncomputable def factor_10 : Nat := 0x7f24ee300704000
noncomputable def factor_11 : Nat := (nat_lit 0x3ff8011393464b00b05000)
noncomputable def factor_12 : Nat := (nat_lit 0x80000017ffffac80007027ffb31c8022a9f7f40d58836185c73b1998a19eb0f4006dfccda2b424c7604c8c8f7b101c0d000)
noncomputable def factor_13 : Nat := (nat_lit 0x7fff80127fa57dec97793c62be8301007000)
noncomputable def factorWord (tblIdx : Nat) : Nat :=
  Bool.rec (oneRecord) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (factor_13) (factor_12) (Nat.blt tblIdx 13)) (Bool.rec (factor_11) (factor_10) (Nat.blt tblIdx 11)) (Nat.blt tblIdx 12)) (Bool.rec (Bool.rec (factor_9) (factor_8) (Nat.blt tblIdx 9)) (factor_7) (Nat.blt tblIdx 8)) (Nat.blt tblIdx 10)) (Bool.rec (Bool.rec (Bool.rec (factor_6) (factor_5) (Nat.blt tblIdx 6)) (Bool.rec (factor_4) (factor_3) (Nat.blt tblIdx 4)) (Nat.blt tblIdx 5)) (Bool.rec (Bool.rec (factor_2) (factor_1) (Nat.blt tblIdx 2)) (factor_0) (Nat.blt tblIdx 1)) (Nat.blt tblIdx 3)) (Nat.blt tblIdx 7)) (Nat.blt tblIdx 14)

noncomputable def node_0_0 : Nat := 0x1c00501000
noncomputable def node_0_1 : Nat := 0x1a6400702000
noncomputable def nodes_0 : Nat → Nat
  | 0 => node_0_0
  | 1 => node_0_1
  | _ => oneRecord
def factors_0 : Nat → Nat
  | 0 => 1
  | _ => 0
noncomputable def chain_0 : ProductChain := ⟨1,nodes_0,fun k => factorWord (factors_0 k),24,2,7⟩

noncomputable def node_1_0 : Nat := 0x3b0000e01000
noncomputable def node_1_1 : Nat := 0x8003b0000e02000
noncomputable def node_1_2 : Nat := 0x20008003b0000e03000
noncomputable def node_1_3 : Nat := (nat_lit 0x800040001ca01870001104000)
noncomputable def node_1_4 : Nat := (nat_lit 0x400008000106c0179006a30001305000)
noncomputable def node_1_5 : Nat := (nat_lit 0x1000002000003fe50080d801187800bf6007ca50001707000)
noncomputable def node_1_6 : Nat := (nat_lit 0x800000080000008001b0080036007f4ed0080d140094085002fa5600d72d30001c09000)
noncomputable def node_1_7 : Nat := (nat_lit 0x2000000100000007fff2803fff94020169200fe7d90076647805918bc00b0f0601572d30001d0a000)
noncomputable def node_1_8 : Nat := (nat_lit 0x20000000800000020001b0080000001ff49c00808dc00211b4a00621980030beac004052c002572d30001e0b000)
noncomputable def node_1_9 : Nat := (nat_lit 0x8000000100000001ffff28040001b008016c800ff44b001f8413004894ea004f8f680182a7f001550ee804572d30001f0c000)
noncomputable def node_1_10 : Nat := (nat_lit 0x400000008000000100006c01fffe5003ff4b7008074700103241801b399e0060cd36000e3b7001d8207c0129785004572d30001f0d000)
noncomputable def node_1_11 : Nat := (nat_lit 0x80000000800000007fffe50080005100800b13007fba7f007f7132008a55ca0055a60600d9af7e0011159900d0d915005fbc37008572d3000200e000)
noncomputable def node_1_12 : Nat := (nat_lit 0x4000000020000000100001b007fffca003ffd4f80200a1280100494d007a8db4004d2bf1000f7ed1001c899e500201e42005c4737801b492c8010572d3000210f000)
noncomputable def nodes_1 (tblIdx : Nat) : Nat :=
  Bool.rec (oneRecord) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (node_1_12) (node_1_11) (Nat.blt tblIdx 12)) (Bool.rec (node_1_10) (node_1_9) (Nat.blt tblIdx 10)) (Nat.blt tblIdx 11)) (Bool.rec (Bool.rec (node_1_8) (node_1_7) (Nat.blt tblIdx 8)) (node_1_6) (Nat.blt tblIdx 7)) (Nat.blt tblIdx 9)) (Bool.rec (Bool.rec (Bool.rec (node_1_5) (node_1_4) (Nat.blt tblIdx 5)) (node_1_3) (Nat.blt tblIdx 4)) (Bool.rec (Bool.rec (node_1_2) (node_1_1) (Nat.blt tblIdx 2)) (node_1_0) (Nat.blt tblIdx 1)) (Nat.blt tblIdx 3)) (Nat.blt tblIdx 6)) (Nat.blt tblIdx 13)
def factors_1 (tblIdx : Nat) : Nat :=
  cond (Nat.blt tblIdx 12) (cond (Nat.blt tblIdx 6) (cond (Nat.blt tblIdx 3) (cond (Nat.blt tblIdx 1) (3) (cond (Nat.blt tblIdx 2) (3) (2))) (cond (Nat.blt tblIdx 4) (2) (cond (Nat.blt tblIdx 5) (4) (4)))) (cond (Nat.blt tblIdx 9) (cond (Nat.blt tblIdx 7) (0) (cond (Nat.blt tblIdx 8) (0) (0))) (cond (Nat.blt tblIdx 10) (0) (cond (Nat.blt tblIdx 11) (0) (0))))) (0)
noncomputable def chain_1 : ProductChain := ⟨12,nodes_1,fun k => factorWord (factors_1 k),110,15,33⟩

noncomputable def node_2_0 : Nat := 0x3c000a01000
noncomputable def node_2_1 : Nat := 0x640d4000c02000
noncomputable def nodes_2 : Nat → Nat
  | 0 => node_2_0
  | 1 => node_2_1
  | _ => oneRecord
def factors_2 : Nat → Nat
  | 0 => 1
  | _ => 0
noncomputable def chain_2 : ProductChain := ⟨1,nodes_2,fun k => factorWord (factors_2 k),39,2,12⟩

noncomputable def node_3_0 : Nat := 0x1a800901000
noncomputable def node_3_1 : Nat := 0x563f800a02000
noncomputable def nodes_3 : Nat → Nat
  | 0 => node_3_0
  | 1 => node_3_1
  | _ => oneRecord
def factors_3 : Nat → Nat
  | 0 => 1
  | _ => 0
noncomputable def chain_3 : ProductChain := ⟨1,nodes_3,fun k => factorWord (factors_3 k),33,2,10⟩

noncomputable def node_4_0 : Nat := 0x6000701000
noncomputable def node_4_1 : Nat := 0x206000702000
noncomputable def node_4_2 : Nat := (nat_lit 0x200000001000000207ffffac0400038101ffecc701004553e07f40d58041b0c2e01cec66601433d61e04006dfc066d15a10131d81301191ef6200210e000)
noncomputable def node_4_3 : Nat := (nat_lit 0x1000000001fffffff0400000b207fffdd68100037f701ffc54ed0402d8f8607e38a97010e9b01a01a0d94e905d02529e01c9feaa81dbdbbff00f1be9cb047d9acea00230f000)
noncomputable def node_4_4 : Nat := (nat_lit 0x80000000020000000207fffffd102000014c607fffb26a02000bb57207feb706f0201c778e607df9b9cc021e269836069e15f9f02c2bba7c20342636aa03349adc56053cf5d410227406092002610000)
noncomputable def node_4_5 : Nat := (nat_lit 0x20000000000400000000207ffffffe60100000071001ffffef6b80400019360807ffe481ee01001713d0801ff05305d80408d60979c07be0b1cd20118e0534a0018aa90d9a8059fd1875a803e36aebda016e3489c080195d487fc80429b4669b2002b12000)
noncomputable def node_4_6 : Nat := (nat_lit 0x800000000001000000000081ffffffff8e04000000248207fffff98a40100000bf3fa01ffff025bc804001008f04807ff30b311c01008a3e163701fb2acce09404243805e23c0720347193c014598ca5bc200f0efcfd748071e4a588c280160100bd440196ec39780c818229706bce042c4fad04d2002f14000)
noncomputable def node_4_7 : Nat := (nat_lit 0x8000000000001ffffffffffe08000000003a01fffffffd9c408000000df6a01fffffcab9e608000091130801fffed4f2e3008001e76572801ffd77f94adc0802c9b26bac01fd791f80e18081d2b41d0ac01f075971545c084ee7902d28020422b08da3006ae6a823d0802cd86791c92603a0d1c513ea02e5e2c5dcbc4065db8dffbba021362dbb21be003216000)
noncomputable def node_4_8 : Nat := (nat_lit 0x800000000000080000000000207fffffffff1408000000027fe07ffffffc3c3808000003b35c607ffffd6997440800015c47f5a07fff70a314a008002f8e3b1b407ff31e1a6f680802d036c5b4c07f88866ca050080c6fe6593ac08003cfd4c6e807b688391dd9408e6bffcdb0a006a6a19be166a086412e4def840a89336c75396028dc66c9d6380d64acfd54e6e054ac93f5cbd40887b401dec32003418000)
noncomputable def node_4_9 : Nat := (nat_lit 0x80000000000001fffffffffffe080000000003c01ffffffffd638080000001035401ffffffbe5a9c0800000bc9e7401ffffe6ad2798080002a32433c01fffc80c1f30208003ba08a11801ffce07025f700801dd4c9488801ff85266a2c0807f91767bb0a8020a1010deb9f007a1fed89deb80212497eda59e208ce1c0f3846c014cd5da0728580b50492b997640217747d31a71c01d7bf6ce6b2403fce996a2d0780386ba2fd1acc023b5ec0d1755e00361a000)
noncomputable def node_4_10 : Nat := (nat_lit 0x10000000000000200000000000103ffffffffff0e080000000055700fffffffef23a0200000022d95a03fffffccbe0cc080000388aa4700ffffcf7906aa02000214038cf703ffed989f6ea2080081c24049e00ffd5acf74f54020079165d7b0c04013f4c7b696807e86b922011601086416adcfc401eb1b1ba6907f03dec27b0c483209cd62538dd2b009e30e3c832b2025e4ee6da5b3a05a184a1f7fa8c00f20c892db8301c6cec2ab9952015327e5917ae9043b5ec0d1755e00371b000)
noncomputable def node_4_11 : Nat := (nat_lit 0x800000000000007fffffffffffe080000000000f407ffffffffd456080000000461d007ffffffb616340800000379d1e807ffffe0868e94080000de61379007fffb15dd00ba0800168f67ab4c07ffacb77f49b20800ea2d42e7a007fe648722473807ffb2e03f8cb0080d09836b60b807d2a56e58c9a0084b5a236a1e1207f773bc40d8cc06f81151455eda0a6ded9aa61e9005bc25c16c1454071b192bbcbbe80d287e5d611e74015dcb39e876d00c74eb3f8b6f76066af10a518074083b5ec0d1755e00381c000)
noncomputable def node_4_12 : Nat := (nat_lit 0x100000000000000800000000000103ffffffffffc282000000000593c0ffffffffb7286080000002725ce03ffffff0f1113020000045e686a80fffff02255704080002e4421b6b03fff9219d555b82000d3afd0c3340ffec28a3c6212080142d310503403ffac69b8aea201fe552b9a857f0103a641512971807c3a5a57755c70414f999ca5151821fec4d5f6f3e40c8a23b69f404a0a58e3ec9d051e03a843256bd61b013e5359cb73ae81bcab32378a7a402746ffd2e83ad05827e8d4e7bc081c5f249300162c103b5ec0d1755e00391d000)
noncomputable def node_4_13 : Nat := (nat_lit 0x800000000000001ffffffffffffe0800000000003e01fffffffffd26c08000000012e8601fffffffad26ea080000010481d401fffffd94900f808000048337b1401ffff939a1202e0800085083b85a01fff7aae8cf3d4080069d36affe201ffc3ce41bc1aa0800f4ffcf79780200c084a0e8e9007ee1151f06538020b318ca23eb8a07ccd938f1599201f5483fc2dcb54091d4fad170e6a017d85bdd65360e09842ed0e2ac74024ae71c753baf80389f9eab8bd74036e1d3291ba04a03b7b97148c616027da67ebb9e3ec077d0ce22ba56e0203b5ec0d1755e003a1e000)
noncomputable def nodes_4 (tblIdx : Nat) : Nat :=
  Bool.rec (oneRecord) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (node_4_13) (node_4_12) (Nat.blt tblIdx 13)) (Bool.rec (node_4_11) (node_4_10) (Nat.blt tblIdx 11)) (Nat.blt tblIdx 12)) (Bool.rec (Bool.rec (node_4_9) (node_4_8) (Nat.blt tblIdx 9)) (node_4_7) (Nat.blt tblIdx 8)) (Nat.blt tblIdx 10)) (Bool.rec (Bool.rec (Bool.rec (node_4_6) (node_4_5) (Nat.blt tblIdx 6)) (Bool.rec (node_4_4) (node_4_3) (Nat.blt tblIdx 4)) (Nat.blt tblIdx 5)) (Bool.rec (Bool.rec (node_4_2) (node_4_1) (Nat.blt tblIdx 2)) (node_4_0) (Nat.blt tblIdx 1)) (Nat.blt tblIdx 3)) (Nat.blt tblIdx 7)) (Nat.blt tblIdx 14)
def factors_4 (tblIdx : Nat) : Nat :=
  cond (Nat.blt tblIdx 13) (cond (Nat.blt tblIdx 6) (cond (Nat.blt tblIdx 3) (cond (Nat.blt tblIdx 1) (3) (cond (Nat.blt tblIdx 2) (12) (2))) (cond (Nat.blt tblIdx 4) (2) (cond (Nat.blt tblIdx 5) (6) (6)))) (cond (Nat.blt tblIdx 9) (cond (Nat.blt tblIdx 7) (5) (cond (Nat.blt tblIdx 8) (5) (5))) (cond (Nat.blt tblIdx 11) (cond (Nat.blt tblIdx 10) (0) (0)) (cond (Nat.blt tblIdx 12) (0) (0))))) (0)
noncomputable def chain_4 : ProductChain := ⟨13,nodes_4,fun k => factorWord (factors_4 k),188,30,58⟩

noncomputable def node_5_0 : Nat := 0x1d8000d01000
noncomputable def node_5_1 : Nat := 0x2001d8000d02000
noncomputable def node_5_2 : Nat := 0x4002001d8000d03000
noncomputable def node_5_3 : Nat := (nat_lit 0x80010001940688000f04000)
noncomputable def node_5_4 : Nat := (nat_lit 0x20000001000000080006c03ffb920200f4b0100da8807377a405d1de60040331019e3b98001d0a000)
noncomputable def node_5_5 : Nat := (nat_lit 0x2000000080000001ffff2808004a401ff73f007fe7f40219eb4005c9dec03545e10020777c029e3b98001e0b000)
noncomputable def node_5_6 : Nat := (nat_lit 0x800000010000000200006c03ffec9808013d400fff50801f2da4804a77390043c33401b4a00800f1d12c049e3b98001f0c000)
noncomputable def node_5_7 : Nat := (nat_lit 0x80000000800000007ffff280800144007ff4df80800ca80081a1f90073e41000a8959f0034b99800ceeddc8054566c0089e3b9800200d000)
noncomputable def node_5_8 : Nat := (nat_lit 0x80000000200000000800003601fffe788080045d201ffbbb5807fa753c021445cd0066b7ac403163283000e2c86e03b64ee28046f318a0231729f800220e000)
noncomputable def node_5_9 : Nat := (nat_lit 0x4000000002000000000ffffff28080000e5803fff9b98020013722010000d3c807f2665f004329f940019e04de4017364a73802b295d38065cef828016b3169a010f73d1d800250f000)
noncomputable def node_5_10 : Nat := (nat_lit 0x800000000100000000020000006c03ffffdf1808000442200fffb9bb4020017e4c40401b7570807d5b02cc011c114278014bd3c23406eaa489a80030c387201cfa4ab94013e43db1c044d431938002710000)
noncomputable def node_5_11 : Nat := (nat_lit 0x8000000000004000000000001ffffffffe501000000020e807ffffff1060040000018c9002000015954c00ffff53e46e00800224c42a003ffe849983001ff14f1f65e01044f1655ef00759560e12a00507feb8787000de170462cc01de5eee5f9e000b50fdf9060067c631f3dd001818d07d425010b128dad368003114000)
noncomputable def node_5_12 : Nat := (nat_lit 0x800000000000001000000000000002000000000006c03fffffffffdf18080000000033ae010000000014b2c01fffffff45778c04000000fec4a9807fffffc3b0cc800fffff04b639d0020001777c94dd803fff182b0441300800089ac776f401006ef41feed4801f92639ab02078043e52bb88220f0067794d8ef6a0801705f30266895000852e55ef5b53c07a23ffd5f044b801b024d4e5648e01753c45c59a06c01aeb0cf56d4c7c0419638adc2bf78003b18000)
noncomputable def node_5_13 : Nat := (nat_lit 0x80000000000000000400000000000000001fffffffffffffe50100000000000020e807fffffffffff523003ffffffffffbdd1802000000000452d4200ffffffffeec8f49007fffffffd3f89d30040000002c9658f1801ffffff5650afcb3010000000a24fe48d8080000a027cf8cf6003fffd2745e4091b00200059a99ae6993c0100020d21e9c3e0e007fcef04efeceece0040ac2e1e9ab32d7001e88dd83ebbeee1b0124ceed9d3ce0b5180547053eda85278700675effa744c40a38004ed497a310543a201deb7371d00a4439002d342ddd11943bf0054f8b63d6abf7a7801cc55063129b732d0103a373f66d8d082800451c000)
noncomputable def node_5_14 : Nat := (nat_lit 0x800000000000000000800000000000000000800000000000000d807ffffffffffffdd680800000000000197880800000000000ebab807fffffffffdabfd50080000000015160e30080000000044c2953007fffffff3b1cae8500800000068ba6d2bc807ffffff9a32cd28f807ffffe9bd6a723a18080000de7f7dd4f4a807fffc5278f06b1ae007fffe923213b5a220080079d6bfb85b6d2007fc9964aef4ca23e0080e6ba92766f2eee807d693f5fa6aa724d8084eada83abae08f3807b5edd066385eac8807b1b24867d278cad009be8156d1952114b00476ee253a9746dab00c77f060499fd0ded0043a75b0e9b73b81780a13e580f2691b8fc80752707d98ed1b42280819782bbcfedb391800481e000)
noncomputable def node_5_15 : Nat := (nat_lit 0x80000000000000000020000000000000000007ffffffffffffffca020000000000000244807ffffffffffff8a4c01ffffffffffff382300800000000009f273601fffffffffe6a9077807fffffffff5475d180200000000d6b54a56007ffffffe0229eae4a020000000e11e9988c808000006150509129401ffffef232baab9e5008000133acfd1799460200000283c3df3443807ffda63bcc07f64d00200450482f05e4254007fb86ffdd2348552e0202e751d1d14c5b41807f0daf8f37ac490b401fc57939e827f473d008783a3c7fee9a1e3201b9e63ecc99a6738a809387d20cfd5123698020ab7549e6a2a4676004fd7b8510ead58dbe035a89882e464118ad8029ba496abf9ef19ec02d16af5615bb1c39b006dd00f1aa1e5d5052020b249322af7fe8fa8004a20000)
noncomputable def node_5_16 : Nat := (nat_lit 0x800000000000000000080000000000000000008000000000000000d807fffffffffffffda080800000000000021978080000000000009ce2807ffffffffffd5d87d8080000000001df8c18808000000000099ce47807ffffffff18d8577a8080000000991ffcc03807ffffffe7de5ac6f2807fffffe5f1f269d7580800001449d43cfb3c807ffff9bffe0df6dfb80800002148ec57ada2808000b86871287db8d807ffa83ef5cafbddec80801667798e8c95fc8807fcbf4db152eb9fa180801c42529c1a6276680810692597f3f97fe7807c01fcbc720300428808689be8c8ef218e39807f8131f451f960e46806a6d2f361b3ebfd9f80af8eac1644e7f09068056f378aaf16519b6b806c9c2138f28fc22ec80df62a0f388d0d76198007bf5b605252ea07e80d1d489b5be18b186b806190acd2f14231e848084e0005f2cc7f5ed98004c22000)
noncomputable def node_5_17 : Nat := (nat_lit 0x8000000000000000000100000000000000000001ffffffffffffffff94040000000000000027a807fffffffffffffb41000fffffffffffffe56c00200000000000162636003ffffffffffdd06f1400800000000003fc6ab0010000000003d5e0670001ffffffffa51f2c373004000000024f38f356e008000000367371b091000ffffff9f2dfa2ec14002000004096d0d46b5a003fffffa4bba3120cfc007fffe40013d8870330010001bedc5b41e6628001fff1d5a021772ae77804003a75a390b8a31670080030f76ce83656cb000ff716912534f10b1400203687c1c689a707ba003f8a83b5ecfd10f96c007e3406897d3ffa56900110965aa29c54ac0a0001d0ea080217b39ab13003f12629fc5722065fe00a1c630971a5240a63000969f7b8abd84983ec00257a5678ab09e8a016005595c93b3a44306344002f0a7cc7596672eb90017ec4474fba1a522480019a5a5d41792fa49a94042220029a3977b97f28004f24000)
noncomputable def nodes_5 (tblIdx : Nat) : Nat :=
  Bool.rec (oneRecord) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (node_5_17) (node_5_16) (Nat.blt tblIdx 17)) (node_5_15) (Nat.blt tblIdx 16)) (Bool.rec (node_5_14) (node_5_13) (Nat.blt tblIdx 14)) (Nat.blt tblIdx 15)) (Bool.rec (Bool.rec (node_5_12) (node_5_11) (Nat.blt tblIdx 12)) (Bool.rec (node_5_10) (node_5_9) (Nat.blt tblIdx 10)) (Nat.blt tblIdx 11)) (Nat.blt tblIdx 13)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (node_5_8) (node_5_7) (Nat.blt tblIdx 8)) (node_5_6) (Nat.blt tblIdx 7)) (Bool.rec (node_5_5) (node_5_4) (Nat.blt tblIdx 5)) (Nat.blt tblIdx 6)) (Bool.rec (Bool.rec (node_5_3) (node_5_2) (Nat.blt tblIdx 3)) (Bool.rec (node_5_1) (node_5_0) (Nat.blt tblIdx 1)) (Nat.blt tblIdx 2)) (Nat.blt tblIdx 4)) (Nat.blt tblIdx 9)) (Nat.blt tblIdx 18)
def factors_5 (tblIdx : Nat) : Nat :=
  cond (Nat.blt tblIdx 17) (cond (Nat.blt tblIdx 8) (cond (Nat.blt tblIdx 4) (cond (Nat.blt tblIdx 2) (cond (Nat.blt tblIdx 1) (3) (3)) (cond (Nat.blt tblIdx 3) (1) (13))) (cond (Nat.blt tblIdx 6) (cond (Nat.blt tblIdx 5) (0) (0)) (cond (Nat.blt tblIdx 7) (0) (2)))) (cond (Nat.blt tblIdx 12) (cond (Nat.blt tblIdx 10) (cond (Nat.blt tblIdx 9) (2) (2)) (cond (Nat.blt tblIdx 11) (11) (11))) (cond (Nat.blt tblIdx 14) (cond (Nat.blt tblIdx 13) (11) (5)) (cond (Nat.blt tblIdx 15) (5) (cond (Nat.blt tblIdx 16) (5) (5)))))) (0)
noncomputable def chain_5 : ProductChain := ⟨17,nodes_5,fun k => factorWord (factors_5 k),252,36,79⟩

noncomputable def node_6_0 : Nat := 0x3000601000
noncomputable def node_6_1 : Nat := 0x83000602000
noncomputable def node_6_2 : Nat := 0x10187000703000
noncomputable def node_6_3 : Nat := (nat_lit 0x4007e13408873000b05000)
noncomputable def node_6_4 : Nat := (nat_lit 0x20000008000041fffe108005d01ff9f407f873821c44e05e65103443c401c35e42c7419001a0b000)
noncomputable def node_6_5 : Nat := (nat_lit 0x80000003fffffc20000480fffdf108006a803ffffd81fb49701113c42060dd4805f9156c0ed9e8813e447d001d0c000)
noncomputable def node_6_6 : Nat := (nat_lit 0x4000000080000020fffff5c200016183ffe8650800853410096c581f17dab049472ba0494beea1c022e0c089e3eb85375671001f0d000)
noncomputable def node_6_7 : Nat := (nat_lit 0x2000000007ffffffc2000002b07ffff3c820001c0207ffe86141ffd84e10808e34301f42018c0884d95641da3567d073d7ad882df409d2037e48f0c28835d1700220f000)
noncomputable def node_6_8 : Nat := (nat_lit 0x8000000008000000107fffffd308000035d07fffdf0f08000811d08002823707fd4e759080f3bab307d697913081517f0908cd8870705b6f2a5d098a85f8f0b51b2f2d012d6b4830bb978ba1002411000)
noncomputable def node_6_9 : Nat := (nat_lit 0x10000000001ffffffff840000002f07fffff8a010000099c01ffffaa4603fffd996c08006749c00ffb1e8e00201a827e104002b8e0207c7598d20111df173c01fc10d32e02fc3fb87c0b07f48d801177509e800bd87036b85a124d167002713000)
noncomputable def node_6_10 : Nat := (nat_lit 0x800000000080000000107ffffffd008000003df07ffffd5e0080000d1e4080001bb2007ffc9f48c08016c016007fb7753be080324c1c0081c7ec772079c3069a0084f5ab69408fbe1ede005784571bc0926261f200ae2c620c903d9e9357009a124d167002814000)
noncomputable def node_6_11 : Nat := (nat_lit 0x80000000007ffffffff080000003107fffffbf10800002dff07ffff03fc07ffff16c4080037c69407fe5df32c0805f4ada207f85291fe07e6a5fa4e08804e5dd2074cd5b30c075378c8b40b839c7c2404521f529c06435ffe570f08dceb590238c4640909a124d167002815000)
noncomputable def node_6_12 : Nat := (nat_lit 0x2000000000100000000107ffffffe7040000011001fffff9be41000012a0307fffff69c03fff1d40c02003b3a6d00ff869458a0806d10dd204046b25ec01eccaf38f8113378aac607fcae752c02f3f7132402e62fa53100e0ebf5445039d41897f07340621d40112f3f254411a124d167002916000)
noncomputable def node_6_13 : Nat := (nat_lit 0x200000000007ffffffffc200000003307fffffee38200000364e07ffffa8fbc2000013ccb08000e274201ffded7cc808025c237781feac729e607fefd60fd020ab54fb34078cb7bc6d8213a1bc06e090a6027720149e5f23080a48af7550c26d43c4147029a9aa2eb8343878f4ae05bd9eb04ec21a124d167002a17000)
noncomputable def nodes_6 (tblIdx : Nat) : Nat :=
  Bool.rec (oneRecord) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (node_6_13) (node_6_12) (Nat.blt tblIdx 13)) (Bool.rec (node_6_11) (node_6_10) (Nat.blt tblIdx 11)) (Nat.blt tblIdx 12)) (Bool.rec (Bool.rec (node_6_9) (node_6_8) (Nat.blt tblIdx 9)) (node_6_7) (Nat.blt tblIdx 8)) (Nat.blt tblIdx 10)) (Bool.rec (Bool.rec (Bool.rec (node_6_6) (node_6_5) (Nat.blt tblIdx 6)) (Bool.rec (node_6_4) (node_6_3) (Nat.blt tblIdx 4)) (Nat.blt tblIdx 5)) (Bool.rec (Bool.rec (node_6_2) (node_6_1) (Nat.blt tblIdx 2)) (node_6_0) (Nat.blt tblIdx 1)) (Nat.blt tblIdx 3)) (Nat.blt tblIdx 7)) (Nat.blt tblIdx 14)
def factors_6 (tblIdx : Nat) : Nat :=
  cond (Nat.blt tblIdx 13) (cond (Nat.blt tblIdx 6) (cond (Nat.blt tblIdx 3) (cond (Nat.blt tblIdx 1) (3) (cond (Nat.blt tblIdx 2) (1) (6))) (cond (Nat.blt tblIdx 4) (13) (cond (Nat.blt tblIdx 5) (2) (2)))) (cond (Nat.blt tblIdx 9) (cond (Nat.blt tblIdx 7) (5) (cond (Nat.blt tblIdx 8) (5) (5))) (cond (Nat.blt tblIdx 11) (cond (Nat.blt tblIdx 10) (0) (0)) (cond (Nat.blt tblIdx 12) (0) (0))))) (0)
noncomputable def chain_6 : ProductChain := ⟨13,nodes_6,fun k => factorWord (factors_6 k),139,23,42⟩

noncomputable def chain : Nat → ProductChain
  | 0 => chain_0
  | 1 => chain_1
  | 2 => chain_2
  | 3 => chain_3
  | 4 => chain_4
  | 5 => chain_5
  | 6 => chain_6
  | _ => chain_0

noncomputable def unit : Nat → Nat
  | 0 => 12
  | 1 => 6912
  | 2 => 448
  | 3 => 168
  | 4 => 32
  | 5 => 3456
  | 6 => 16
  | _ => 12

noncomputable def denominatorWord : Nat → Nat
  | 0 => Data.P_den
  | 1 => Data.S_den
  | 2 => Data.J_den
  | 3 => Data.M_den
  | 4 => Data.MI_den
  | 5 => Data.SI_den
  | 6 => Data.CI_den
  | _ => Data.P_den

def factorIndex : Nat → Nat → Nat
  | 0 => factors_0
  | 1 => factors_1
  | 2 => factors_2
  | 3 => factors_3
  | 4 => factors_4
  | 5 => factors_5
  | 6 => factors_6
  | _ => factors_0

end ThomsonNegative.Structure.Factored.DenData
