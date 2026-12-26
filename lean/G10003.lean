import Second
/- Copyright 2026 dIHlHIb. MIT.
   Left inverses in column order, low bit first. Input bits 0..23
   control edge one and 24..47 edge two. The old residue is low. -/
namespace Swap.G10003

def old := 0x10003
def extra := 0x100200001
def inverse : Space → List Input
  | .abc => [0x408ecace5513, 0xe01d97fd8925, 0xc03b2efb124b, 0x80765cf62497, 0xecb8ec492f, 0x60d973b9b15d,
       0xa0b2e51241b9, 0x2065c945a070, 0x40cb928b40e0, 0xe0972777a2c3, 0xa02e4d8e6684, 0x405c9a1ccd09,
       0x80b934399a12, 0x60726b121726, 0xc0e4d6242e4c, 0xe0c9af297f9a, 0xf18b4bb833e8, 0xe316967067d1,
       0xa72d2f81eca0, 0x4e5a5e03d941, 0x9cb4bc07b282, 0x58697b6e4606, 0xb0d2f6dc8c0c, 0x61a5ecb91819,
       0xa24bdb131331, 0x2597b5470560, 0x4b2f6a8e0ac0, 0xf75ed77d3683, 0x8fbdad9b4e04, 0x1f7b5a369c09,
       0x3ef6b46d3812, 0x7ded68da7024, 0x9adad3d5c34b, 0x35b5a6ab8697, 0xa6b4f362e2d, 0x14d69e6c5c5a,
       0x29ad3cd8b8b4, 0x325a7bd0526b, 0x5b4f5c187d5, 0x6a69e9e22ca9, 0xb5d3d1a57a51, 0x6ba7a24af4a3,
       0xd74f4495e946, 0xae9e882bd28d, 0x3c3d13368618, 0x787a266d0c30, 0xf0f44cda1860, 0xe1e898b430c1]
  | .abd => [0x7a95f845d56a, 0xf52bf08baad4, 0x802445e5e5dc, 0x6a3b2f397bcc, 0xd4765e72f798, 0x2272fde3c84b,
       0xa4081e330799, 0xc28e7d602849, 0xf82bbc677e9, 0xffe8927878dd, 0x754f65f6d6c1, 0xa732e193a8d,
       0x14e65c32751a, 0x29ccb864ea34, 0x539970c9d468, 0x47df04673fdf, 0x2beb7d02065e, 0x57d6fa040cbc,
       0xafadf4081978, 0xd5c5a916158b, 0x2115132a0c6d, 0x422a265418da, 0x84544ca831b4, 0x62db3da2d31c,
       0x255b9eb13137, 0xaa5ad896f561, 0x3ec615df5ab6, 0x9d61ce4a2263, 0xb05ddd9263bd, 0xac81fd6770e,
       0xf57dda587913, 0x6065f5b6d55d, 0x20260e993db5, 0xa0a1f8c6ec65, 0x2b30557f68be, 0x5660aafed17c,
       0x4c2cb00935f7, 0x985960126bee, 0xba2c8122f0a7, 0xfec74343c635, 0x7710c781ab11, 0xecc6af7c12d,
       0xfd75301b1555, 0x707421300dd1, 0xe0e842601ba2, 0x4b4ec5c6103f, 0x76706e78b771, 0xece0dcf16ee2]
  | .acd => [0xe2404c0ea8b0, 0xe1b627f7b1e6, 0x7fbf9e57fe29, 0xff7f3caffc52, 0x422da8e76541, 0x1dbe3f9cb7e1,
       0xa299116b12a1, 0x60049d3cc5c4, 0xc0093a798b88, 0xa524cb19f796, 0x6f7f29d90faa, 0x471b3de06237,
       0x17d31592b90d, 0xb64345770f79, 0x49b03504fe74, 0x93606a09fce8, 0x5a1bdea3bde6, 0x2dd2d31506af,
       0x5ba5a62a0d5e, 0xb74b4c541abc, 0x4ba02742d5fe, 0x97404e85abfc, 0x92534cb3ca1d, 0x987548df09df,
       0x8c3940068e5b, 0x3d443fe7fc30, 0xe36d119d8503, 0x7a09f28397e3, 0x6df68b5552a5, 0xdbed16aaa54a,
       0xb09fcedd771, 0x8ff69789d381, 0xa33efeab3ae7, 0xfaae2ceee82b, 0x498f88654db3, 0x931f10ca9b66,
       0x9aedf02dab29, 0x10ed5fb1b6d4, 0xb83fd13110cb, 0x55491d88c110, 0x33775543ff43, 0x66eeaa87fe86,
       0x54383b5d806f, 0xa87076bb00de, 0xec333cce9c59, 0x64b5a825a557, 0xc96b504b4aae, 0xb7e01f7c75da]
  | .bcd => [0xa05cb5fce223, 0x40b96af9c447, 0xe072d792ab8d, 0xc0e5ae25571b, 0xe0cb5f2b8d34, 0xa096bd36396a,
       0x202d790d51d6, 0x405af21aa3ac, 0x80b5e4354758, 0x606bcb0badb2, 0xc0d796175b64, 0xe0af2f4f95ca,
       0xa05e5dfe0896, 0x40bcbafc112d, 0xe07977990159, 0xc0f2ee3202b3, 0xb5d3d1a57a51, 0x6ba7a24af4a3,
       0xd74f4495e946, 0xae9e882bd28d, 0x3c3d13368618, 0x787a266d0c30, 0xf0f44cda1860, 0xe1e898b430c1,
       0xc3d130686183, 0xe6a263b1e004, 0xcd44c663c009, 0xfb898fa6a310, 0xf7131e4d4621, 0x8f263ffbaf40,
       0x1e4c7ef75e81, 0x5d98ff8f9e01, 0xda31fd7e1f01, 0xd563f99d1d00, 0xaac7f23a3a01, 0x348fe7155700,
       0x691fce2aae00, 0xd23f9c555c00, 0xc57f3bcb9b02, 0x8afe76973605, 0x15fcec2e6c0b, 0x2bf9d85cd816,
       0x57f3b0b9b02c, 0xcee76312435b, 0xfccec545a5b4, 0x989d89ea686a, 0x313b12d4d0d5, 0x37627c882a9]
  | .ab_cd => [0x57a2aa5e5edd, 0xaf4554bcbdba, 0xd9d2794b679, 0x49892011266d, 0x931240224cda, 0x278061911e26,
       0x1db3ac1a76d3, 0x3b675834eda6, 0x76ceb069db4c, 0xed9d60d3b698, 0x882d4f4aa03d, 0x11fe7f40c7e8,
       0x23fcfe818fd0, 0x154a923b553f, 0x2a952476aa7e, 0x552a48ed54fc, 0xba0a63e0aa59, 0x2703492c99bf,
       0x4e069259337e, 0x9c0d24b266fc, 0x6b0dc78900f5, 0x84a8e02a4b75, 0x8f521811178, 0x43592c3a686f,
       0x86b25874d0de, 0xcc0513c262e, 0x1980a2784c5c, 0x330144f098b8, 0x34b1e6d97bef, 0x3bd0a28abd41,
       0x25122a2d301d, 0x4a24545a603a, 0x9448a8b4c074, 0x7b86df844de5, 0xa5bed030d155, 0x4ad941b42538,
       0xc701ec5000ef, 0x8fa73975864c, 0x1eea933e8b0a, 0x3dd5267d1614, 0x7baa4cfa2c28, 0xa5e7f6cc12cf,
       0x18d86375e893, 0x31b0c6ebd126, 0x31d2e2efe8d3, 0x3116aae79b39, 0x309e3af77ced, 0x338f1ad6b345]
  | .ac_bd => [0xa0c075c06d0e, 0x2080e980f91d, 0x2001d101d13a, 0x4003a203a274, 0x8007440744e8, 0xe880e89d1,
       0x1d101d13a2, 0x3a203a2744, 0x7440744e88, 0xe880e89d10, 0x60d103d11920, 0xa0a205a21140,
       0x204409440181, 0x408812880302, 0xe01027102504, 0xc0204e204a09, 0x7639f4804868, 0x8d73eb00b3d0,
       0x1ae7d60167a1, 0x35cfac02cf42, 0x6b9f58059e84, 0xd73eb00b3d08, 0xae7d60167a11, 0x5cfac02cf423,
       0xb9f58059e846, 0x73eb00b3d08d, 0x86d60367821a, 0xdac06cf0435, 0x7a580f9e2b6a, 0x95b01d3c75d4,
       0x2b603a78eba9, 0x56c074f1d752, 0xcc80ebe38da4, 0xf801d5c73849, 0x9103a98e5393, 0x4307511c8427,
       0x860ea239084e, 0xc1d4472109d, 0x183a88e4213a, 0x517513c86174, 0xc3ea2590e1e8, 0xe6d44921e0d1,
       0xcda89243c1a3, 0x9b5124878347, 0x57a24b0f258f, 0xaf44961e4b1e, 0x5e892c3c963d, 0xbd1258792c7a]
  | .ad_bc => [0xc5a4cb6da5d8, 0x2c7ac826da5d, 0x58f5904db4ba, 0xb1eb209b6974, 0x9f41e13d61b1, 0x99b09c87528f,
       0xcff699051647, 0x38de6cf7bd63, 0x2a1827195872, 0x54304e32b0e4, 0xa8609c6561c8, 0xf7f26637527d,
       0x48d792933517, 0xca0bdbd0489a, 0x688017ab226d, 0x8aa4d1a0666e, 0xa72dfcf17948, 0xb2cc59e941c9,
       0x990f13d930cb, 0xce8987b9d2cf, 0x6184af7816c7, 0xc3095ef02d8e, 0x7a851debe845, 0xaeaec521f23e,
       0xfa6ed4be7591, 0x84a0977587b, 0x109412eeb0f6, 0x7a8cdb2b4358, 0xf519b65686b0, 0x4d0032509c8d,
       0x9a0064a1391a, 0xc8976949c16d, 0x361d8c6e1337, 0x6c3b18dc266e, 0x83d2cf4e6e68, 0xa096c0614d3d,
       0xe61ede3f0b97, 0x6b0ee28386c3, 0x8db93bf12f32, 0xe7e5d7e9ed3d, 0x335c0fd86923, 0x3d1ce146f0f2,
       0x7a39c28de1e4, 0xafd77bede17c, 0xa33957d071a1, 0xbae50fab501b, 0x895dbf5d136f, 0xb5882047b733]

def pack : List (BitVec 16) :=
    [0x4000, 0x8000, 0x800, 0x1000, 0x2800, 0x5880,
       0xb900, 0x7a80, 0xf580, 0xe040, 0xc008, 0x8818,
       0x1838, 0x3871, 0x7063, 0xe047]
def unpack : List Residue :=
    [0x3600, 0x6c00, 0xd800, 0x403, 0xc05, 0x180a,
       0x217, 0x2d, 0x5a, 0xb4, 0x168, 0x4,
       0x8, 0x14, 0x1, 0x2]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem valid : Generator old ∧ 2^32 ≤ extra ∧ extra < 2^33 ∧ extra % 2 = 1 := by
  unfold Generator old extra
  decide

theorem test_abc : leftCheck (joint old (second 32 extra)) .abc (inverse .abc) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_abd : leftCheck (joint old (second 32 extra)) .abd (inverse .abd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_acd : leftCheck (joint old (second 32 extra)) .acd (inverse .acd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_bcd : leftCheck (joint old (second 32 extra)) .bcd (inverse .bcd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_ab_cd : leftCheck (joint old (second 32 extra)) .ab_cd (inverse .ab_cd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_ac_bd : leftCheck (joint old (second 32 extra)) .ac_bd (inverse .ac_bd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_ad_bc : leftCheck (joint old (second 32 extra)) .ad_bc (inverse .ad_bc) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem works : Recovers (joint old (second 32 extra)) := by
  apply certified _ _ _ inverse
  intro i
  cases i
  · exact test_abc
  · exact test_abd
  · exact test_acd
  · exact test_bcd
  · exact test_ab_cd
  · exact test_ac_bd
  · exact test_ad_bc

theorem sharp : Optimal 0x10003 32 := by
  refine ⟨⟨second 32 extra, second_binary _ _, works⟩, ?_⟩
  intro n ok
  have h := compressed 0x10003 n 16 pack unpack (by apply blocks <;> decide +kernel) ok
  omega

#print axioms works
#print axioms sharp
end Swap.G10003
