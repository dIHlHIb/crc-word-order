import Second
/- Copyright 2026 dIHlHIb. MIT.
   Left inverses in column order, low bit first. Input bits 0..23
   control edge one and 24..47 edge two. The old residue is low. -/
namespace Swap.G10117

def old := 0x10117
def extra := 0x200000005
def inverse : Space → List Input
  | .abc => [0x0, 0x2afd1118fd, 0x7f07332907, 0xd4f3774af3, 0x1831bff8d1b, 0x2ff2131bf2,
       0x7519372f19, 0xc0cf7f46cf, 0x1ab63ef9563, 0x7f02332b02, 0xd4f9774ef9, 0x1830fff850f,
       0x2fda130bda, 0x7549370f49, 0xc06f7f066f, 0x1aa23ef1423, 0x8d45fc1f8398, 0x1988c1c21e08,
       0x3012bb792529, 0x602576f24a52, 0xc349d5198d9d, 0x859093ce0202, 0xb21269c0405, 0x154175c51133,
       0x2981d3773b5f, 0x5303a6ee76be, 0xa5047521f445, 0x490bd3bef1b2, 0x91149f80fa5d, 0x22293e01f4bb,
       0x44527c03e976, 0x88a4f807d2ec, 0x124ac9f2bce0, 0x2796ab1860f9, 0x4f2d5630c1f2, 0x9e5aac6183e4,
       0x3fb6613e1ef0, 0x7f6cc27c3de0, 0xfed984f87bc0, 0xfdb308f0f781, 0xfb6610e1ef03, 0xf6cc20c3de07,
       0xed984087bc0f, 0xdb30800f781f, 0xb56239e3e906, 0x6ac472c7d20d, 0xd68bdd72bd23, 0xae148318637e,
       0x5f2a3fcddfc4]
  | .abd => [0x0, 0x65798e127f19, 0xaf8a9236812b, 0x294411afe4ab, 0x591dfb877974, 0xb9ae2fd642ca,
       0x6be13ca4ac52, 0xdc57a191e886, 0xa012202bf8ca, 0x367575951769, 0x677f33f29ef0, 0xc56bbf3d8dc2,
       0xfc864bb9fd79, 0xe1b1f47bd334, 0xb532dd354095, 0x1c348fa867d7, 0xbf7c97547e15, 0x6dd1957865ce,
       0xdba32af0cb9c, 0xca82b8fbc1e7, 0xe8c19cedd511, 0xac47d4c1fcfd, 0x254b4499af25, 0x247adff99171,
       0x2619e939edd9, 0x4c33d273dbb2, 0x9867a4e7b764, 0x4d0ba4d53817, 0xf4fb1f60bf15, 0xfade8511e7ce,
       0xe695b1f35678, 0xb0ef8efcfa2f, 0x1c1bf0e3a281, 0x56dbb70d8a39, 0xadb76e1b1472, 0x484667e6b100,
       0xfe609907ad3b, 0xefe989dfc392, 0xa217fea5d1fb, 0x39eb1051f529, 0x73d620a3ea52, 0x8940178d1b9f,
       0x6f44c20061e1, 0xde898400c3c2, 0xae3bb3d11e60, 0x21b38ab86a1f, 0x2d8b43ba1b05, 0x35fad1bef931,
       0x519f5b73d59]
  | .acd => [0x0, 0x81a6a1976a5e, 0x4f02ace5ba80, 0xa0323dbeb27d, 0xc2b94b60ac6, 0x26604d19d2f1,
       0xcd663ba4cfbc, 0xd6839882f144, 0xe148dece8cb4, 0x8ede52567754, 0xee628e852db7, 0x908af2c13552,
       0x6d5a0a490498, 0x5b12b505636e, 0x3783cb9dac82, 0x5130f34e9e79, 0xe80a89ca8dd7, 0x1dfc5dc91fcc,
       0x84697e7092bb, 0x7aaa775f8c37, 0xf554eebf186e, 0x2740932234be, 0x4e812644697c, 0x9d024c88d2f8,
       0xf7edd74da192, 0x9da32525ea65, 0x493ec1f57d8b, 0x2dec46085635, 0x5bd88c10ac6a, 0xb7b1182158d4,
       0x1d1abbfc18e9, 0x85a4b21a9cf1, 0x7931ef8b90a3, 0x4df21af58c65, 0x2475f009b5e9, 0x48ebe0136bd2,
       0x91d7c026d7a4, 0x51d70bf30609, 0x1c3fd204a131, 0x387fa4094262, 0x70ff481284c4, 0xe1fe90250988,
       0xb185abf4ba51, 0xaee219b570c0, 0x902d7d36e5e2, 0x522271d36285, 0x1bd526446829, 0x37aa4c88d052,
       0xd0c55cf30d87]
  | .bcd => [0x0, 0xde84737684, 0x1638c959b8c, 0x11aa5a558a5, 0x1e8f7c4def7, 0xc5307d253,
       0xc6227cd222, 0x152c08ad2c0, 0x1783d9bca3d, 0x12dc7b9fbc7, 0x18633fd9833, 0xd1db755fdb,
       0x17d3299c932, 0x127d9bdfdd9, 0x1920ff5940f, 0xf9a36547a3, 0xfb6610e1ef03, 0xf6cc20c3de07,
       0xed984087bc0f, 0xdb30800f781f, 0xb56239e3e906, 0x6ac472c7d20d, 0xd68bdd72bd23, 0xae148318637e,
       0x5f2a3fcddfc4, 0xbd574766a6b1, 0x79adb730545a, 0xf35b6e60a8b4, 0xe5b5e53c4850, 0xc868f3858998,
       0x90d1e60b1331, 0x22a0f5eb3f5a, 0x4642d32b678d, 0x8c85a656cf1a, 0x1a087550870c, 0x3410eaa10e18,
       0x6b22edbf0509, 0xd546e383132b, 0xaa8dc6062657, 0x5618b5f15596, 0xaf32531fb215, 0x5d679fc27d12,
       0xb9cc0779e31d, 0x709b370edf02, 0xe1366e1dbe04, 0xc16fe5c66530, 0x82dfca8cca61, 0x5bf941994c3,
       0xb7f28332986]
  | .ab_cd => [0x0, 0xd1022f83ff8a, 0xee8335c15539, 0x91810144005f, 0x6e8022080039, 0xc026b93fff8,
       0xc803b2e2aad0, 0xdc800f03ff8d, 0xf4823e87ff9d, 0xa58317c95517, 0x78145540003, 0xde00a52bff8c,
       0xf1836ad7ff9f, 0xaf81bf695513, 0x12815e52aaa1, 0xf4009326aac8, 0x9e5fab7ca1c2, 0xa03f59fabc89,
       0xddfbf6b02cb5, 0x2672a8250ccd, 0x4ce5504a199a, 0x99caa0943334, 0xae10046d33cf, 0xc0a007d99893,
       0x1cc54af66481, 0x388fdfaa63a8, 0x701af5126dfa, 0xe035ea24dbf4, 0x5cebdb4a48e5, 0xb9d7b69491ca,
       0xee2a286c7633, 0x40d45fdb136b, 0x80adf5f08c7c, 0x9cdeaea44d5f, 0xa438180dcf19, 0xd4f03f18613f,
       0x356071333d73, 0x6ac0e2667ae6, 0xd581c4ccf5cc, 0x3686ccdcbe3f, 0x6c08d3ffd6d4, 0xd914edb90702,
       0x2fac9e375ba3, 0x5f593c6eb746, 0xbeb278dd6e8c, 0xe0e1b4ff88bf, 0x5c462cba44d9, 0xb98913322318,
       0xef922967b93d]
  | .ac_bd => [0x0, 0x1371bb60e00, 0x5a14240800, 0x18333fe1e00, 0x13244b42800, 0x50aa204400,
       0x1964ff68600, 0x118bca51800, 0x55a022400, 0x13dafb24600, 0x4f7c2c9800, 0x1a9e3ef3e00,
       0x167e4966800, 0xfbea64c400, 0xc0cf7f8600, 0xb685490200, 0xac5bba049ddc, 0x58b774093bb9,
       0xb16ee8127772, 0x62ddd024eee5, 0xc5bba049ddca, 0x8b774093bb95, 0x15edb9d96d2b, 0x28d84b4cc056,
       0x51b0969980ac, 0xa06215cd1b58, 0x43c713642cb1, 0x878e26c85962, 0xc1f756ea8c5, 0x183eeadd518a,
       0x337eed44b914, 0x66fdda897228, 0xcef88decfe50, 0x9ef22327e6a1, 0x3de4464fcd43, 0x7bc88c9f9a86,
       0xf49221c12f0c, 0xea277b7c4419, 0xd44ef6f88833, 0xab9ed50f0a67, 0x573daa1e14cf, 0xae7b543c299e,
       0x5cf6a878533d, 0xb9ed50f0a67a, 0x70d9991f56f5, 0xe1b3323eadea, 0xc366647d5bd5, 0x86ccc8fab7ab,
       0xe9aa90b7557]
  | .ad_bc => [0x0, 0x65f55e9a025b, 0x8882674c6a87, 0x73603fde0f26, 0xa5a8a5c4707d, 0xfa83e2c56b8,
       0x7aa522c2af2b, 0xb6229ffd3067, 0x28bc4a5ed68c, 0x348dca27af43, 0xceecad55cdd, 0x5ab54fd2d78b,
       0xf60245ddc127, 0xa8fdfe1f340c, 0x339f0d78b230, 0x2cb446b663b, 0xeaafc3ad7089, 0xf453ac64550b,
       0xef36f7147265, 0xd9fc41f43cb9, 0x92f4a8d6cd6b, 0x4e57a932ecf, 0x2f5771c431f4, 0x7833676a0f82,
       0xf066ced41f04, 0xc1c1b6968a11, 0xa28f4613a03b, 0x428f23fb9805, 0xa383c3155c60, 0x409629f660b3,
       0xa7b1d70ead0c, 0x48f201c1826b, 0xb779876168bc, 0x6962a11e090b, 0xd2c5423c1216, 0xa21b2ba4fc5f,
       0x653a7c774ca7, 0xca74f8ee994e, 0xb5e5dae38685, 0x4ac79ef9b913, 0xb312b9111e4c, 0x61b4ddfee4eb,
       0xe5f43f1fa5bc, 0xcc79d1e3930b, 0xb9ff88f9920f, 0x52f33acd9007, 0x837bf1794c64, 0x1664d2e40bb,
       0x2cc9a5c8176]

def pack : List (BitVec 15) :=
    [0x0, 0x4000, 0x800, 0x5000, 0x2000, 0x1c00,
       0x7100, 0x7e00, 0x6080, 0x5520, 0x2b60, 0xb68,
       0x5770, 0x2e54, 0x39, 0x4046]
def unpack : List Residue :=
    [0x5a5c, 0xb4b8, 0x323b, 0xc11, 0x1433, 0x27f,
       0x681, 0x113, 0x59, 0xb2, 0x2e, 0x5,
       0xa, 0x11, 0x3]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem valid : Generator old ∧ 2^33 ≤ extra ∧ extra < 2^34 ∧ extra % 2 = 1 := by
  unfold Generator old extra
  decide

theorem test_abc : leftCheck (joint old (second 33 extra)) .abc (inverse .abc) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_abd : leftCheck (joint old (second 33 extra)) .abd (inverse .abd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_acd : leftCheck (joint old (second 33 extra)) .acd (inverse .acd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_bcd : leftCheck (joint old (second 33 extra)) .bcd (inverse .bcd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_ab_cd : leftCheck (joint old (second 33 extra)) .ab_cd (inverse .ab_cd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_ac_bd : leftCheck (joint old (second 33 extra)) .ac_bd (inverse .ac_bd) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem test_ad_bc : leftCheck (joint old (second 33 extra)) .ad_bc (inverse .ad_bc) = true := by
  unfold leftCheck
  apply blocks <;> decide +kernel

theorem works : Recovers (joint old (second 33 extra)) := by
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

theorem sharp : Optimal 0x10117 33 := by
  refine ⟨⟨second 33 extra, second_binary _ _, works⟩, ?_⟩
  intro n ok
  have h := compressed 0x10117 n 15 pack unpack (by apply blocks <;> decide +kernel) ok
  omega

#print axioms works
#print axioms sharp
end Swap.G10117
