import Binary425Exact.SupportFour.Layer01

/-! Forced supports for the 112-product system, proved in dependency order.
Each node checks all 8191 nonzero sums of its thirteen forms. -/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case4
open SupportTree425 SupportDecode425 SupportAction425

namespace Node08

def banned : ℕ := 0x31a31a77cbbc196f7a7bcc614050

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x41403f,0x19), (0x4b4a1c1649,0x4b47),
  (0x4e362218150e0d3f,0x655940), (0x4b4a47,0x100e0604),
  (0x4b4a2218171549,0x2823), (0x2b1747,0x675b38),
  (0x413f3e,0x6c0b03), (0x403f3e3d,0x6c0d01),
  (0x4f4e4c4a3622181547,0x3b3a23), (0x4b4a1d18171549,0x302b),
  (0x4645423f3e,0x5f100c0602), (0x4b4a474645423f3e,0x5f0e0c0402),
  (0x481d18161547,0x5b1006), (0x1d4a,0x380604),
  (0x3f3e,0x5f0d03), (0x413f,0x400d0b),
  (0x41403f3e3d,0x5f0b01), (0x4b4a221c1817161549,0x5854),
  (0x4a1d1648,0x671004), (0x4b481d1647,0x670e06),
  (0x312a1648,0x6a603e1e1a0c0302), (0x36221d1749,0x584b2b28),
  (0x361d181549,0x54472b28), (0x361c171649,0x544b3028),
  (0x36221c18161549,0x58473028), (0x4b36174a,0x54473028),
  (0x4b362218154a,0x584b3028), (0x4b36221d1c17164a,0x58472b28),
  (0x4b361d1c1816154a,0x544b2b28), (0x361749,0x584b3023),
  (0x3622181549,0x54473023), (0x36221d1c171649,0x544b2b23),
  (0x361d1c18161549,0x58472b23), (0x4b36221d174a,0x54472b23),
  (0x4b361c17164a,0x58473023), (0x4b36221c1816154a,0x544b3023),
  (0x4f4c,0x706f6463584b), (0x311648,0x6f644e3a150d0c02),
  (0x4b474642,0x3e3a1a150e0c03), (0x504f4c,0x100e0d0c0b0a09),
  (0x48433e,0x6f6c6a403e3a0c02), (0x4645423e,0x6c40100c0602),
  (0x4f221d40,0x3f3e2b231a18), (0x4645431642,0x6f6a673e3a38),
  (0x4b4a481647,0x67380e04), (0x4d1d090746,0x6f6c65644d3a38150602),
  (0x4a4818161547,0x5b381004), (0x4b4a1d1c181549,0x6463605f5e5b),
  (0x3e,0x6c400d03), (0x413e,0x5f400b03),
  (0x403e3d,0x5f400d01), (0x311643,0x6a644e3e1503),
  (0x4a181547,0x675b0604), (0x4a48311645,0x6f644e3e1a0c04),
  (0x504f17150e0d4e,0x6b6a65605e593b3a1514130c0a090604), (0x5046221d171641,0x6f6b645e5b584b0e0d0a09),
  (0x4d403f3e311609073d,0x6f6a6564604e4d0d01), (0x4645434241403e1c163d,0x706b3f3b0b01),
  (0x361d1c1816150e0d090749,0x6a5e59584d3a2b23150402), (0x4b4a48474536312c22181640,0x7063423f180c06)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node08

namespace Node09

def banned : ℕ := 0x31a31a77cbbceee1967bcc614050

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x41403f,0x19), (0x4b4a1c1649,0x4b47),
  (0x4e362218150e0d3f,0x655933), (0x4b4a47,0x100e0604),
  (0x4b4a2218171549,0x2823), (0x2b1747,0x675b2c),
  (0x413e,0x5f0b03), (0x403e3d,0x5f0d01),
  (0x4b4a221c1817161549,0x5854), (0x4b221d47,0x2c100e),
  (0x4645431642,0x6f6a67), (0x4b4a474645423e,0x6c0e0c0402),
  (0x4d312a1609073e,0x654d342f1e1a15), (0x413f,0x330d0b),
  (0x403f3d,0x330301), (0x4b4948221d171647,0x5b1004),
  (0x49171648,0x5b2c0e04), (0x221d4a,0x2c0604),
  (0x45431d42,0x6460100d0c), (0x504f4c464542413e,0x5f0e0a090602),
  (0x361749,0x584b3d23), (0x361d1749,0x584b3928),
  (0x3622181549,0x54473d23), (0x361c171649,0x544b3d28),
  (0x361d1c171649,0x544b3923), (0x36221c18161549,0x58473d28),
  (0x36221d1c18161549,0x58473923), (0x4b491817161548,0x672c1004),
  (0x4b36174a,0x54473d28), (0x4b361d174a,0x54473923),
  (0x4b362218154a,0x584b3d28), (0x4b361d1c17164a,0x58473928),
  (0x4b36221c1816154a,0x544b3d23), (0x4b36221d1c1816154a,0x544b3928),
  (0x4645423e,0x6c100c0602), (0x3e,0x6c0d03),
  (0x4b4a49221d1817161548,0x671006), (0x4948221d1817161547,0x670e04),
  (0x4d464509073e,0x6f65644d341a03), (0x41,0x6c5f0d0b),
  (0x312a1643,0x6f60341e1a0d), (0x41403e3d,0x6c0b01),
  (0x4643411d3e,0x64605f0b0602), (0x454342403e1d3d,0x64605f100c01),
  (0x4b4846221d1c1817161543,0x635f5e0e0302), (0x4a48474543221d1c1817161542,0x635f5e0d0c04),
  (0x403d,0x6c5f0301), (0x413f3e,0x6c330b03),
  (0x4331163e,0x6c6a644e2f150d), (0x403f3e3d,0x6c330d01),
  (0x4948361c47,0x5b58473d2c231006), (0x43312a163e,0x6f6c60341e1a03),
  (0x422a2916153d,0x5b422c1412), (0x4b4a1d18171549,0x3433322f2e2c),
  (0x4d4846431d09073e,0x6a65644d3d392f150c06), (0x4645434241403e1c163d,0x706b3d390b01),
  (0x494836221d1817161547,0x5b584b392c231006), (0x4b48464341221d1c181716153e,0x635e0e0b02),
  (0x4a4947454442403f221d1c181716153d,0x322e0e0201), (0x3f3e,0x5f330d03),
  (0x504f4c,0x100e0d0c0b0a09), (0x46452243,0x64603d3933322e2c1a150d03),
  (0x31221749,0x6f645b4e3433322e150e0d0c0402), (0x4a181547,0x675b0604),
  (0x4822171644,0x6f6a635f5e5b342f), (0x41403f3e3d,0x5f330b01),
  (0x312a221749,0x6a605b33322f2e1e1a0e0c040302), (0x311c090746,0x6b6a65584e4d3d23),
  (0x4f4b4a361740,0x544734321a18), (0x4b4a1d1c181549,0x6463605f5e5b),
  (0x504f17150e0d4e,0x6b6a65605e592f2e1514130c0a090604), (0x4644411d1c163f,0x34332f0c0b06),
  (0x4f4b361d18174a,0x54472f2e2c1514130d0b), (0x5046221d171641,0x6f6b645e5b584b0e0d0a09),
  (0x4e4b481c18161544,0x706a6763605b3933322f), (0x4d48464443311c3e,0x6b64544e393428150d),
  (0x4b361d1c170e0d4a,0x706f6c6765605e593d2f2e0604), (0x454442403f1d1c163d,0x34332f100201),
  (0x4d484542311d1609073e,0x654e4d3d39100d02), (0x4b4a464341361709073e,0x6b65645f4d472f150b),
  (0x4f4a4442403f1d1c163e,0x5f392f2e2818151004), (0x4b4a46454136312c17161540,0x6b5e4232180b),
  (0x4a4948474536312c17161540,0x70634232180c04)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node09

namespace Node10

def banned : ℕ := 0x31adeebbccc0f7aeeec60c614050

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x3f,0x6c), (0x2b1747,0x67),
  (0x4b4a49,0x5753), (0x4b4a1d1c1649,0x3c37),
  (0x4b4a221d171649,0x625d), (0x4a,0x604),
  (0x4847,0x1006), (0x4b48,0xe06),
  (0x4b47,0x100e), (0x4b4a48,0xe04),
  (0x4a4847,0x1004), (0x3f3e,0x260d03),
  (0x4645434241403e3d,0x706b25210b01), (0x4b4a1c1649,0x26252421201f),
  (0x41403f3e3d,0x260b01), (0x4b4a221c181649,0x1a1918151413),
  (0x41403e,0x45190d03), (0x4b4a2218171549,0x4a4946454443),
  (0x46451d1c181743,0x4a46312d191814130d03), (0x46451d18161543,0x49454443312d1a150d03),
  (0x4948443631171643,0x6f4e4a241503)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node10

namespace Node11

def banned : ℕ := 0x31aef677ccc0eeef7ac60c614050

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x3f,0x6c), (0x2b1747,0x67),
  (0x4a,0x604), (0x4847,0x1006),
  (0x4b47,0x100e), (0x4b48,0xe06),
  (0x4a4847,0x1004), (0x4b4a49,0x5854),
  (0x41403f3e3d,0x260b01), (0x4b4a1d1c1649,0x3d39),
  (0x46454341401c1716153e,0x494443181413), (0x3e3d,0x45190b01),
  (0x4948474443423f3e36312c1716153d,0x6b4442211801), (0x4b46311c44,0x6f4e46201f150e02),
  (0x4b4a221d171649,0x615c), (0x4b4544312a1c43,0x6a4624201e150e02),
  (0x4a47464443311c42,0x6f4e4a201f1a0c04), (0x4a474544312a1c42,0x6a4a24201e1a0c04),
  (0x311d1648,0x6f4e4a201f150d0c02), (0x312a1d1648,0x6a4624201e1a0c0302),
  (0x4b46312a1643,0x6a4a1f1e1a0e0c), (0x4a453f221d183e,0x252119181413040302),
  (0x4844433f312a1d1c3e,0x6a46261f1e1a03), (0x484744223f,0x706b302b),
  (0x3f3e,0x260d03), (0x4e4d,0x6158302625240e0d0c),
  (0x4e1c174d,0x5c582b2625240e0d0c), (0x4b4a1c1649,0x26252421201f),
  (0x4e221d17164d,0x5c54302625240e0d0c), (0x4e221d1c164d,0x61542b2625240e0d0c),
  (0x4e4d44433f3e,0x6154302624210e0d02), (0x4e4d44433f1c173e,0x5c542b2624210e0d02),
  (0x4e4d44433f221d1c163e,0x61582b2624210e0d02), (0x4e4d44433f221d17163e,0x5c58302624210e0d02),
  (0x311643,0x6a4e4a241503), (0x46451d1843,0x4a46302b191814130d03),
  (0x4b4a221c181649,0x1a1918151413), (0x4b4a2218171549,0x4a4946454443),
  (0x46451d1c1817161543,0x49454443302b1a150d03)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node11

end Support425.Case4
