import Binary425Exact.SupportOne.Layer04

/-! Forced supports for the 110-product system, proved in dependency order.
Each node checks all 8191 nonzero sums of its thirteen forms. -/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case1
open SupportTree425 SupportDecode425 SupportAction425

namespace Node29

def banned : ℕ := 0x2e85691abff3fdac43ff3ff5440

def rows : List ℕ := [
  0x9, 0xd08, 0xe08, 0x1308, 0x15, 0x16,
  0x17, 0x18, 0x1d, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413f3d,0x5405), (0x41403d,0x2d09),
  (0x4b4947,0x5605), (0x4b4947413f3d,0x5654),
  (0x464543,0x620e0a), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x504f4c,0x3109), (0x504f4c41403d,0x312d),
  (0x504f4e4d4645440e0843,0x605733), (0x4b4847464342413e0d083d,0x6c5727),
  (0x464342,0x622e03), (0x504f4e4d4b4a49484645444341403f3e,0x6d2c01),
  (0x4e0e0844,0x615e5733), (0x49440d083f,0x6e6b5727),
  (0x4542,0x2e0e0a03), (0x4f4c4a474542403d,0x2c0e0801),
  (0x504f4d464543,0x61605e), (0x4b49484746444342413f3e3d,0x6e6c6b),
  (0x504e4c4b4947413f3d,0x53520a08), (0x504f4c4b4a4741400e0d3d,0x695c3327),
  (0x504f1d184d,0x5c590e0a), (0x504e4d1d17154c,0x69650e08),
  (0x4c4740130d3f,0x4b3f33270a080604), (0x42083e,0x6b63534f330e06),
  (0x47423f0e093e,0x5c574f4b2c0c0a), (0x504f4c403e,0x613103),
  (0x504f4c3f3e3d,0x6e3101), (0x5046454341403d,0x622d0c08),
  (0x4c4742403f0e0d083e,0x635e524f270e04), (0x403e,0x610903),
  (0x844,0x6e6b635633), (0x413e3d,0x612d03),
  (0x4b494741403e,0x615601), (0x504f4c4a494846444342403f1d17150e0d3e,0x6d655c3327),
  (0x3f3e3d,0x6e0901), (0x403f3d,0x6e610301),
  (0x41403e,0x610501), (0x41403f3e,0x6e2d01),
  (0x50454241,0x2e0c080501), (0x4d48454442130e093e,0x635e56533f0e08),
  (0x3f3d,0x54090301), (0x413f3e3d,0x6e0503),
  (0x403f3e3d,0x615401), (0x4f4a130e40,0x6e69615c4b3f),
  (0x4e4c49473f3d,0x535206040301), (0x4a474542403d,0x312c0c0a01),
  (0x4e49440e0d083f,0x63615e5627), (0x4b4744413e0d083d,0x6b57562703),
  (0x504f4c4b4a4741403d,0x2e2c0604), (0x4b4a494841403f1d1816153e,0x6d6c692d2a290c0601),
  (0x3e,0x6e5403), (0x403d,0x2d050301),
  (0x41403f,0x542d0301), (0x50464543,0x620c0908),
  (0x4542403e,0x612e0e0a09), (0x49443f0d083e,0x6b57542703),
  (0x4b4947413f3e3d,0x6e5603), (0x4b4847413e1d1816153d,0x62605c2d2a290c0403),
  (0x504e4c4846444342130e3e,0x6e6c5e4b3f), (0x4b4746454443413e0d09083d,0x6d6357534b2703),
  (0x4f4e4d4c4b4947464543413f130e3d,0x6b61604b3f), (0x4d4c4b4a4746454341401d180e0d3d,0x6962593327)]

def kids : List ℕ := [
  0x2e85691abff3ffac43ff3ff5440]

noncomputable def sub : List ℕ := [
  0x36]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  .stop

noncomputable def seeds : List (ℕ × Paths) := [
  (Node24.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node24.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node29

namespace Node30

def banned : ℕ := 0x2e85691abff3ff9ff3503ff5440

def rows : List ℕ := [
  0x907, 0xd, 0xe, 0x1307, 0x15, 0x16,
  0x17, 0x18, 0x1d, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413e3d,0x6103), (0x41403d,0x2009),
  (0x504f1d1816154c,0x2409), (0x504f4c41401d1816153d,0x2420),
  (0x46431d18161542,0x6203), (0x464342413e1d1816153d,0x6261),
  (0x4b4a1d18161549,0x560e0c), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x4b492b47,0x6b5e28), (0x4b4a1d18161547,0x220604),
  (0x504f4c4b4a4746454241401d1816153d,0x1f0402), (0x4b49484746444342413f3e3d,0x6e6c6b),
  (0x504f4e4b4a49,0x545352), (0x4c424013073e,0x573f331b0c080602),
  (0x4b4847464342413e0d083d,0x6c5727), (0x4b4947,0x562205),
  (0x3f,0x6e6105), (0x464342413f3e1d1816153d,0x6e6205),
  (0x4f4c4a474542401d1816153d,0x1f0e0801), (0x504f4c464542414009073d,0x694f331b),
  (0x504b4641,0xe08040201), (0x504f4e4d4b4a49484645444341403f1d1816153e,0x6d1f01),
  (0x403e3d,0x6e540501), (0x413f3e3d,0x6e0503),
  (0x46434241401d1816153f,0x625401), (0x41403f,0x540301),
  (0x403f3e3d,0x615401), (0x4a1d18161549,0x56060504),
  (0x504d4c464342413e3d,0x605e0c08), (0x4f45130940,0x6e6957544f3f),
  (0x49440d083f,0x6e6b5727), (0x4a1d18161547,0x220e0c05),
  (0x504f4c46454241403d,0x221f0602), (0x504f18174e,0x4f4d0e0c),
  (0x4d4c43423e3d,0x605e06050201), (0x504e4d1716154c,0x69650e08),
  (0x504d4c4b4948474413093f,0x6e6b57523f), (0x4a49484745444342403f3e3d,0x605c534f040201),
  (0x504f4c4b494746454241403d,0x561f060502), (0x4b46444342413f3e1716150d083d,0x6e65605c5727),
  (0x4f4e4d4c4b4a49464342413e13093d,0x6c5754533f), (0x4a49484745444342403f3e1d1716153d,0x605c5654524d040201),
  (0x4e4c4b4a4946454241401d17161509073d,0x69564d331b)]

def kids : List ℕ := [
  0x2e85691abff3ffac43ff3ff5440, 0x2e85691abff3ffbff3503ff5440]

noncomputable def sub : List ℕ := [
  0x322422201f1e1d, 0x32]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  (.next 1 0x8ea1683abff3ff2e03ffbff5404 false (.next 2 0x3ff270322bff10ea26bffbff0454 false (.next 3 0xf03ff3ff382a0e926bffbff0154 false (.next 2 0x96a0ebff09aac83ff3ffbff5104 false (.next 3 0x8ea1683abff1c83ff3ffbff5404 false (.next 1 0x2e85691abff3ffbff3503ff5440 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)

noncomputable def seeds : List (ℕ × Paths) := [
  (Node24.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node24.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node30

namespace Node31

def banned : ℕ := 0x2e85691abff3ffac43bf3ff5440

def rows : List ℕ := [
  0x9, 0xd08, 0xe08, 0x1308, 0x15, 0x16,
  0x17, 0x18, 0x1d, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413f3d,0x5405), (0x41403d,0x2d09),
  (0x4b4947,0x5605), (0x4b4947413f3d,0x5654),
  (0x464543,0x620e0a), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x504f1d164c,0x3109), (0x504f4c41401d163d,0x312d),
  (0x4b4847464342413e0d083d,0x6c5727), (0x504f4e4d4645441d160e0843,0x605733),
  (0x464342,0x622e03), (0x4b49484746444342413f3e1716153d,0x6d6965),
  (0x4542,0x2e0e0a03), (0x4e0e0844,0x615e5733),
  (0x4f4c4a474542401d163d,0x2c0e0801), (0x504e4d1716154c,0x69650e08),
  (0x504f4e4d4b4a49484645444341403f1d163e,0x6d2c01), (0x504f4c4b4a4741401d163d,0x2e2c0604),
  (0x504f18164d,0x5c590e0a), (0x504f4c4b4a4741401d160e0d3d,0x695c3327),
  (0x49440d083f,0x6e6b5727), (0x504542403e,0x612e0c08),
  (0x504f4d4645181643,0x625c59), (0x4c4740130d3f,0x4b3f33270a080604),
  (0x504f4c3f3e1d163d,0x6e3101), (0x3f3e3d,0x6e0901),
  (0x3e,0x6e5403), (0x41403e,0x610501),
  (0x413f3e3d,0x6e0503), (0x403f3e3d,0x615401),
  (0x4b494741403e,0x615601), (0x4b4947413f3e3d,0x6e5603),
  (0x504f4c401d163e,0x613103), (0x5046454341403d,0x622d0c08),
  (0x403e,0x610903), (0x403f3d,0x6e610301),
  (0x41403f3e,0x6e2d01), (0x50454241,0x2e0c080501),
  (0x5045423f3d,0x542e0c0801), (0x4a474542403d,0x312c0c0a01),
  (0x47423f0e093e,0x5c574f4b2c0c0a), (0x4d48454442130e093e,0x635e56533f0e08),
  (0x4b49484746444342413f3e3d,0x6e6c6b), (0x413d,0x6e61542d),
  (0x413e3d,0x612d03), (0x4542403e,0x612e0e0a09),
  (0x4e49440e0d083f,0x63615e5627), (0x4e4c49473f1d163d,0x535206040301),
  (0x4b4744413e0d083d,0x6b57562703), (0x504e4c4b4947413f130e3d,0x6b5e4b3f),
  (0x3f3d,0x54090301), (0x403d,0x2d050301),
  (0x844,0x6e6b635633), (0x945,0x6e6963544f4b),
  (0x50464543,0x620c0908), (0x41403f3d,0x6e610905),
  (0x46431d1842,0x61605e5c592e03), (0x4e490e0d3f,0x6e6b615e3327),
  (0x49443f0d083e,0x6b57542703), (0x46431d180e0d42,0x6961605e59332c27060403),
  (0x4b4847413e1d1816153d,0x62605c2d2a290c0403), (0x47423f1d16130e0d083e,0x5e57524f4b3f270c0a0804),
  (0x504e4c4846444342130e3e,0x6e6c5e4b3f), (0x4b4a494841403f1d1816153e,0x6d6c692d2a290c0601),
  (0x4b4746454443413e0d09083d,0x6d6357534b2703), (0x4d4c4b4a4746454341401d180e0d3d,0x6962593327),
  (0x4f4e4d4c4b4947464543413f1d16130e3d,0x6b61604b3f), (0x504f4c4a494846444342403f1d17150e0d3e,0x6d655c3327)]

def kids : List ℕ := [
  0x2e85691abff3ffac43ff3ff5440]

noncomputable def sub : List ℕ := [
  0x23]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  .stop

noncomputable def seeds : List (ℕ × Paths) := [
  (Node24.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node24.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node31

namespace Node32

def banned : ℕ := 0x2e85691abff3ffac43ef3ff5440

def rows : List ℕ := [
  0x9, 0xd08, 0xe08, 0x1308, 0x15, 0x16,
  0x17, 0x18, 0x1d, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413f3d,0x5405), (0x41403d,0x2d09),
  (0x504f4c,0x3109), (0x504f4c41403d,0x312d),
  (0x504f4e4d4645440e0843,0x605733), (0x4b4847464342413e1d160d083d,0x6c5727),
  (0x4b491d1647,0x5605), (0x4b4947413f1d163d,0x5654),
  (0x464543,0x620e0a), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x464342,0x622e03), (0x504f4e4d4b4a49484645444341403f1d163e,0x6d2c01),
  (0x4e0e0844,0x615e5733), (0x504f4d464543,0x61605e),
  (0x4542,0x2e0e0a03), (0x49441d160d083f,0x6e6b5727),
  (0x4f4c4a474542401d163d,0x2c0e0801), (0x4b49484746444342413f3e3d,0x6e6c6b),
  (0x504e4c4b4947413f1d163d,0x53520a08), (0x504f4c4b4a4741400e0d3d,0x695c3327),
  (0x504f1d184d,0x5c590e0a), (0x504e4d1716154c,0x69650e08),
  (0x4c4740130d3f,0x4b3f33270a080604), (0x42083e,0x6b63534f330e06),
  (0x403e,0x610903), (0x3f3e3d,0x6e0901),
  (0x504f4c403e,0x613103), (0x504f4c3f3e3d,0x6e3101),
  (0x4a47413f18153d,0x542a290e0c), (0x844,0x6e6b635633),
  (0x413e3d,0x612d03), (0x41403f3e,0x6e2d01),
  (0x4b494741401d163e,0x615601), (0x4c4742403f0e0d083e,0x635e524f270e04),
  (0x504f4c4a494846444342403f1716150e0d3e,0x6d655c3327), (0x403f3d,0x6e610301),
  (0x41403e,0x610501), (0x50454241,0x2e0c080501),
  (0x4c48442a0e40,0x635e5756531c0e0c03), (0x5046454341403d,0x622d0c08),
  (0x3f3d,0x54090301), (0x413f3e3d,0x6e0503),
  (0x403f3e3d,0x615401), (0x4f4a130e40,0x6e69615c4b3f),
  (0x4e4c49473f1d163d,0x535206040301), (0x4a474542401d163d,0x312c0c0a01),
  (0x4b4744413e0d083d,0x6b57562703), (0x4b454442413f3e093d,0x696356534b0c04),
  (0x4b4a494841403f18153e,0x6d6c692d2a290c0601), (0x46444342413f3e09083d,0x6d534b332e0e0a05),
  (0x3e,0x6e5403), (0x41,0x9050301),
  (0x403d,0x2d050301), (0x50464543,0x620c0908),
  (0x443f3e083d,0x6b6356330901), (0x464342413f3e3d,0x6e622e05),
  (0x4b4847413e1d1816153d,0x62605c2d2a290c0403), (0x504f4c4a494542403f3e,0x6e562c0e0a0604),
  (0x4b4746454443413e0d09083d,0x6d6357534b2703), (0x504e4c48464443421d16130e3e,0x6e6c5e4b3f),
  (0x4d4c4b4a4746454341401d180e0d3d,0x6962593327), (0x4f4e4d4c4b4947464543413f1d16130e3d,0x6b61604b3f)]

def kids : List ℕ := [
  0x2e85691abff3ffac43ff3ff5440]

noncomputable def sub : List ℕ := [
  0x21]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  .stop

noncomputable def seeds : List (ℕ × Paths) := [
  (Node24.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node24.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node32

namespace Node33

def banned : ℕ := 0x2e856affbff3ffac43503ff5440

def rows : List ℕ := [
  0x9, 0xd, 0xe07, 0x1307, 0x1507, 0x16,
  0x1707, 0x18, 0x1d, 0x29, 0x2a07, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413f3d,0x2005), (0x403f3e3d,0x6101),
  (0x4d4c4847454440130d09083f,0x3f270804), (0x4b491d17161547,0x2205),
  (0x4d45421d09073e,0x6e65331b0602), (0x4b4947413f1d1716153d,0x2220),
  (0x504f4e4b4a1d18161549,0x312a29), (0x4544,0x2e0a06),
  (0x4e4d4c4a451d17161540,0x6d605c), (0x470d3f,0x635733270e0c0604),
  (0x45444342,0x620e02), (0x504f4c,0x312409),
  (0x4d1d0945,0x6e65634b0e0a), (0x4c424013073e,0x573f331b0c080602),
  (0x464342,0x622e03), (0x4645444342,0x620a0603),
  (0x4d48433e,0x6d1f0e02), (0x4b49484746444342413f3e3d,0x6e6c6b),
  (0x504f4e4b4a49,0x2e2d2c), (0x47423f0d073e,0x574b271b0c0a0402),
  (0x403f,0x2d0905), (0x4d2a1d16090745,0x33201d1c1b060302),
  (0x504f2c4c,0x695c40), (0x504e1d1716154c,0x240a08),
  (0x4b4948472a1d17161544,0x6b1e1c0503), (0x41403d,0x2d2009),
  (0x41403f,0x2d0301), (0x482a44,0x6b221e1c03),
  (0x47423f0e093e,0x5c574b2c1f0c0a), (0x504f1d1716154e,0x310e0c),
  (0x504f4c4b4a4741402c0e0d3d,0x403331272009), (0x4d4b49484746444342413f3e1d1716153d,0x6d240e0a),
  (0x40,0x6e6109), (0x3f3e3d,0x6e0901),
  (0x4e1d4a,0x6e6d6c655e5c31), (0x3e,0x6e2003),
  (0x413e3d,0x612d03), (0x413f3e3d,0x6e0503),
  (0x4a2a1d1845,0x6b5e592e1e1c0c0a03), (0x46451d1642,0x2e1e1d0602),
  (0x4a474542403d,0x312c241f0c0a01), (0x4f4c4a474542403d,0x2c1f0e0801),
  (0x4d4b494743413f3d,0x6c691f060302), (0x464341403f1d163e,0x6d6b692d201e1d01),
  (0x504f4c464542414009073d,0x6933312d1b), (0x504f4c4b4a4746454241403d,0x2c1f0402),
  (0x504f4c46454241401d1816153d,0x2c2a29221f0602), (0x3f,0x6e612d05),
  (0x184a,0x6b655e590e0c), (0x4f1d184a,0x6b69626160590a0908),
  (0x41403e3d,0x6e2d0903), (0x4b492b47,0x6b5e2a28),
  (0x4a2c0e40,0x63574024), (0x45090844,0x6b694b332422),
  (0x41403f3e,0x6e2d2001), (0x504d1d184c,0x5c59310c08),
  (0x46430e0d42,0x69625c332c2722060403), (0x4b4a0e0d47,0x695c33312d27),
  (0x504c130945,0x6961573f24), (0x4f45130940,0x6e69573f31),
  (0x420e0d093e,0x635c4b332c271f0e0a0604), (0x41403f3e3d,0x61090503),
  (0x4d1d17161545,0x6c696224), (0x504f4b1d184a,0x6b6962616059060504),
  (0x4a494018173f,0x2d2a29090604), (0x46431d180e0d42,0x6961605e59332c2722060403),
  (0x4d48454442093e,0x6b634b241f0e0a), (0x4b49410e0d083f,0x6c696360312e270e09040301),
  (0x48413f3e2a083d,0x63331e1c05), (0x464542413f09073d,0x6933241b05),
  (0x504f4d451d180e0d42,0x6959332c27201f060403), (0x4846444342413f3e2b3d,0x6e6c5e2a28),
  (0x4e4c494744423f08073d,0x6b4b241b0e0a040201), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x504f4e4d4b4a49484645444341403f09073e,0x6d69332e2c221b060201), (0x4f4e4d4c4b4a49464342413e1d17161513093d,0x6c573f2c),
  (0x504f4e4d4c4b4a494847464544434241403f3e3d,0x62615e5c), (0x504f4b494847464544434241403f3e1d1716153d,0x6b69605e0e0a09)]

def kids : List ℕ := [
  0x2e856bffa1c3ffbff3503ff5440, 0x2e856bffbff3ffac43503ff5440]

noncomputable def sub : List ℕ := [
  0x55312e2d2c2a29, 0x55]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  (.next 2 0x3ffbff3ffb14146a869703ff4450 false (.next 1 0x3ffbff3ff99414c2a2962bff4414 false (.next 3 0x3ff3ffa343ffa8c162aa2bff1114 false (.next 1 0x743ffbff3ffa86946ab03ff1150 false (.next 3 0x3ff8743ffbff146a869703ff4450 false (.next 2 0x2e856bffbff3ffac43503ff5440 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)

noncomputable def seeds : List (ℕ × Paths) := [
  (Node25.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node25.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node33

namespace Node34

def banned : ℕ := 0x2e856bfda1c3ffac43ff3ff5440

def rows : List ℕ := [
  0x807, 0x907, 0xd, 0xe, 0x13, 0x15,
  0x17, 0x18, 0x1c, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x3e,0x6e03), (0x413f3d,0x4705),
  (0x41403d,0x2d09), (0x403f3e3d,0x6101),
  (0x4d484544423e,0x6d62), (0x4b4947,0x4905),
  (0x4b4947413f3d,0x4947), (0x470d3f,0x635733270e0c0604),
  (0x4c1340,0x63574b3f0e0c0a08), (0x504f4c,0x3109),
  (0x504f4c41403d,0x312d), (0x45444342,0x620e02),
  (0x45444309080742,0x6d631b), (0x481c0844,0x6e6563330e06),
  (0x4847441c0d083f,0x6e6557270c04), (0x4d48,0x6b690a06),
  (0x4f4e4a49454440130d09083f,0x5e5c3f27), (0x4e41403f2b0e3d,0x63572a2809),
  (0x4b4a181549,0x492a290e0c), (0x504f1c1716154e,0x4241310e0c),
  (0x4a47413f18153d,0x472a290e0c), (0x464442,0x480a02),
  (0x4442,0x480e0603), (0x4542,0x2e0e0a03),
  (0x504e4c4b4947464442413f3d,0x460802), (0x47423f0d083e,0x6b5748270c04),
  (0x461643,0x6c654e), (0x4844,0x6c6b622e),
  (0x4d45423e,0x6d6c6b2e), (0x4d45,0x6c696248),
  (0x4844423e,0x6d6c6948), (0x4e4a4847443f,0x6d605e2c),
  (0x4e4944403e0e0d083d,0x635e2701), (0x4f4e4a494544403f,0x462c0804),
  (0x504e4c4b49474544413f3d,0x462e0806), (0x504f4c4b4a4746454241403d,0x2c0402),
  (0x3f3d,0x47090301), (0x4a47403d,0x312e2c0e0c0301),
  (0x40,0x6e614709), (0x403d,0x2d050301),
  (0x464542,0x2e0602), (0x470e3f,0x69635c572e2c0e0c),
  (0x4d48464544433e,0x6d482e03), (0x504f4c4b4a47454441403d,0x482c0a04),
  (0x504f4e4b4a4946434241403f,0x62462c01), (0x504f4e4c4b4a4947464341403f3d,0x6d615e5c),
  (0xe4a,0x6e6963615c5731), (0x44083e,0x6b633303),
  (0x45093e,0x69634b03), (0x464443,0x622e0e06),
  (0x4e4c3f3d,0x4948460e0c0301), (0x504f4c4b4a4741403d,0x2e2c0604),
  (0x504e4c4b4947413f3d,0x48460a08), (0x504f4e4c41403f1c3d,0x6e696562605e0e0c05),
  (0x4643,0x6e6d6b69), (0x4544,0x482e0a06),
  (0x4843,0x6c6b0a0302), (0x4d43,0x6c69060302),
  (0xe4e,0x6e6b63615e5749), (0x464342,0x62482e03),
  (0x4d4643,0x6c690e0a), (0x484643,0x6c6b0e06),
  (0x4a460e43,0x6d6b63615c5731), (0x4e460e43,0x6d6963615e5749),
  (0x4b484643,0x6c6b0c0504), (0x4844421c3e,0x6e6b6548),
  (0x4b44423f3e,0x61482d0c04), (0x504542403e,0x61472e0c08),
  (0x4e4c4a42403e,0x6c6b605c462e), (0x504f4c4a0e40,0x69635c5747),
  (0x4e49440e0d083e,0x635e2d270503), (0x4f4a45130e093e,0x635c473f0903),
  (0x4d4846454443423e,0x6e6b6962), (0x4a494847441817161542,0x5e594e48060403),
  (0x4a494847451817161542,0x5e594e2e0a0403), (0x4e4d4c4a48454442403e,0x6c69605c4846),
  (0x4a494847464443403f3e3d,0x605c2e060401), (0x4a494847464543403f3e3d,0x605c480a0401),
  (0x4a49484745444342403f3e3d,0x605c040201), (0x504f4d4c484645444342160e3e,0x656360574e490e0c09),
  (0x504f4e4d4b4a49484645444341403f3e,0x6d462c01), (0x504f4e4d4c4b4a494847454441403f3e3d,0x615e5c482e03),
  (0x504f4e4d4c4b4a494847464544434241403f3e3d,0x62615e5c)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node34

namespace Node35

def banned : ℕ := 0x2e856bfdbff3ffac43503ff5440

def rows : List ℕ := [
  0x9, 0xd, 0xe07, 0x1307, 0x1507, 0x16,
  0x1707, 0x18, 0x1d, 0x29, 0x2a07, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413f3d,0x2005), (0x403f3e3d,0x6101),
  (0x4b4947,0x2205), (0x4b4947413f3d,0x2220),
  (0x4544,0x2e0a06), (0x504f4e4b4a1d18161549,0x312a29),
  (0x4b49484746444342413f3e3d,0x6e6c6b), (0x45444342,0x620e02),
  (0x4e4d4c4a4540,0x6d605c), (0x504f4c,0x312409),
  (0x4b4847464342413e0d083d,0x6c5727), (0x504e4c,0x240a08),
  (0x4c424013073e,0x573f331b0c080602), (0x464342,0x622e03),
  (0x4645444342,0x620a0603), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x40,0x6e6109), (0x504f4e,0x310e0c),
  (0x504f4e4b4a49,0x2e2d2c), (0x403f,0x2d0905),
  (0x49440d083f,0x6e6b5727), (0x4b4947403f,0x2d2209),
  (0x4b4948472a1d17161544,0x6b1e1c0503), (0x3e,0x6e2003),
  (0x504f4c4b4a4746454241403d,0x2c1f0402), (0x4b4947413f3e3d,0x6e2203),
  (0x4d4b49484746444342413f3e3d,0x6d240e0a), (0x4d45,0x6c696224),
  (0x41403e3d,0x6e2d0903), (0x4e4c,0x240e0c09),
  (0x413e3d,0x612d03), (0x41403f,0x2d0301),
  (0x413f3e3d,0x6e0503), (0x3f3e3d,0x6e0901),
  (0x4c4740130d3f,0x4b3f33270a080604), (0x41403d,0x2d2009),
  (0x4d0945,0x6d6c6b69634b0e0a), (0x4e4c4a4746454241403d,0x312c1f060502),
  (0x3f3d,0x20090301), (0x4f4a,0x6b695e5c0a0908),
  (0x403e3d,0x6e2d0501), (0x4e1716154a,0x6e6d6c655e5c31),
  (0x4a494847403f3e3d,0x62605c0e0401), (0x3f,0x6e612d05),
  (0x46,0xe0a060302), (0x403e,0x61200903),
  (0x41403f3e,0x6e2d2001), (0x4645090742,0x693324201b),
  (0x4a474542403d,0x312c241f0c0a01), (0x47423f0e093e,0x5c574b2c1f0c0a),
  (0x47423f0d073e,0x574b271b0c0a0402), (0x46434241403f,0x622e2d01),
  (0x4a494544403f,0x312c0a0904), (0x4c42400e083e,0x5e57331f0c06),
  (0x4b4948474441403f3e2a1d1716153d,0x6b611e1c09), (0x50,0xe0c0a0908),
  (0x945,0x6e69634b24), (0x94d,0x6e6c63624b),
  (0x4e4a,0x6b695e5c31), (0x4a493f,0x6e61312e2c0604),
  (0x504f094c,0x6d6b63624b310e0a09), (0x4f1d184a,0x6b69626160590a0908),
  (0x4a0e0945,0x615c574b3124), (0x4844423e,0x6d6c69241f),
  (0x4b492b47,0x6b5e2a28), (0x48080743,0x6c4b201b03),
  (0x45090844,0x6b694b332422), (0x4d080745,0x6c6b69624b1f1b0a02),
  (0x504d1d184c,0x5c59310c08), (0x4643090742,0x696233221f1b060302),
  (0x46430e0d42,0x69625c332c2722060403), (0x504c130945,0x6961573f24),
  (0x4f45130940,0x6e69573f31), (0x4d4309073e,0x6e6c332e1b),
  (0x46451d1642,0x2e1e1d0602), (0x4e4c4a0940,0x6c6b6963605c4b0e0a),
  (0x4643423f3d,0x622e200901), (0x4e44130940,0x6e69573f2e090806),
  (0x41403f3e3d,0x61090503), (0x4e4a451d1840,0x6d6059310e0a09),
  (0x46452a171542,0x6c621d1c060302), (0x504f4b1d184a,0x6b6962616059060504),
  (0x4b4947403e3d,0x6e2d2201), (0x48434008073d,0x6c4b2d1b0501),
  (0x48433f08073d,0x6c4b1b0901), (0x4f454013093e,0x69573f312003),
  (0x46431d180e0d42,0x6961605e59332c2722060403), (0x4a49464342403f,0x62312c09060403),
  (0x4d48454442093e,0x6b634b241f0e0a), (0x4843414008073f,0x6c4b2d201b01)] ++
  [
  (0x4e4a48474413093f,0x6d6c573f312c0c08), (0x4f4c4a474542403d,0x2c1f0e0801),
  (0x4e49403e2b0e0d3d,0x6e332a28270501), (0x4f4a4540130e093f,0x6e635c3f2d05),
  (0x504f45431d18090742,0x6c5c5933221f1b), (0x4a49484746440e0d43,0x696160332c2724201f),
  (0x4c4742403f130d073e,0x633f271b0e080402), (0x4e4c494744423f08073d,0x6b4b241b0e0a040201),
  (0x4d4a494846454443403e2c17150e0d3d,0x6d40332e271e1d0901), (0x504f4e4d4b4a49484645444341403f09073e,0x6d69332e2c221b060201),
  (0x504f4e4d4c4b4a494847464544434241403f3e3d,0x62615e5c)]

def kids : List ℕ := [
  0x2e856bffa1c3ffbff3503ff5440, 0x2e856bffbff3ffac43503ff5440]

noncomputable def sub : List ℕ := [
  0x4e312e2d2c2a29, 0x4e]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  (.next 2 0x3ffbff3ffb14146a869703ff4450 false (.next 1 0x3ffbff3ff99414c2a2962bff4414 false (.next 3 0x3ff3ffa343ffa8c162aa2bff1114 false (.next 1 0x743ffbff3ffa86946ab03ff1150 false (.next 3 0x3ff8743ffbff146a869703ff4450 false (.next 2 0x2e856bffbff3ffac43503ff5440 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)

noncomputable def seeds : List (ℕ × Paths) := [
  (Node25.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node25.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node35

end Support425.Case1
