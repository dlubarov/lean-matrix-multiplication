import Binary425Exact.SupportOne.Layer03

/-! Forced supports for the 110-product system, proved in dependency order.
Each node checks all 8191 nonzero sums of its thirteen forms. -/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case1
open SupportTree425 SupportDecode425 SupportAction425

namespace Node22

def banned : ℕ := 0x3e86e93c23afffbff7d03ff51c8

def rows : List ℕ := [
  0x7, 0x9, 0xd, 0xe, 0x15, 0x16,
  0x17, 0x18, 0x1c08, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x504f4c,0xb), (0x504f4c41403d,0x20),
  (0x4b4a47,0x2206), (0x4b492b47,0x6b28),
  (0x4847441c0d083f,0x6e65570c), (0x4b4a4746454241403d,0x1f02),
  (0x4f4c4a47,0x220a05), (0x4c474009083f,0x4b330a06),
  (0x3f3e3d,0x6e4701), (0x4f4e4c4b49,0x6b5d0a),
  (0x4f4c4a474542403d,0x1f0e01), (0x4c4742403f0908073e,0x631b0e02),
  (0x3f,0x6e6105), (0x504f4d4c46454342,0x6c03),
  (0x41403e3d,0x6e5403), (0x504f4d4c4645434241403e3d,0x6e6c54),
  (0x4f46454342413e0d083d,0x625748), (0x4e4d4c49480e0d090847,0x534b47),
  (0x4b1749,0x6b6559), (0x4b481c1747,0x59490c),
  (0x4f4e4d4b49484746444342413f3e3d,0x6d430e), (0x4b49484746444342413f3e1716153d,0x6d6541),
  (0x4f4c4847464544434241403f3e1c1816150d083d,0x6c57544e4d), (0x4847443f,0x6d6b6049),
  (0x464342413e1c1716153d,0x62615d4941), (0x504f4d4c4b4a480e0d090847,0x544b48),
  (0x41403f,0x54470301), (0x4b4641,0xc0a0201),
  (0x4b4a49,0x56490e0c), (0x4a474542403d,0x1f0c0a01),
  (0x4e49440e0d083f,0x636156), (0x504e4d4a494847,0x5d5453),
  (0x4e4a4847441c173f,0x6d62615956), (0x4b47464443410d083d,0x6d5753471f),
  (0x4e4d4c44432b2a290e09080742,0x6d5753471b1001), (0x4b4a494847464544434241403f3e3d,0x60530c0a),
  (0x4b4a481c47,0x6b65560e), (0x4b4a0e0d47,0x5d33),
  (0x4b4a482b1c47,0x654928220e05), (0x4f4c4b4544403f,0x5653484743),
  (0x48432b2a291c3e,0x6560100a0201), (0x4645434241403e3d,0x6d6b56530e0a),
  (0x4b4948464443413f3e,0x60531f01), (0x504d4c413e1c1716153d,0x62604743410c03),
  (0x4f4c494846454341403e,0x60564847431f01), (0x4b4847464342413e0d083d,0x6c57484743),
  (0x4a49484745444342403f3e3d,0x60530201), (0x4b4a48474645434241403e1c3d,0x6d65530a),
  (0x4b4a48474645434241403e2b2a291c3d,0x65601f100a01), (0x4e4d4c4948474443423f3e1c1716153d,0x6d494847410201),
  (0x504f4d4c4b4a48474645434241403e0e0d083d,0x636254)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node22

namespace Node23

def banned : ℕ := 0x3e85e91ebfdbc2aff37f3bf5540

def rows : List ℕ := [
  0xd, 0xe, 0x13, 0x15, 0x16, 0x17,
  0x18, 0x1c, 0x1d, 0x22, 0x29, 0x2a,
  0x2b]

noncomputable def pairs : List PairCode := [
  (0x41403d,0x3a), (0x504f221d17164c,0x17),
  (0x504f221817154c,0x31), (0x504f1d1816154c,0x24),
  (0x50,0xe0c0a08), (0x413e3d,0x6103),
  (0x413f3d,0x5405), (0x41403f3e,0x6e01),
  (0x464342,0x6203), (0x464342413e3d,0x6261),
  (0x470d3f,0x635733270e0c0604), (0x4b4947,0x5605),
  (0x4b4947413f3d,0x5654), (0x504f4c4b4a494741403f221817150e3d,0x635756),
  (0x4e17154c,0x4d420e0c), (0x504e4c4b4947413f130e3d,0x6b5e4b3f),
  (0x504f4c4b4a474140221817153d,0x39380604), (0x4b4948464443413f221d17163e,0x605301),
  (0x4d4a451c1640,0x6d60534d0e0c), (0x40,0x6e6154),
  (0x41,0x50301), (0x3f3d,0x540301),
  (0x403f3e,0x6e0503), (0x41403f3d,0x6e6105),
  (0x46434241,0x620501), (0x4643423f3d,0x625401),
  (0x504f1c18154c,0x6e6d6c6b65), (0x464342403f3e,0x6e6205),
  (0x4e41403f1c173d,0x6d6c6b61590e0c05), (0x481d1c18170e44,0x6d6b6360574238370e0c),
  (0x4c48474442403f221c1816130e3e,0x6d6c534b423f0a08), (0x4d4c4847454442403f221817153e,0x6d6b625e)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node23

namespace Node24

def banned : ℕ := 0x2e85691abff3ffac43ff3ff5440

def rows : List ℕ := [
  0x7, 0x9, 0xd08, 0xe08, 0x1308, 0x15,
  0x16, 0x17, 0x18, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413f3d,0x5405), (0x41403d,0x2d09),
  (0x4b4947,0x5605), (0x4b4947413f3d,0x5654),
  (0x464543,0x620e0a), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x504f4c,0x3109), (0x504f4c41403d,0x312d),
  (0x504f4e4d4645440e0843,0x605733), (0x4b4847464342413e0d083d,0x6c5727),
  (0x4b4947464442413f08073d,0x6b4b1b), (0x504f4d464543,0x61605e),
  (0x4b49484746444342413f3e3d,0x6e6c6b), (0x4f4c4a474542403d,0x2c0e0801),
  (0x4b49484746444342413f3e1716153d,0x6d6965), (0x504e4d1716154c,0x69650e08),
  (0x4542,0x2e0e0a03), (0x464342,0x622e03),
  (0x4e0e0844,0x615e5733), (0x504f4e4d4b4a49484645444341403f3e,0x6d2c01),
  (0x504f4c4b4a4741400e0d3d,0x695c3327), (0x504f18164d,0x5c590e0a),
  (0x49440d083f,0x6e6b5727), (0x504e4c4b4947413f3d,0x53520a08),
  (0x504b4641,0xe08040201), (0x4c4740130d3f,0x4b3f33270a080604),
  (0x5046454341403d,0x622d0c08), (0x403f3d,0x6e610301),
  (0x3e,0x6e5403), (0x3f3e3d,0x6e0901),
  (0x504f4c3f3e3d,0x6e3101), (0x4b4947413f3e3d,0x6e5603),
  (0x403e,0x610903), (0x4543,0x62060302),
  (0x504f4c403e,0x613103), (0x4a484543403e,0x605c0c0902),
  (0x4c4742403f0e0d083e,0x635e524f270e04), (0x413e3d,0x612d03),
  (0x41403e,0x610501), (0x41403f3e,0x6e2d01),
  (0x4b494741403e,0x615601), (0x403d,0x2d050301),
  (0x464542,0x2e0602), (0x42083e,0x6b63534f330e06),
  (0x413f3e3d,0x6e0503), (0x4d48454442130e093e,0x635e56533f0e08),
  (0x41403f,0x542d0301), (0x403f3e3d,0x615401),
  (0x4e4d4c484341403e3d,0x6d534f2d0c02), (0x40,0x6e615409),
  (0x46,0xe0a060302), (0x3f3d,0x54090301),
  (0x844,0x6e6b635633), (0x4e4d4c444342,0x6c690c0902),
  (0x4e4c49473f3d,0x535206040301), (0x4a474542403d,0x312c0c0a01),
  (0x4e49440e0d083f,0x63615e5627), (0x4b494741403f3d,0x6e615609),
  (0x4b4744413e0d083d,0x6b57562703), (0x504f4c4b4a4741403d,0x2e2c0604),
  (0x4b4a494841403f18153e,0x6d6c692d2a290c0601), (0x504e4c4846444342130e3e,0x6e6c5e4b3f),
  (0x504f4c4b4a4746454241403d,0x2c0402), (0x4e4b47454342410e0d09073d,0x6d615e53271b),
  (0x4d45,0x6c6962524f), (0x41403f3d,0x6e610905),
  (0x50454241,0x2e0c080501), (0x50464543,0x620c0908),
  (0x4542403e,0x612e0e0a09), (0x4f4a130e40,0x6e69615c4b3f),
  (0x464342413e3d,0x62612e2d), (0x464544090843,0x6e6d534b33),
  (0x49443f0d083e,0x6b57542703), (0x47423f0e093e,0x5c574f4b2c0c0a),
  (0x4d4c4a4846403e,0x615e5c310c02), (0x4b4847413e18153d,0x62605c2d2a290c0403),
  (0x4a4845434018163e,0x62615e590c0902), (0x504f4c41400e0908073d,0x6c60574f2d1b0c02),
  (0x504f4c464342414018153d,0x622c2a2903), (0x4a49484745444342403f3e3d,0x605c534f040201),
  (0x4b4746454443413e0d09083d,0x6d6357534b2703), (0x4f4e4d4c4b4947464543413f130e3d,0x6b61604b3f),
  (0x4d4c4b4a47464543414018160e0d3d,0x6962593327), (0x504f4c4a494846444342403f1716150e0d3e,0x6d655c3327)]

def kids : List ℕ := [
  0x3e86ebff23afffbff7d03ff51c8, 0xae8d6d1ebff3ffbc43ff7ff5c42]

noncomputable def sub : List ℕ := [
  0x695e5c565453524f4d403f312e2d2c2a2927090804, 0x6c60574f311b0c02]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  (.next 1 0x3ff23a83e8aefc83ff7ffbff158c false (.next 2 0xf83ff7269a6fff362bffbff0d94 false (.next 3 0x3ff678266f86bff3a2bffbff2714 false (.next 2 0x3ff25a876c9ebff7e03ffbff1724 false (.next 1 0x136e4ebff21ebffbc43ff7ff7142 false (.next 3 0xae8d6d1ebff3ffbc43ff7ff5c42 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)

noncomputable def seeds : List (ℕ × Paths) := [
  (Node02.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node02.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node24

namespace Node25

def banned : ℕ := 0x2e856bffa1c3ffbff3503ff5440

def rows : List ℕ := [
  0x8, 0x907, 0xd07, 0xe07, 0x13, 0x15,
  0x16, 0x1707, 0x18, 0x29, 0x2a07, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x41403d,0x2009), (0x403f3e3d,0x6101),
  (0x504f4c,0x2409), (0x504f4c41403d,0x2420),
  (0x4544,0x480a06), (0x46432a42,0x6c1e1c),
  (0x504f4e4b4a181749,0x494241), (0x504f4c4b4a4746454241403d,0x1f0402),
  (0x4b492b47,0x6b5e28), (0x4f4e4a494544403f,0x460804),
  (0x45444342,0x620e02), (0x4b4a49,0x490e0c),
  (0x504f4d4c4645434241403e3d,0x6e6c69), (0x4b4947,0x492205),
  (0x47423f0e093e,0x5c574b1f0c0a), (0x504f4e4b4a49,0x484746),
  (0x504d4c464342413e13093d,0x6c573f), (0x4e4a4847443f,0x6d605e),
  (0x4b4a47,0x220604), (0x504f4c464542414009073d,0x69331b),
  (0x464342,0x624803), (0x504f4d4c4b4a48474645434241403e3d,0x6d0e04),
  (0x4f45130940,0x6e69573f), (0x4645444342,0x620a0603),
  (0x47423f0d073e,0x574b271b0c0a0402), (0x403f,0x470905),
  (0x3e,0x6e2003), (0x504f4d4c2a45,0x691e1c0903),
  (0x3f,0x6e6105), (0x413f3d,0x472005),
  (0x413f3e3d,0x6e470503), (0x403e3d,0x6e0501),
  (0x4a0e0945,0x615c574b24), (0x504f4c403f,0x472405),
  (0x4844,0x6c6b6222), (0x41403f,0x470301),
  (0x504e4c4b4947464442413f3d,0x461f0802), (0x40,0x6e614709),
  (0x4a474542403d,0x241f0c0a01), (0x504b4a4941403d,0x49200a08),
  (0x403d,0x20050301), (0x504f4c41403e3d,0x6e2403),
  (0x413d,0x6e614720), (0x413e3d,0x614703),
  (0x504b4a49,0x490a0908), (0x4e4d4c4a4540,0x6d605c46),
  (0x41403f3e,0x6e472001), (0x504f4d4c4b4a4847,0x6b690a0904),
  (0x41403e3d,0x6e0903), (0x4644080742,0x6b4b22201b),
  (0x4e4d4a4745423f3e,0x62605e1f), (0x504f4d4a484744400e093f,0x615e574b4609),
  (0x4d4c4847454440181716153f,0x6261605946), (0x50,0xe0c0a0908),
  (0x4e0e0844,0x615e57493322), (0x504f2c4c,0x695c4240),
  (0x4645181543,0x62481e1d0e0a), (0x4d4b4a0e0949,0x6e6d60574b48),
  (0x46452a181543,0x6c1d1c0e0a03), (0x4b4a4945444342,0x62490c02),
  (0x844,0x6e6b633322), (0x4a47,0x220e0c05),
  (0x4b480d0847,0x6c62615727), (0x4d4309073e,0x6e6c331b),
  (0x484308073e,0x6e6c4b481b), (0x41403f3e3d,0x61090503),
  (0x4f4d4c4a4847,0x6b69080605), (0x4e4c44423f3d,0x4946221f0c0601),
  (0x4f4e4b49474544403f,0x46220806), (0x504f4e46454441403f,0x49460c0201),
  (0x4e4c4b4a4744423f3d,0x49461f0c0401), (0x4b4a49484645440e0943,0x60574b201f),
  (0x4e4c4a47464442413f3d,0x49461f0a0902), (0x4645434241403e1816153d,0x6e6c650e0a09),
  (0x3f3e,0x61200503), (0x945,0x6e69634b24),
  (0x4a49,0x49060504), (0x848,0x6e6c636233),
  (0x3f3e3d,0x6e470901), (0x4b443f,0x6d6b6962610c04),
  (0x4f4c4a47,0x24220a0805), (0x4a0e0848,0x6c6962615c5733),
  (0x48474342,0x61605c49480a0502), (0x4a494544,0x49480a0504),
  (0x4b4947403f,0x49472209), (0x4b4947403d,0x4922200301),
  (0x4b470d0945,0x6961574b332724), (0x46442a181542,0x6c621d1c0a0302),
  (0x4c424013073e,0x573f331b0c080602), (0x45423f18153e,0x61201e1d0e0a05)] ++
  [
  (0x504f4c3f3e3d,0x6e472401), (0x49443f0d083e,0x6b5749272003),
  (0x4d433f09073d,0x6c47331b0901), (0x4841403f083e,0x6c636247332001),
  (0x4d48454442093e,0x6b634b48241f0e0a), (0x4a494645444342,0x62490a050403),
  (0x46432a18161542,0x6e6d6b69651e1c), (0x4b45424018153d,0x201e1d0c0a060401),
  (0x4645434241403e3d,0x6d6b690e0a09), (0x4a4745424018153d,0x22201e1d0c0a01),
  (0x4f4a3f3e2c130e3d,0x6e4b42403f0901), (0x4f4d4c4a4818161547,0x6e6d6c65080605),
  (0x504f4d4c4b4a4818161547,0x6e6d6c650a0904), (0x504f4d4c484645434241403e3d,0x6d220e06),
  (0x504f4e4d4c46434241403f3e3d,0x605e480c0a05), (0x4a4947454442403f0e0d09083d,0x6e6c604b48271f01),
  (0x504e4d4c4b49484746444342413f3e3d,0x6d460e08), (0x504f4e4d4b4a49484645444341403f08073e,0x6d6b4b4846241b0a0201),
  (0x504f4e4d4c4b4a494847464544434241403f3e0e0d09083d,0x6b62615e4b4827240a04)]

def kids : List ℕ := [
  0x3ebff3ffbffb4eb8c7ff6f8454a, 0xee8d6ffff9c3ffbff3d03ff5e40]

noncomputable def sub : List ℕ := [
  0x696261605e5c5949484746424140272422201f1e1d1b090402, 0x6c6b60574b4948240c0a]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  (.next 0 0x3ff03ebffbffb8c34eef47ff151a false (.next 3 0x5ebff3ffbffb4c38edf47ff451a false (.next 1 0x3ffbff21ebffb5c7aadf03ff4538 false (.next 0 0x3ff3ffbffa1eb9af6c7ff1f01568 false (.next 2 0x1daebc7ffb16bff3ffbff3d06d10 false (.next 3 0x1dc6baf16bffbff3ffbff3d03d10 false (.next 1 0xd68eef5c7ffbff3ffbff3d05b10 false (.next 0 0xee8d6ffff9c3ffbff3d03ff5e40 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)
    .stop)

noncomputable def seeds : List (ℕ × Paths) := [
  (Node01.banned, path0)]

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children : ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  intro y m
  simp only [seeds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl
  · exact fun {_} => Node01.forced

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub children inputs outputs masks sums

end Node25

namespace Node26

def banned : ℕ := 0x2e85691abef1c2bff3ff3ff5440

def rows : List ℕ := [
  0x7, 0x9, 0xd, 0xe, 0x13, 0x16,
  0x17, 0x18, 0x1c, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413e3d,0x6103), (0x413f3d,0x5405),
  (0x41403d,0x3a09), (0x41403f3e,0x6e01),
  (0x504f4c,0x3e09), (0x504f4c41403d,0x3e3a),
  (0x4c1340,0x63574b3f0e0c0a08), (0x46431c17161542,0x6203),
  (0x4b4a47464542,0x38370402), (0x504f4c4b4a4741403d,0x39380604),
  (0x504f4c46454241403d,0x39370602), (0x4e4d4c4a4847454442403f130e093e,0x635e523f0e08),
  (0x4b491c17161547,0x5605), (0x42073e,0x634b331b0e0a0602),
  (0x470d3f,0x635733270e0c0604), (0x504f4e4d4b4a49484645444341403f3e,0x6d01),
  (0x484744423f17163e,0x615e5954524d), (0x4c4742403f130d073e,0x633f271b0e080402),
  (0x4645181542,0x38350602), (0x4b4a181547,0x37350604),
  (0x4b4847464342413e3d,0x605c0c04), (0x4b4947464442413f3d,0x534f0a02),
  (0x46454241402c09073d,0x5c40331b), (0x4b492b47,0x6b5e3728),
  (0x46432a42,0x6c52381c), (0x504f4e4d4b4a494846454443,0x6e6d),
  (0x4d4c3e3d,0x62605e0e0a0501), (0x4c130e0940,0x6c6b6360533f0e08),
  (0x4b4a1c18171649,0x5637350e0c), (0x504f4c454241403d,0x39370e0a03),
  (0x4b4847413e2a0d083d,0x5752271c), (0x46451c18171643,0x6238350e0a),
  (0x504f4c4a4741403d,0x39380e0c05), (0x413f3e3d,0x6e3a0503),
  (0x4b4947413f17153d,0x53524f4d), (0x464342413e16153d,0x605e5c59),
  (0x4b49473e1c1716153d,0x61560901), (0x504a47454241,0x38370e0801),
  (0x464442413f2b08073d,0x5e4b281b), (0x3e3d,0x61090501),
  (0x41403e,0x613a0501), (0x41403f,0x543a0301),
  (0x41403e3d,0x6e540903), (0x41403f3d,0x6e610905),
  (0x504f2c4c,0x695c4f4540), (0x504f4c3e3d,0x613e0501),
  (0x504f4c3f3d,0x543e0301), (0x4643423f1c1716153d,0x62540901),
  (0x4b4947403f1c1716153e,0x6e560903), (0x504f4c4643423f1c1716153d,0x62543e01),
  (0x504f4c4b49473e1c1716153d,0x61563e01), (0x3f3d,0x54090301),
  (0x4e4c3f3d,0x5653520e0c0301), (0x4d17150e45,0x6d6963605754534d0e0c),
  (0x504f4c41403e3d,0x6e543e03), (0x504f4c41403f3d,0x6e613e05),
  (0x504f4c4b494746434241,0x62563e01), (0x504f4c4b4947403f1c1716153e,0x6e563e03),
  (0x504f4c464342403f1c1716153e,0x6e623e05), (0x504f4c4b4947454442403f083e,0x6b6339330e0a),
  (0x504c4b4a494846454443130e0940,0x6360533f09), (0x4e4d4c4b4a49484645444341403f3d,0x6d613e05),
  (0x4e4d4c4b4a494845444241403e1715130e093d,0x635e534f4d3f0e08), (0x4e4d4c4a48474645444341403f1615130e093d,0x63605c59523f0e08),
  (0x3e,0x6e543a03), (0x3f,0x6e613a05),
  (0xe4e,0x6e6b63615e5756), (0x94d,0x6e6c636254524b),
  (0x413f3e,0x61540901), (0x4c0940,0x6c63605e524b0e0a),
  (0x464342403f3e,0x6e62450905), (0x4b494741403e,0x6156453a01),
  (0x46434241403f,0x6254453a01), (0x4b4a494846454443,0x6c6b0c0a),
  (0x464342401c1716153d,0x623a0501), (0x4b4947401c1716153d,0x563a0301),
  (0x4b494744413f3e083d,0x6b63373303), (0x4b4947413f3e1c1716153d,0x6e563a03),
  (0x464342413f3e1c1716153d,0x6e623a05), (0x4b4947464442413f08073d,0x6b4b371b),
  (0x504f4e4d4a48474645444341403f3d,0x6d61564509), (0x403f3e,0x6e090503),
  (0x4c0e40,0x6b635e5753520e0c), (0x4b490847,0x6d6963623e39330e0605),
  (0x504e1c164c,0x4f4d0a08), (0x4b4948464443,0x61605c54534f),
  (0x4f4c4a474542,0x3e38370e080503), (0x45434009073d,0x69624f3e331b0501),
  (0x4a49400e0d3d,0x695c563e33270301), (0x4d1c1716150e45,0x6d6963605756524f0e0c)] ++
  [
  (0x4e1c171615094a,0x6d6963625e5c534b0e0a), (0x504a474641403d,0x3e39380e0806050302),
  (0x4b4947464342403f3e,0x6e625609), (0x4d1c171615130e0945,0x6d6c69635e564f3f0e08),
  (0x4e1c171615130e094a,0x6d6b6963625c523f0e08), (0x454443403f1c1716153e,0x6d6b690e090502),
  (0x4b494741403f1c1716153d,0x6e615609), (0x46434241403e1c1716153d,0x6e625409),
  (0x4e4d4c4a4847454442403f3e,0x6d62563e), (0x504f4c4b4947464342403f3e,0x6e62563e),
  (0x504d4c464342413e1c1716153d,0x605e0c08), (0x504e4c4b4947413f1c1716153d,0x53520a08),
  (0x4e4d4c4a484746454443403f3e,0x6d56453e03), (0x4e4d4c4b4a4948454442403f3e,0x6d62453e05),
  (0x4e4d4c4b4a49484645444341403e3d,0x6d543e03), (0x504f4e4d4b4a494845444241403e3d,0x6d62544509),
  (0x46430842,0x6d6963563e39330e0603), (0x48080743,0x6c544b381b03),
  (0x490d0844,0x6b6157372705), (0x48474342,0x61605c0a0502),
  (0x504d13094c,0x6c626157523f), (0x4e4a472a3f,0x6d6b605e5245391c03),
  (0x4b48161547,0x5e590c04), (0x4644171542,0x524d0a02),
  (0x46452a181543,0x6c52351c0e0a03), (0x504d1c1613094c,0x6c6261575654534f4d3f),
  (0x4f4a45130e0940,0x63615c544f3f3e), (0x4e4c41401c163d,0x4f4d3a0e0c),
  (0x4d4c41401c173d,0x5c593a0e0a), (0x4b464443413f3d,0x6256534f0c04),
  (0x4847434241403e,0x605c3a0a0201), (0x4f4c4a4745181542,0x3a39350e080503),
  (0x4541403e2a1c163d,0x6d6c6b69544d381c0e0a09), (0x4a41403f2b1c173d,0x6d6c6b69615937280e0c09),
  (0x4e4a484744130e093f,0x636260523f3e39370e08), (0x4d48454442130e093e,0x635e56533f3e39380e08),
  (0x504b4542414018153d,0x3a38350e0806050403), (0x4b494442410e0d093d,0x6c6b63604f4b33270a0403),
  (0x504f4c451c1716150940,0x6963614f4b), (0x484744423f0e0d09083e,0x6b6260564f4b38270a04),
  (0x4f4a46423f3e130e073d,0x69635c453f331b01), (0x4f4c4b4a49451c18171642,0x563a39350e0803),
  (0x4f4c4a4746451c18171643,0x623a39350e0805), (0x4e4a454443403f16150e3e,0x6c63615957450c090502),
  (0x4b4a484744413f3e181716083d,0x656337330e050403), (0x504f4c4b4947454442403f093e,0x6963534b450e06),
  (0x4e4c4a48474442403f130e09083e,0x6d6c5e564f3f39330806), (0x504c4a48474544424117160e0d0840,0x636159544f4d3827080401),
  (0x4e4d4c4b4a494845444241403e1715093d,0x6b63524f4d4b0e0a), (0x4e4d4c4a48474645444341403f16150e3d,0x6c635e5c59570e0c)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node26

namespace Node27

def banned : ℕ := 0x2e85691abef3ffbff3ff3a05440

def rows : List ℕ := [
  0x7, 0xd, 0xe, 0x1308, 0x15, 0x16,
  0x17, 0x18, 0x1c, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x41403d,0x1309), (0x41403f3e,0x6e01),
  (0x504f4c,0x1709), (0x504f4c41403d,0x1713),
  (0x504e4c46441c181716130e080742,0x5e3f1b), (0x504f4e4d4b4a494846454443,0x6e6d),
  (0x504f4e4d4b4a49484645444341403f3e,0x6d01), (0x46451c18171643,0x620e0a),
  (0x470d3f,0x635733270e0c0604), (0x4b491c18171647,0x561505),
  (0x46432a42,0x6c521c), (0x4e4a4847441c170e0d083f,0x636159270e04),
  (0x504f4d4645181643,0x625c59), (0x4542,0x140e0a03),
  (0x504f4e4b4a181749,0x564f4d), (0x4b4a1c18171649,0x560e0c),
  (0x4b4a49484645440e0943,0x6057534b), (0x4a47,0x150e0c05),
  (0x464542,0x140602), (0x504f1c164e,0x4f4d0e0c),
  (0x47423f0d073e,0x574b271b0c0a0402), (0x504f4e4a1c1647,0x4f4d1505),
  (0x4f4d4a484543401c173e,0x60590802), (0x4542413e3d,0x6114130e0a),
  (0x403e,0x610903), (0x46431c18171642,0x621403),
  (0x4d44431c16093e,0x6c634d4b0a02), (0x4b4a494846454443,0x6c6b0c0a),
  (0x3e,0x6e5403), (0x413f3d,0x541305),
  (0x504a47,0x150a090805), (0x480944,0x6d6c63534b0e0a),
  (0x4f4c4542,0x17140c0803), (0x451c18171643,0x62060302),
  (0x4c4844130e40,0x6d6b604b3f0a08), (0x403d,0x13050301),
  (0x413e3d,0x611303), (0x413f3e3d,0x6e130503),
  (0x4c474009083f,0x5e5c524b3317150a06), (0x46,0xe0a060302),
  (0x3f3e,0x61540503), (0x4e49,0x6b695e5c060504),
  (0x174e,0x69655c590e0c), (0x4b4a47,0x150604),
  (0x480e44,0x6d6b6360570e0c), (0x4e1c1749,0x6b6962616059060504),
  (0x45444309080742,0x6d6354531b), (0x4f4a45130e0940,0x63615c544f3f17),
  (0x40,0x6e615409), (0x403f,0x540905),
  (0x944,0x6e696356534b0a06), (0x413f3e,0x61540901),
  (0x4b4a4746,0x150e0a040302), (0x4a0e0844,0x6b69615c575633),
  (0x481c0944,0x6e6b696563534b0e0a), (0x504a4741,0x150a080301),
  (0x4b17130e49,0x655953524b3f170a08), (0x4645080742,0x6b534f4b1b0a06),
  (0x504d13094c,0x6c626157523f), (0x5049443e3d,0x6c6b605c130e0a080401),
  (0x4b48460e0943,0x6057544f4b0a0504), (0x504a47403f3e,0x6e150a0803),
  (0x4e130e09084a,0x6b5c56523f33170806), (0x4f4a413f2c130e3e,0x614f4b403f0901),
  (0x4e4948413f3e1c3d,0x6e69655e5c56130e0403), (0x4d4443413f3e1c3d,0x6e696562524f130e0502),
  (0x4b4a4946454441403f,0x534f0c0201), (0x4d4c4745400e0d09083f,0x6c625e4f4b27170a04),
  (0x504e4c4b494746441c1642,0x54534d171514080502), (0x504e4c4b49474644181542,0x56524f131211080502)]

def kids : List ℕ := [
  0x2e85691abff3ffac43ff3ff5440, 0x2e85691abff3ffbff3ff3a05440]

noncomputable def sub : List ℕ := [
  0x45171514131211, 0x45]

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

noncomputable def path0 : Paths :=
  (.next 0 0x5682ebff11aac43ffbff3ff5110 false (.next 3 0x4e836a1abff1c43ffbff3ff5410 false (.next 1 0x4e836a1abff3ff3ffb603ff5410 false (.next 0 0x3684ebff21abffbff3ff3605140 false (.next 3 0x2e85691abff3ffbff3ff3a05440 true .stop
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

end Node27

namespace Node28

def banned : ℕ := 0x2e85691abff2ffbff3503ff5440

def rows : List ℕ := [
  0x907, 0xd, 0xe, 0x1307, 0x15, 0x16,
  0x17, 0x18, 0x22, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x413e3d,0x6103), (0x41403d,0x2009),
  (0x504f22174c,0x2409), (0x504f4c414022173d,0x2420),
  (0x464342,0x6203), (0x464342413e3d,0x6261),
  (0x4b4a221749,0x560e0c), (0x504e4d4c4b49484746444342413f3e3d,0x6d0e08),
  (0x4b4a221747,0x220604), (0x504f4c4b4a4746454241403d,0x1f0402),
  (0x504f4e4b4a49,0x545352), (0x4b49484746444342413f3e22173d,0x6e6c6b),
  (0x4b4947,0x562205), (0x504f4c4645424140221709073d,0x694f331b),
  (0x4a221747,0x220e0c05), (0x4f4c4a474542403d,0x1f0e0801),
  (0x504f4e4d4b4a49484645444341403f3e,0x6d1f01), (0x4c424013073e,0x573f331b0c080602),
  (0x4b,0xe0c060504), (0x504b4641,0xe08040201),
  (0x4a221749,0x56060504), (0x4e4d4c4948474443423f3e3d,0x6d040201),
  (0x403e3d,0x6e540501), (0x3f,0x6e6105),
  (0x403f3e3d,0x615401), (0x46434241403f,0x625401),
  (0x464342413f3e3d,0x6e6205), (0x41403f,0x540301),
  (0x413f3e3d,0x6e0503), (0x504d4c464342413e3d,0x605e0c08),
  (0x49440d083f,0x6e6b5727), (0x4d4c43423e3d,0x605e06050201),
  (0x4f452217130940,0x6e6957544f3f), (0x504f4c464542414022173d,0x221f0602),
  (0x4f4e4d4c4b4a49464342413e221713093d,0x6c5754533f), (0x504f18174e,0x4f4d0e0c),
  (0x504e4d1716154c,0x69650e08), (0x504d4c4b4948474413093f,0x6e6b57523f),
  (0x504f4c4b4947464542414022173d,0x561f060502), (0x4b46444342413f3e1716150d083d,0x6e65605c5727),
  (0x4e4c4b4a494645424140181709073d,0x69564d331b)]

def kids : List ℕ := [
  0x2e85691abff3ffac43ff3ff5440, 0x2e85691abff3ffbff3503ff5440]

noncomputable def sub : List ℕ := [
  0x3d2422201f1e1d, 0x3d]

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

end Node28

end Support425.Case1
