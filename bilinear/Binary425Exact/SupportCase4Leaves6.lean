import Binary425Exact.SupportCase4Data

/-! # Case 4, forced support 16 of the second step -/

set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384
namespace Support425.Case4.Branch16
open Module Projection425 SupportRank425 SupportData425 SupportMixed425 SupportTree425

def rows : List Mix := [
  ([20],0xffcffcffcffcffcffcffcffc0000), ([21],0xffc000ffc000ffc000ffc0000000), ([22],0xffcffc000000ffcffc0000000000),
  ([23],0xffcffcffcffc0000), ([27,28],0xffc000000000000000ffc0000000), ([33],0xffcffc0000000000),
  ([40],0xf7afbafdafea7f6bf6df6ef75455), ([41],0x52aa9054aaa02a69504a6a511044), ([42],0x31a31acc0cc0196196c60c614050),
  ([43],0xf06f06f06f0607c07c07c07d5400), ([48],0x506a00506a0002c05002c0519822), ([53],0x306306c00c0001c01c060061e028),
  ([59],0x87047027017000000000001ff00)]
def obstructions : List Block := [
  ([62,63],0x800400000000000002001001450,2),
  ([60,62,64],0x800400000000000002001014005,0),
  ([60,61],0x400000100004000001004411,0),
  ([20,21,40,41,60,65],0x600000600000a00000a0000,0),
  ([22,27,28,33,41,42,67,68,72,73],0x698a6603308c600a0006006,7),
  ([23,33,40,42,60,62,64,70,72,74],0x31a32a660a6000a00a1428,0),
  ([22,23,27,28,40,41,62,63,67,68],0x6a9054a5502a600000ac003,2),
  ([60,62],0x200100000002001001405,0),
  ([61,62],0x400200000004002000005014,1),
  ([60,62,63,64],0x800400000008004000000001405,0),
  ([61,62,63,64],0x800000000108000000001005014,1),
  ([60,61,63,64],0x800000200008000002000004411,0),
  ([27,28,60,61,63,64,65,66,68,69],0x5ac000a900005500006ac0004411,0),
  ([22,33,60,62,63,64,70,72,73,74],0x39c35c000000660a600000001405,0),
  ([23,27,28,33,66,67,68,69,71,72,73,74],0x9cc0000006603300000009cc5014,6),
  ([23,33,40,42,60,62,63,64,70,72,73,74],0x31a32a000000e6ad6a0000,0),
  ([22,23,27,28,40,41,60,61,63,64,65,66,68,69],0xad600054a0002a6000b5a0000,0),
  ([66,67,68,69,71,72,73,74],0x6300000006603300000006305014,6),
  ([41,42,66,67,68,69,71,72,73,74],0x98a98a0000008c68c60000000,6),
  ([22,23,40,42,66,67,68,69,71,72,73,74],0x5ac35c31a54a550a60e6ab5a4411,6),
  ([22,23,40,41,66,67,68,69,71,72,73,74],0x39cad6a9032a6602a66acd6a1405,6)]

def kids : List ℕ := []

theorem children : ∀ y ∈ kids, Forced system points y := by
  simp [kids]

noncomputable def indices : List (List ℕ) := [
  [6], [16],
  [50,68], [43,66],
  [1,13], [3,5],
  [1,15], [68,81],
  [50,81], [50,63],
  [63,68], [63,81],
  [30,35,105,110], [91,96,104,109],
  [18,23,106,111], [21,26,34,39],
  [20,25,95,99], [20,21,25,26,104,105,109,110],
  [30,34,35,39,91,95,96,99], [20,25,34,39,91,96,105,110],
  [21,26,30,35,95,99,104,109]]

theorem inputs : rows.all (isMix data) = true := by decide +kernel

theorem outputs : obstructions.all (isBlock data) = true := by decide +kernel

theorem sums : verify ((supports obstructions kids).map (SupportTree425.erase 0x18c256b9a76a770ae662a94a5415))
    (rows.map Prod.snd) = true := by
  apply SupportBits425.sound _ _ indices
  · decide +kernel
  decide +kernel

theorem forced : Forced system points 0x18c256b9a76a770ae662a94a5415 :=
  force enumeration coordinates rows obstructions kids inputs outputs children rfl sums

end Support425.Case4.Branch16


/-! # Case 4, forced support 17 of the second step -/

set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384
namespace Support425.Case4.Branch17
open Module Projection425 SupportRank425 SupportData425 SupportMixed425 SupportTree425

def rows : List Mix := [
  ([20],0xffcffcffcffcffcffcffcffc0000), ([21],0xffc000ffc000ffc000ffc0000000), ([22],0xffcffc000000ffcffc0000000000),
  ([23],0xffcffcffcffc0000), ([27,28],0xffc000000000000000ffc0000000), ([27,33],0xffc000000000000ffc0000000000),
  ([40],0xf7afbafdafea7f6bf6df6ef75455), ([41],0x52aa9054aaa02a69504a6a511044), ([42],0x31a31acc0cc0196196c60c614050),
  ([43],0xf06f06f06f0607c07c07c07d5400), ([48],0x506a00506a0002c05002c0519822), ([53],0x306306c00c0001c01c060061e028),
  ([59],0x87047027017000000000001ff00)]
def obstructions : List Block := [
  ([61,62,64],0x800000000100004002000010414,1),
  ([60,61,62,63],0x800000000100004002000005041,0),
  ([61],0x800000200008000002000011044,1),
  ([20,21,22,23,27,33,40,42,60,61,62,63,70,71,72,73],0xca031a00666000000a2962424,0),
  ([27,28,41,66,67,69],0x6a9054a0002a600000aa509042,6),
  ([60,61,62],0x800000000108000000001010441,0),
  ([60,62,63,64],0x800400000008004000000001405,0),
  ([61,63,64],0x400000100004000001011044,1),
  ([60,62],0x200100000002001001405,0),
  ([60,61,62,63,64],0x400200000004002000010441,0),
  ([27,28,41,65,66,67,68],0x6a9054a0002a600000aa510824,5),
  ([20,21,22,40,41,42,60,65,70],0x600000000600a00000000a0000,0),
  ([27,28,41,66,68,69],0xad600054a0002a6000b5a0000000,6),
  ([27,33,60,62,63,64,70,72,73,74],0x39cca000000066059c0000001405,0),
  ([28,33,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74],0x630650000000cccacc0010441,0),
  ([20,21,22,23,27,28,66,68,69],0xa9000055c0006ac000a511044,6),
  ([20,21,22,23,27,33,40,42,60,62,63,64,70,72,73,74],0x31acd6000000e6a2960000,0),
  ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74],0x6306500000003305300010441,0),
  ([40,41,42,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74],0x94a00000098a4c60000008c60000,0),
  ([20,21,22,23,41,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74],0xad6ca031a55c2a659ce6aa501405,0),
  ([20,21,22,23,40,42,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74],0x39ca9054acd66606acb5a2971044,0)]

def kids : List ℕ := []

theorem children : ∀ y ∈ kids, Forced system points y := by
  simp [kids]

noncomputable def indices : List (List ℕ) := [
  [4], [14],
  [63,81], [5,13],
  [1,15], [24,63],
  [63,94], [24,94],
  [24,81], [81,94],
  [5,11], [19,55],
  [32,36,106,111], [44,48,103,108],
  [30,35,46,51], [45,49,67,72],
  [33,38,71,75], [32,33,36,38,44,45,48,49],
  [67,71,72,75,103,106,108,111], [33,38,44,48,67,72,106,111],
  [32,36,45,49,71,75,103,108]]

theorem inputs : rows.all (isMix data) = true := by decide +kernel

theorem outputs : obstructions.all (isBlock data) = true := by decide +kernel

theorem sums : verify ((supports obstructions kids).map (SupportTree425.erase 0x296eb075a4566e648ca4aad71445))
    (rows.map Prod.snd) = true := by
  apply SupportBits425.sound _ _ indices
  · decide +kernel
  decide +kernel

theorem forced : Forced system points 0x296eb075a4566e648ca4aad71445 :=
  force enumeration coordinates rows obstructions kids inputs outputs children rfl sums

end Support425.Case4.Branch17


/-! # Case 4, forced support 18 of the second step -/

set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384
namespace Support425.Case4.Branch18
open Module Projection425 SupportRank425 SupportData425 SupportMixed425 SupportTree425

def rows : List Mix := [
  ([20],0xffcffcffcffcffcffcffcffc0000), ([21],0xffc000ffc000ffc000ffc0000000), ([22],0xffcffc000000ffcffc0000000000),
  ([23],0xffcffcffcffc0000), ([28],0xffc000ffc0000000), ([33],0xffcffc0000000000),
  ([40],0xf7afbafdafea7f6bf6df6ef75455), ([41],0x52aa9054aaa02a69504a6a511044), ([42],0x31a31acc0cc0196196c60c614050),
  ([43],0xf06f06f06f0607c07c07c07d5400), ([48],0x506a00506a0002c05002c0519822), ([53],0x306306c00c0001c01c060061e028),
  ([59],0x87047027017000000000001ff00)]
def obstructions : List Block := [
  ([63],0x8004002001015400,3),
  ([60,64],0x8004002001000055,0),
  ([12,13,22,53,62,77],0x31b31bcc0cc08004000000014050,2),
  ([61],0x800000200008000002000011044,1),
  ([21,41,65],0x600000600000a00000a0000000,5),
  ([70,73,74],0x1e078,10),
  ([23,28,33,66,67,68,69,71,72,73,74],0x630000000660ccc0000009cc5014,6),
  ([61,62],0x400200000004002000005014,1),
  ([61,63,64],0x400000100004000001011044,1),
  ([62,63,64],0x200100000002001014050,2),
  ([62],0x800400000008004000000014050,2),
  ([61,62,63,64],0x800000000108000000001005014,1),
  ([21,22,41,42,65,70],0x600600000000a00a0000000,5),
  ([23,28,66,68,69],0xa90000aa00006ac0005ad1044,6),
  ([23,33,72,73,74],0xcc0cc000000039c39d4050,12),
  ([33,42,72,73,74],0x31a31a000000e6ae6a0000000000,12),
  ([28,41,66,68,69],0x52a00054a000d5a000b5a0000000,6),
  ([66,67,68,69,71,72,73,74],0x6300000006603300000006305014,6),
  ([41,42,66,67,68,69,71,72,73,74],0x98a98a0000008c68c60000000,6),
  ([23,42,66,67,68,69,71,72,73,74],0x52a31acc0aa0d5ae6a39c5ad1044,6),
  ([23,41,66,67,68,69,71,72,73,74],0x31aa9054acc0e6a6acb5a39d4050,6)]

def kids : List ℕ := []

theorem children : ∀ y ∈ kids, Forced system points y := by
  simp [kids]

noncomputable def indices : List (List ℕ) := [
  [10], [0],
  [88,100], [81,107],
  [78,102], [3,5,13,15],
  [22,27,54,59], [81,94],
  [68,94], [68,81],
  [94,107], [68,107],
  [78,90], [21,26,42,47],
  [20,25,30,35], [46,51,57,61],
  [34,39,56,60], [20,21,25,26,56,57,60,61],
  [30,34,35,39,42,46,47,51], [21,26,30,35,46,51,56,60],
  [20,25,34,39,42,47,57,61]]

theorem inputs : rows.all (isMix data) = true := by decide +kernel

theorem outputs : obstructions.all (isBlock data) = true := by decide +kernel

theorem sums : verify ((supports obstructions kids).map (SupportTree425.erase 0x73ab9adcaee0c4a62a31a18d5054))
    (rows.map Prod.snd) = true := by
  apply SupportBits425.sound _ _ indices
  · decide +kernel
  decide +kernel

theorem forced : Forced system points 0x73ab9adcaee0c4a62a31a18d5054 :=
  force enumeration coordinates rows obstructions kids inputs outputs children rfl sums

end Support425.Case4.Branch18
