import Binary425Exact.SupportBits
import Binary425Exact.SupportData

/-! # Thirteen independent restrictions for the 51-product system (1627389956, 25, 16) -/

set_option autoImplicit false
namespace Support425.Case17
open Module Projection425 Truth425 Products425 Catalog425 SupportRank425 SupportData425

def system : Case := (1627389956,25,16)
def points : List Pair := [
  (8,512), (9,561), (10,576), (11,627), (12,640), (13,693), (14,704), (15,759),
  (16,33), (17,32), (24,57), (25,49), (27,51), (29,53), (31,55), (48,99),
  (51,96), (57,113), (59,115), (61,117), (63,119), (80,165), (85,160), (89,177),
  (91,179), (93,181), (95,183), (112,231), (119,224), (121,241), (123,243), (125,245),
  (127,247), (128,16), (129,305), (136,296), (144,289), (152,313), (153,17), (160,18),
  (163,307), (184,315), (187,19), (192,20), (197,309), (216,317), (221,21), (224,22),
  (231,311), (248,319), (255,23)]
def data : SupportData425.Table := ![
  0x55545e79e78aa, 0x5050145145088, 0x55001861860a0, 0x0, 0x55545e79e78aa,
  0x5050145145088, 0x5050145145088, 0x5000104104080, 0x0, 0x5050145145088,
  0x55001861860a0, 0x5000104104080, 0x55001861860a0, 0x0, 0x55001861860a0,
  0x66661e79e7caa, 0x6060145145088, 0x66001861860a0, 0x2222800000400, 0x66661e79e7caa,
  0x22231ffffff00, 0x1f81f8000, 0x1ffe00000, 0x2223000000000, 0x0,
  0x30301f81f8000, 0x1f81f8000, 0x1f8000000, 0x3030000000000, 0x0,
  0x33001ffe00000, 0x1f8000000, 0x1ffe00000, 0x3300000000000, 0x0,
  0x3333c00000000, 0x0, 0x0, 0x3333c00000000, 0x0,
  0x0, 0x3030000000000, 0x3300000000000, 0x1111400000400, 0x3332400000400,
  0x0, 0x28280a50a5044, 0x2800021084040, 0x0, 0x28280a50a5044,
  0x0, 0x2800021084040, 0x2a80061986050, 0x0, 0x2a80061986050,
  0x0, 0x18180a50a5044, 0x1980061986050, 0x1111400000400, 0x19987e79e7c55,
  0x11105f7df7aaa, 0x1f01f0088, 0x1f7c000a0, 0x1110400000000, 0xaa,
  0x1010155155088, 0x1501500cc, 0x1550000c0, 0x1010000000000, 0xcc,
  0x11001965860a0, 0x1901800c0, 0x1964000f0, 0x1100000000000, 0xf0,
  0x22229e79e7caa, 0x1e01e00cc, 0x1e78000f0, 0x2222800000000, 0xff]
def rows : List Cut := [
  (22,0x1ffe00000), (21,0x1f81f8000), (15,0x66661e79e7caa),
  (17,0x66001861860a0), (16,0x6060145145088), (52,0x2a80061986050),
  (28,0x3030000000000), (46,0x28280a50a5044), (57,0x1980061986050),
  (59,0x19987e79e7c55), (43,0x1111400000400), (35,0x3333c00000000),
  (20,0x22231ffffff00)]
def obstructions : List Block := [
  ([35,63,78],0x1000000000,3),
  ([18,44,63],0x800000000,3),
  ([18,78],0x400,18),
  ([1,2,16,17,68,73],0x220000000000,8),
  ([63,68,73],0x1000400000000,3),
  ([56,61,65],0x808000000044,1),
  ([21,69,76],0x18018000,9),
  ([33,73],0x2200000000000,13),
  ([28,68],0x2020000000000,8),
  ([63,73],0x10400000000,3),
  ([63,68],0x100400000000,3),
  ([68,73],0x110000000000,8),
  ([73],0x1100000000000,13),
  ([68],0x1010000000000,8),
  ([69,74,79],0xc3,9),
  ([74,79],0xf,14),
  ([69,79],0x33,9),
  ([69,74],0x3c,9),
  ([74],0xf0,14),
  ([66,67,69,71,72,74],0x34d0000,6),
  ([72,74],0x196400000,12)]

set_option maxHeartbeats 95000000
set_option maxRecDepth 8192

theorem enumeration : products system = points := by decide +kernel

theorem coordinates : correct points data := by
  unfold correct
  decide +kernel

theorem inputs : rows.all (isCut data) = true := by decide +kernel

theorem outputs : obstructions.all (isBlock data) = true := by decide +kernel

noncomputable def supports : List (List ℕ) := [
  [36], [35],
  [10], [41,45],
  [34,48], [2,6,39,47],
  [15,16,27,28], [45,49],
  [41,49], [34,40],
  [34,44], [40,44],
  [44,48], [40,48],
  [0,1,6,7], [0,1,2,3],
  [0,1,4,5], [2,3,4,5],
  [4,5,6,7], [16,18,19,22,24,25],
  [22,25,26,28,31,32]]

theorem sums : verify (obstructions.map fun b => b.2.1) (rows.map Prod.snd) = true := by
  apply SupportBits425.sound _ _ supports
  · decide +kernel
  decide +kernel

theorem lower {W : Space} (h : ProductSpan425.complete system W) : 13 ≤ finrank F W :=
  SupportData425.bound points data rows obstructions enumeration coordinates inputs outputs sums h

end Support425.Case17
