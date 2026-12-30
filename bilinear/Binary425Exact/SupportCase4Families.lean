import Binary425Exact.SupportCase4Action
import Binary425Exact.SupportCase4Leaves1
import Binary425Exact.SupportCase4Leaves2
import Binary425Exact.SupportCase4Leaves3
import Binary425Exact.SupportCase4Leaves4
import Binary425Exact.SupportCase4Leaves5
import Binary425Exact.SupportCase4Leaves6

/-!
# Forced supports from four simultaneous shears

The first support has twenty indices. All subsequent representatives
are forced by the individual rank certificates. Only the first one
remains as a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case4
open SupportTree425 SupportAction425

def first : ℕ := 0x10a2104408800861104208410040

noncomputable def path0 : Paths :=
  (.next 0 0x21010a8804401100868404204010 true (.next 1 0x84042021010a4402201100860401 true .stop
    .stop)
    (.next 1 0x42088010a2202208400862101004 true .stop
    .stop))

noncomputable def path1 : Paths :=
  (.next 0 0x21010a880440eecf7a7bcbdc4010 true (.next 1 0x84042021010abbcddceecf7a0401 true .stop
    .stop)
    (.next 1 0x42088010a220ddc7bcf7adec1004 true .stop
    .stop))

noncomputable def path2 : Paths :=
  (.next 0 0x21010a77cbbceecf7a8404204010 true (.next 1 0x7bcbdc21010a440220eecf7a0401 true .stop
    (.next 2 0xdec10a880bbc110f7a7bc4204010 true (.next 3 0x10adec44077cf7a110bdc8410040 true .stop
    .stop)
    .stop))
    (.next 1 0xbdc77c10a220220840f7adec1004 true (.next 2 0x10adecbbc880f7a1104207bd0040 true (.next 3 0xdec10a77c440110f7a840bdc4010 true .stop
    .stop)
    .stop)
    (.next 2 0xbdc88010addc2207bcf7a2101004 true (.next 0 0x840bdcdec10abbc220110f7a0401 true (.next 3 0x7bc420dec10a440ddc110f7a0401 true .stop
    .stop)
    (.next 3 0x42077c10addcddc840f7a2101004 true .stop
    .stop))
    .stop)))

noncomputable def path3 : Paths :=
  (.next 0 0xef621044077c086eecbdc8410040 true (.next 1 0x42077cef6220ddc840086dec1004 true .stop
    (.next 2 0x420880ef6ddcddc7bc0862101004 true .stop
    (.next 3 0x210ef6880bbceec0867bc4204010 true .stop
    .stop)))
    (.next 1 0x7bc420210ef6440ddceec0860401 true (.next 2 0x840420decef6bbcddc1100860401 true .stop
    (.next 3 0x840bdc210ef6bbc220eec0860401 true .stop
    .stop))
    (.next 2 0xdecef68804401100867bcbdc4010 true (.next 0 0xef6dec440880086110bdc7bd0040 true .stop
    .stop)
    (.next 3 0xef6210bbc880086eec4207bd0040 true (.next 1 0xbdc880ef62202207bc086dec1004 true .stop
    .stop)
    .stop))))

noncomputable def path4 : Paths :=
  (.next 0 0xbdc77cef6ddc2208400862101004 true (.next 1 0xef6decbbc77c0861104208410040 true .stop
    .stop)
    (.next 1 0xdecef677cbbc1100868404204010 true .stop
    .stop))

noncomputable def path5 : Paths :=
  (.next 0 0x26c1b685c4ac69ab0c5caaaa4045 true (.next 1 0x83c49c2cc1e63ca9aac9ae0c0454 true .stop
    .stop)
    (.next 1 0x45c83c1d62cc5aa3cad0cc9a1051 true .stop
    .stop))

noncomputable def path6 : Paths :=
  (.next 0 0x26c1b685c4ac9664f0a365564045 true (.next 1 0x83c49c2cc1e6c366563661f00454 true .stop
    .stop)
    (.next 1 0x45c83c1d62cca56c362f03661051 true .stop
    .stop))

noncomputable def path7 : Paths :=
  (.next 0 0x26c1b67a0b509664f05caaaa4045 true (.next 1 0x7c0b602cc1e63ca9aa3661f00454 true .stop
    (.next 2 0xd901b685cb5069a4f0a36aaa4045 true (.next 3 0x176d5049c7908f0a9a6566cb0015 true .stop
    .stop)
    .stop))
    (.next 1 0xba07c01d62cc5aa3ca2f03661051 true (.next 2 0x176d50b6086c8f0a9a9aa9370015 true (.next 3 0xd901b67a04ac69a4f05ca5564045 true .stop
    .stop)
    .stop)
    (.next 2 0xba083c1d6d305aac362f0c9a1051 true (.next 0 0x83cb60d301e6c369aac9a1f00454 true (.next 3 0x7c049cd301e63ca656c9a1f00454 true .stop
    .stop)
    (.next 3 0x45c7c01d6d30a563ca2f0c9a1051 true .stop
    .stop))
    .stop)))

noncomputable def path8 : Paths :=
  (.next 0 0x2ea1f087a4ba16c0fa83c45d1410 true (.next 1 0x8ba4da2ea1f043c25c16c0fb5001 true .stop
    .stop)
    (.next 1 0x4da87a1f02da25c83c0fa26d4404 true .stop
    .stop))

noncomputable def path9 : Paths :=
  (.next 0 0x2ea1f0786b4616c0fa7c0ba11410 true (.next 1 0x746b262ea1f0bc0da016c0fb5001 true .stop
    (.next 2 0xd161f087ab46e900fa83cba11410 true (.next 3 0x1f0d164ba7860fae9045c7c05440 true .stop
    .stop)
    .stop))
    (.next 1 0xb267861f02dada07c00fa26d4404 true (.next 2 0x1f0d16b4687a0fae90ba083c5440 true (.next 3 0xd161f07864bae900fa7c045d1410 true .stop
    .stop)
    .stop)
    (.next 2 0xb2687a1f0d26da083c0fad914404 true (.next 0 0x8bab26d161f043cda0e900fb5001 true (.next 3 0x7464dad161f0bc025ce900fb5001 true .stop
    .stop)
    (.next 3 0x4da7861f0d2625c7c00fad914404 true .stop
    .stop))
    .stop)))

noncomputable def path10 : Paths :=
  (.next 0 0xe8a2ac49c79070c5666566cb0015 true (.next 1 0x45c7c0e2a2cca563cad0c3661051 true .stop
    (.next 2 0x45c83ce2ad30a56c36d0cc9a1051 true .stop
    (.next 3 0x26ce4a85cb50966b0ca36aaa4045 true .stop
    .stop)))
    (.next 1 0x7c049c2cce1a3ca656366e0c0454 true (.next 2 0x83c49cd30e1ac36656c9ae0c0454 true .stop
    (.next 3 0x83cb602cce1ac369aa366e0c0454 true .stop
    .stop))
    (.next 2 0xd90e4a85c4ac69ab0ca365564045 true (.next 0 0xe8ad5049c86c70ca9a6569370015 true .stop
    .stop)
    (.next 3 0xe8a2acb6086c70c5669aa9370015 true (.next 1 0xba083ce2a2cc5aac36d0c3661051 true .stop
    .stop)
    .stop))))

noncomputable def path11 : Paths :=
  (.next 0 0xe0c2ea4ba786f0616c45c7c05440 true (.next 1 0x4da786e0c2da25c7c0f0626d4404 true .stop
    (.next 2 0x4da87ae0cd2625c83cf06d914404 true .stop
    (.next 3 0x2eae0c87ab4616cf0683cba11410 true .stop
    .stop)))
    (.next 1 0x7464da2eae0cbc025c16cf075001 true (.next 2 0x8ba4dad16e0c43c25ce90f075001 true .stop
    (.next 3 0x8bab262eae0c43cda016cf075001 true .stop
    .stop))
    (.next 2 0xd16e0c87a4bae90f0683c45d1410 true (.next 0 0xe0cd164ba87af06e9045c83c5440 true .stop
    .stop)
    (.next 3 0xe0c2eab4687af0616cba083c5440 true (.next 1 0xb2687ae0c2dada083cf0626d4404 true .stop
    .stop)
    .stop))))

noncomputable def path12 : Paths :=
  (.next 0 0xb26786e0cd2625c83c0fa26d4404 true (.next 1 0xe0cd16b467860fa16c45c83c5440 true .stop
    .stop)
    (.next 1 0xd16e0c786b4616c0fa83c45d1410 true .stop
    .stop))

noncomputable def path13 : Paths :=
  (.next 0 0xb26786e0cd26da07c0f06d914404 true (.next 1 0xe0cd16b46786f06e90ba07c05440 true .stop
    .stop)
    (.next 1 0xd16e0c786b46e90f067c0ba11410 true .stop
    .stop))

noncomputable def path14 : Paths :=
  (.next 0 0xba07c0e2ad305aa3cad0cc9a1051 true (.next 1 0xe8ad50b6079070ca9a9aa6cb0015 true .stop
    .stop)
    (.next 1 0xd90e4a7a0b5069ab0c5caaaa4045 true .stop
    .stop))

noncomputable def path15 : Paths :=
  (.next 0 0x29614c8a64566e6b705b6ad71445 true (.next 1 0x8c646623611c3b69d6ce6e715054 true .stop
    .stop)
    (.next 1 0x4a68c612c2365d63b6d70ce74451 true .stop
    .stop))

noncomputable def path16 : Paths :=
  (.next 0 0x29614c75abaa6e6b70a4a52b1445 true (.next 1 0x73ab9a23611cc4a62ace6e715054 true .stop
    (.next 2 0xd6a14c8a6baa91ab705b652b1445 true (.next 3 0x18cdaa46676a77051a9d694a5415 true .stop
    .stop)
    .stop))
    (.next 1 0xb5a73a12c236a2ac4ad70ce74451 true (.next 2 0x18cdaab9a89677051a62a6b65415 true (.next 3 0xd6a14c75a45691ab70a4aad71445 true .stop
    .stop)
    .stop)
    (.next 2 0xb5a8c612cdcaa2a3b6d7031b4451 true (.next 0 0x8c6b9adca11c3b662a31ae715054 true (.next 3 0x73a466dca11cc4a9d631ae715054 true .stop
    .stop)
    (.next 3 0x4a673a12cdca5d6c4ad7031b4451 true .stop
    .stop))
    .stop)))

noncomputable def path17 : Paths :=
  (.next 0 0xe7025646676a88cae69d694a5415 true (.next 1 0x4a673aed02365d6c4a28cce74451 true .stop
    (.next 2 0x4a68c6ed0dca5d63b628c31b4451 true .stop
    (.next 3 0x296eb08a6baa6e648c5b652b1445 true .stop
    .stop)))
    (.next 1 0x73a466236ee0c4a9d6ce618d5054 true (.next 2 0x8c6466dcaee03b69d631a18d5054 true .stop
    (.next 3 0x8c6b9a236ee03b662ace618d5054 true .stop
    .stop))
    (.next 2 0xd6aeb08a645691a48c5b6ad71445 true (.next 0 0xe70daa46689688c51a9d66b65415 true .stop
    .stop)
    (.next 3 0xe70256b9a89688cae662a6b65415 true (.next 1 0xb5a8c6ed0236a2a3b628cce74451 true .stop
    .stop)
    .stop))))

noncomputable def path18 : Paths :=
  (.next 0 0xb5a73aed0dcaa2ac4a28c31b4451 true (.next 1 0xe70daab9a76a88c51a62a94a5415 true .stop
    .stop)
    (.next 1 0xd6aeb075abaa91a48ca4a52b1445 true .stop
    .stop))

noncomputable def seeds : List (ℕ × Paths) := [
  (0x10a2104408800861104208410040,path0), (0x10a210440880f7aeecbdc7bd0040,path1),
  (0x10a210bbc77cf7aeec4208410040,path2), (0x210ef677c440eec086840bdc4010,path3),
  (0x7bcbdcdecef64402201100860401,path4), (0x1762ac49c86c70ca9a9aa6cb0015,path5),
  (0x1762ac49c86c8f05666569370015,path6), (0x1762acb607908f05669aa6cb0015,path7),
  (0x1f02ea4ba87a0fa16c45c83c5440,path8), (0x1f02eab467860fa16cba07c05440,path9),
  (0x26ce4a7a04ac966b0c5ca5564045,path10), (0x2eae0c7864ba16cf067c045d1410,path11),
  (0x746b26d16e0c43c25c16c0fb5001,path12), (0x746b26d16e0cbc0da0e90f075001,path13),
  (0x7c0b60d30e1a3ca9aac9ae0c0454,path14), (0x18c256466896770ae69d66b65415,path15),
  (0x18c256b9a76a770ae662a94a5415,path16), (0x296eb075a4566e648ca4aad71445,path17),
  (0x73ab9adcaee0c4a62a31a18d5054,path18)]

def reps : List ℕ := [
  0x10a2104408800861104208410040, 0x10a210440880f7aeecbdc7bd0040, 0x10a210bbc77cf7aeec4208410040,
  0x210ef677c440eec086840bdc4010, 0x7bcbdcdecef64402201100860401, 0x1762ac49c86c70ca9a9aa6cb0015,
  0x1762ac49c86c8f05666569370015, 0x1762acb607908f05669aa6cb0015, 0x1f02ea4ba87a0fa16c45c83c5440,
  0x1f02eab467860fa16cba07c05440, 0x26ce4a7a04ac966b0c5ca5564045, 0x2eae0c7864ba16cf067c045d1410,
  0x746b26d16e0c43c25c16c0fb5001, 0x746b26d16e0cbc0da0e90f075001, 0x7c0b60d30e1a3ca9aac9ae0c0454,
  0x18c256466896770ae69d66b65415, 0x18c256b9a76a770ae662a94a5415, 0x296eb075a4566e648ca4aad71445,
  0x73ab9adcaee0c4a62a31a18d5054]

def kids : List ℕ := [
  0x10a2104408800861104208410040, 0x21010a8804401100868404204010, 0x84042021010a4402201100860401,
  0x42088010a2202208400862101004, 0x10a210440880f7aeecbdc7bd0040, 0x21010a880440eecf7a7bcbdc4010,
  0x84042021010abbcddceecf7a0401, 0x42088010a220ddc7bcf7adec1004, 0x10a210bbc77cf7aeec4208410040,
  0x21010a77cbbceecf7a8404204010, 0x7bcbdc21010a440220eecf7a0401, 0xdec10a880bbc110f7a7bc4204010,
  0x10adec44077cf7a110bdc8410040, 0xbdc77c10a220220840f7adec1004, 0x10adecbbc880f7a1104207bd0040,
  0xdec10a77c440110f7a840bdc4010, 0xbdc88010addc2207bcf7a2101004, 0x840bdcdec10abbc220110f7a0401,
  0x7bc420dec10a440ddc110f7a0401, 0x42077c10addcddc840f7a2101004, 0x210ef677c440eec086840bdc4010,
  0xef621044077c086eecbdc8410040, 0x42077cef6220ddc840086dec1004, 0x420880ef6ddcddc7bc0862101004,
  0x210ef6880bbceec0867bc4204010, 0x7bc420210ef6440ddceec0860401, 0x840420decef6bbcddc1100860401,
  0x840bdc210ef6bbc220eec0860401, 0xdecef68804401100867bcbdc4010, 0xef6dec440880086110bdc7bd0040,
  0xef6210bbc880086eec4207bd0040, 0xbdc880ef62202207bc086dec1004, 0x7bcbdcdecef64402201100860401,
  0xbdc77cef6ddc2208400862101004, 0xef6decbbc77c0861104208410040, 0xdecef677cbbc1100868404204010,
  0x1762ac49c86c70ca9a9aa6cb0015, 0x26c1b685c4ac69ab0c5caaaa4045, 0x83c49c2cc1e63ca9aac9ae0c0454,
  0x45c83c1d62cc5aa3cad0cc9a1051, 0x1762ac49c86c8f05666569370015, 0x26c1b685c4ac9664f0a365564045,
  0x83c49c2cc1e6c366563661f00454, 0x45c83c1d62cca56c362f03661051, 0x1762acb607908f05669aa6cb0015,
  0x26c1b67a0b509664f05caaaa4045, 0x7c0b602cc1e63ca9aa3661f00454, 0xd901b685cb5069a4f0a36aaa4045,
  0x176d5049c7908f0a9a6566cb0015, 0xba07c01d62cc5aa3ca2f03661051, 0x176d50b6086c8f0a9a9aa9370015,
  0xd901b67a04ac69a4f05ca5564045, 0xba083c1d6d305aac362f0c9a1051, 0x83cb60d301e6c369aac9a1f00454,
  0x7c049cd301e63ca656c9a1f00454, 0x45c7c01d6d30a563ca2f0c9a1051, 0x1f02ea4ba87a0fa16c45c83c5440,
  0x2ea1f087a4ba16c0fa83c45d1410, 0x8ba4da2ea1f043c25c16c0fb5001, 0x4da87a1f02da25c83c0fa26d4404,
  0x1f02eab467860fa16cba07c05440, 0x2ea1f0786b4616c0fa7c0ba11410, 0x746b262ea1f0bc0da016c0fb5001,
  0xd161f087ab46e900fa83cba11410, 0x1f0d164ba7860fae9045c7c05440, 0xb267861f02dada07c00fa26d4404,
  0x1f0d16b4687a0fae90ba083c5440, 0xd161f07864bae900fa7c045d1410, 0xb2687a1f0d26da083c0fad914404,
  0x8bab26d161f043cda0e900fb5001, 0x7464dad161f0bc025ce900fb5001, 0x4da7861f0d2625c7c00fad914404,
  0x26ce4a7a04ac966b0c5ca5564045, 0xe8a2ac49c79070c5666566cb0015, 0x45c7c0e2a2cca563cad0c3661051,
  0x45c83ce2ad30a56c36d0cc9a1051, 0x26ce4a85cb50966b0ca36aaa4045, 0x7c049c2cce1a3ca656366e0c0454,
  0x83c49cd30e1ac36656c9ae0c0454, 0x83cb602cce1ac369aa366e0c0454, 0xd90e4a85c4ac69ab0ca365564045,
  0xe8ad5049c86c70ca9a6569370015, 0xe8a2acb6086c70c5669aa9370015, 0xba083ce2a2cc5aac36d0c3661051,
  0x2eae0c7864ba16cf067c045d1410, 0xe0c2ea4ba786f0616c45c7c05440, 0x4da786e0c2da25c7c0f0626d4404,
  0x4da87ae0cd2625c83cf06d914404, 0x2eae0c87ab4616cf0683cba11410, 0x7464da2eae0cbc025c16cf075001,
  0x8ba4dad16e0c43c25ce90f075001, 0x8bab262eae0c43cda016cf075001, 0xd16e0c87a4bae90f0683c45d1410,
  0xe0cd164ba87af06e9045c83c5440, 0xe0c2eab4687af0616cba083c5440, 0xb2687ae0c2dada083cf0626d4404,
  0x746b26d16e0c43c25c16c0fb5001, 0xb26786e0cd2625c83c0fa26d4404, 0xe0cd16b467860fa16c45c83c5440,
  0xd16e0c786b4616c0fa83c45d1410, 0x746b26d16e0cbc0da0e90f075001, 0xb26786e0cd26da07c0f06d914404,
  0xe0cd16b46786f06e90ba07c05440, 0xd16e0c786b46e90f067c0ba11410, 0x7c0b60d30e1a3ca9aac9ae0c0454,
  0xba07c0e2ad305aa3cad0cc9a1051, 0xe8ad50b6079070ca9a9aa6cb0015, 0xd90e4a7a0b5069ab0c5caaaa4045,
  0x18c256466896770ae69d66b65415, 0x29614c8a64566e6b705b6ad71445, 0x8c646623611c3b69d6ce6e715054,
  0x4a68c612c2365d63b6d70ce74451, 0x18c256b9a76a770ae662a94a5415, 0x29614c75abaa6e6b70a4a52b1445,
  0x73ab9a23611cc4a62ace6e715054, 0xd6a14c8a6baa91ab705b652b1445, 0x18cdaa46676a77051a9d694a5415,
  0xb5a73a12c236a2ac4ad70ce74451, 0x18cdaab9a89677051a62a6b65415, 0xd6a14c75a45691ab70a4aad71445,
  0xb5a8c612cdcaa2a3b6d7031b4451, 0x8c6b9adca11c3b662a31ae715054, 0x73a466dca11cc4a9d631ae715054,
  0x4a673a12cdca5d6c4ad7031b4451, 0x296eb075a4566e648ca4aad71445, 0xe7025646676a88cae69d694a5415,
  0x4a673aed02365d6c4a28cce74451, 0x4a68c6ed0dca5d63b628c31b4451, 0x296eb08a6baa6e648c5b652b1445,
  0x73a466236ee0c4a9d6ce618d5054, 0x8c6466dcaee03b69d631a18d5054, 0x8c6b9a236ee03b662ace618d5054,
  0xd6aeb08a645691a48c5b6ad71445, 0xe70daa46689688c51a9d66b65415, 0xe70256b9a89688cae662a6b65415,
  0xb5a8c6ed0236a2a3b628cce74451, 0x73ab9adcaee0c4a62a31a18d5054, 0xb5a73aed0dcaa2ac4a28c31b4451,
  0xe70daab9a76a88c51a62a94a5415, 0xd6aeb075abaa91a48ca4a52b1445]

theorem representatives : seeds.map Prod.fst = reps := by decide +kernel

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children (f : Forced system points first) :
    ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  rw [representatives]
  intro y m
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun {_} => f
  · exact fun {_} => Branch1.forced
  · exact fun {_} => Branch2.forced
  · exact fun {_} => Branch3.forced
  · exact fun {_} => Branch4.forced
  · exact fun {_} => Branch5.forced
  · exact fun {_} => Branch6.forced
  · exact fun {_} => Branch7.forced
  · exact fun {_} => Branch8.forced
  · exact fun {_} => Branch9.forced
  · exact fun {_} => Branch10.forced
  · exact fun {_} => Branch11.forced
  · exact fun {_} => Branch12.forced
  · exact fun {_} => Branch13.forced
  · exact fun {_} => Branch14.forced
  · exact fun {_} => Branch15.forced
  · exact fun {_} => Branch16.forced
  · exact fun {_} => Branch17.forced
  · exact fun {_} => Branch18.forced

end Support425.Case4
