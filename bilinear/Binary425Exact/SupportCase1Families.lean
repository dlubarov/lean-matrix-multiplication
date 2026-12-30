import Binary425Exact.SupportCase1Action
import Binary425Exact.SupportCase1Leaves1

/-!
# Forced supports from four simultaneous shears

The first support has twenty indices. All subsequent representatives
are forced by the individual rank certificates. Only the first one
remains as a hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case1
open SupportTree425 SupportAction425

def first : ℕ := 0x68068180180c00c03003005000

noncomputable def path0 : Paths :=
  (.next 1 0xc01281280c1802402401801400 true (.next 0 0x1280c00c012a401801802404100 true (.next 1 0x18018006806b003000c00c00500 true .stop
    (.next 2 0x30048104202a029040900600140 false (.next 3 0x28050102a04102a040500a00440 false (.next 2 0xa81400a8141402801402804400 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x480302029041042028600900410 false (.next 3 0x50028204102a041028a00500110 false (.next 2 0x1400a81400aa801402801401100 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x600603003000068068300300050 true (.next 1 0xc022022018000c0228228180014 true (.next 0 0x1200c014022001280c0140228041 true (.next 1 0x1802800600a001802800680a8005 true .stop
    (.next 2 0x102884048030050088104202c001 false (.next 3 0x1040828500280900482041029001 false (.next 2 0x1400a024012001400a8240128011 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x842028300880880602029081004 false (.next 3 0x82a040280900480a0102a084004 false (.next 2 0xa024012028000a8240128280044 true .stop
    .stop)
    .stop)
    .stop))
    .stop)
    .stop))

noncomputable def path1 : Paths :=
  (.next 0 0x3f9806be701833f0c00ff3005000 true (.next 1 0x3f3012bed80c27f2401bf1801400 true (.next 0 0x12bf300c3eda4027f1801bf4100 true (.next 1 0x183e7006bf9b000ff0c033f0500 true .stop
    (.next 2 0x303b71041fda02afb09039f0140 false (.next 3 0x3d70502fda041029fb05035f0440 false (.next 2 0xabeb3f58142bf28014017f4400 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x3b70301fd9042fb202b9f0900410 false (.next 3 0x503d72042fd9fb102b5f0500110 false (.next 2 0x3eb00a8143f5a802bf17f1401100 true (.next 1 0x1400abeb3f597f2bf2801401100 true .stop
    (.next 3 0xabeb3f581414017f2bf2804400 true (.next 1 0x3f5beb00a8142bf17f1402804400 true .stop
    .stop)
    .stop))
    .stop)
    .stop)
    (.next 3 0x12bf300c3ed9bf18027f2404100 true (.next 1 0x183e7006bf98ff30033f0c00500 true (.next 2 0x3e7018006bf9b000ff33f0c00500 true (.next 1 0x1280c3f33ed9bf27f1802404100 true .stop
    (.next 3 0x183e73f9806b000ff33f0c00500 true (.next 1 0x3edbf300c0129bf27f1802404100 true .stop
    .stop)
    .stop))
    .stop)
    (.next 2 0x3cf0481041fda02afb36f0600140 false (.next 3 0x283af2fda041029fb3af0a00440 false (.next 1 0x37d9fb0280903b735f102a084004 false (.next 0 0x2fb37d85002836f3b72041029001 false (.next 2 0x2bf35f2401203eb3f58240128011 true .stop
    .stop)
    (.next 2 0x35f1bf1202803f5bdb0128280044 true .stop
    .stop))
    .stop)
    .stop)
    .stop))
    .stop)))
    (.next 2 0x39f0600ff3003f9806bcf0300050 true (.next 1 0x33f2201df1803f3022bdd8180014 true (.next 0 0x12033f1401df012bf30143dd8041 true (.next 1 0x18017f06035f0183d7006bf58005 true (.next 3 0x27f28039f0a00183d7006bf58005 true .stop
    .stop)
    (.next 2 0x102b7b0483cf0503771041fdc001 false (.next 3 0x2fb082baf0280903b72042fd9001 false (.next 2 0x14035f1bf1203eb00a8243ed8011 true (.next 3 0x2bf0a02402df3eb00a8243ed8011 true .stop
    .stop)
    .stop)
    .stop)
    (.next 3 0x2df0c02bf220012bf30143dd8041 true .stop
    .stop)))
    (.next 2 0x37b202bcf0883770601fd9081004 false (.next 3 0x829fb02836f3b70a02fda084004 false (.next 2 0x35f24012017f00abdb3ed8280044 true (.next 1 0xa02402df17f3f5bdb0128280044 true .stop
    (.next 3 0xa01bf2df28000abdb3ed8280044 true .stop
    .stop))
    .stop)
    .stop)
    (.next 3 0xc01df22027f3f3022bdd8180014 true .stop
    .stop)))
    (.next 3 0x6039f3000ff3f9806bcf0300050 true (.next 2 0x3f98068183e70c033f0ff3005000 true (.next 1 0xc012bedbf327f1bf2401801400 true .stop
    (.next 3 0x6bf9be70180c033f0ff3005000 true (.next 1 0x3f33ed81280c27f1bf2401801400 true .stop
    .stop)
    .stop))
    .stop)
    .stop))
    (.next 3 0x6bf98183e733f0c00ff3005000 true (.next 1 0xc3ed812bf327f2401bf1801400 true (.next 2 0x3b7030202afb1041fdb9f0900410 false (.next 3 0x503d71fb102a042fdb5f0500110 false (.next 1 0x3af3d72041029fb2fd8a00500110 false (.next 2 0x3eb3f581400a97f2bf2801401100 true .stop
    .stop)
    (.next 2 0x143f5beb00aa802bf17f1401100 true .stop
    .stop))
    .stop)
    .stop)
    (.next 2 0x39f0603000ff006bf9bcf0300050 true (.next 1 0xc02201df27f3f33dd8228180014 true (.next 0 0x1200c02bf1df3edbf30140228041 true (.next 1 0x27f28006035f0183d73f980a8005 true (.next 3 0x18017f39f0a00183d73f980a8005 true .stop
    .stop)
    .stop)
    .stop)
    (.next 3 0x6039f0ff300006bf9bcf0300050 true (.next 1 0x33f1df2201803f33dd8228180014 true (.next 0 0x2df33f1402203edbf30140228041 true .stop
    .stop)
    .stop)
    .stop))
    .stop))
    .stop)))
    (.next 1 0xc3ed812bf31801bf24027f1400 true (.next 0 0x3ed80c3f30129bf18027f2404100 true (.next 1 0x3e70183f98068ff30033f0c00500 true .stop
    (.next 2 0x3cf0482fb2029fd90436f0600140 false (.next 3 0x283af1029fb2fda043af0a00440 false (.next 2 0x3f581400abeb14017f2bf2804400 true (.next 1 0xa8143f5beb2bf17f1402804400 true .stop
    .stop)
    .stop)
    .stop)
    .stop))
    (.next 2 0x483cf202afb1041fd86036f0410 false (.next 3 0x3af0281fb102a042fd8a03af0110 false (.next 2 0x143f5beb00a97f1402802bf1100 true (.next 1 0x3eb3f581400aa8014017f2bf1100 true (.next 0 0x3f5beb00a8141402802bf17f4400 true .stop
    .stop)
    (.next 3 0x3f581400abeb2bf28014017f4400 true (.next 1 0xa8143f5beb1402802bf17f4400 true .stop
    .stop)
    .stop))
    .stop)
    .stop)
    (.next 3 0x3ed80c3f3012a4027f1801bf4100 true (.next 1 0x3e70183f9806b000ff0c033f0500 true (.next 2 0x183e73f98068ff3000c033f0500 true (.next 1 0x3edbf300c012a4018027f1bf4100 true .stop
    (.next 3 0x3e7018006bf98ff3000c033f0500 true (.next 1 0x1280c3f33eda4018027f1bf4100 true .stop
    .stop)
    .stop))
    .stop)
    (.next 2 0x303b72fb2029fd90409039f0140 false (.next 3 0x3d70501029fb2fda0405035f0440 false (.next 1 0x82a043d736f0480a02fd9f74004 false (.next 0 0x104082baf3d70900481fb2fd9001 false (.next 2 0x1400a01bf2df01400abdb3ed8011 true .stop
    .stop)
    (.next 2 0xa02402df17f00a8243edbd70044 true .stop
    .stop))
    .stop)
    .stop)
    .stop))
    .stop)))
    (.next 2 0x6039f3000ff006bf98303cf0050 true (.next 1 0xc01df22027f00c3dd822be70014 true (.next 0 0x2df0c02bf2203ed80c3eb0228041 true (.next 1 0x27f28039f0a03e70283f980a8005 true (.next 3 0x18017f06035f3e70283f980a8005 true .stop
    .stop)
    (.next 2 0x2fd8843b70303af0882fb202c001 false (.next 3 0x10437d8503d736f0481fb1029001 false (.next 2 0x2bf0a02402df0143f5bdb0128011 true (.next 1 0x1400a01bf2df3eb3f58240128011 true .stop
    (.next 3 0x14035f1bf1200143f5bdb0128011 true .stop
    .stop))
    .stop)
    .stop)
    (.next 3 0x12033f1401df3ed80c3eb0228041 true .stop
    .stop)))
    (.next 2 0x841fd83037708839f202af71004 false (.next 3 0x37da043d709004835f1029f74004 false (.next 2 0xa01bf2df2803f5824012bd70044 true (.next 1 0x35f1bf12028000a8243edbd70044 true (.next 0 0x2bf35f24012001400abdb3ed8011 true .stop
    .stop)
    (.next 3 0x35f24012017f3f5824012bd70044 true .stop
    .stop))
    .stop)
    .stop)
    (.next 3 0x33f2201df18000c3dd822be70014 true .stop
    .stop)))
    (.next 3 0x39f0600ff300006bf98303cf0050 true (.next 2 0x6bf9be701833f0c03000ff5000 true (.next 1 0x3f33ed81280c1802401bf27f1400 true .stop
    (.next 3 0x3f98068183e733f0c03000ff5000 true (.next 1 0xc012bedbf31802401bf27f1400 true .stop
    .stop)
    .stop))
    .stop)
    .stop))
    (.next 3 0x3f9806be70180c033f3000ff5000 true (.next 1 0x3f3012bed80c1801bf24027f1400 true (.next 2 0x483cf1fd9042fb20286036f0410 false (.next 3 0x3af0282042fd9fb1028a03af0110 false (.next 1 0x500281fb2fda04102b5f3af0110 false (.next 2 0x1400abeb3f5a8014017f2bf1100 true .stop
    .stop)
    (.next 2 0x3eb00a8143f597f1402802bf1100 true .stop
    .stop))
    .stop)
    .stop)
    (.next 2 0x6039f0ff3003f98068303cf0050 true (.next 1 0x33f1df22018000c022bddbe70014 true (.next 0 0x2df33f14022001280c3eb3dd8041 true (.next 1 0x18017f39f0a03e7028006bf58005 true (.next 3 0x27f28006035f3e7028006bf58005 true .stop
    .stop)
    .stop)
    .stop)
    (.next 3 0x39f0603000ff3f98068303cf0050 true (.next 1 0xc02201df27f00c022bddbe70014 true (.next 0 0x1200c02bf1df01280c3eb3dd8041 true .stop
    .stop)
    .stop)
    .stop))
    .stop))
    .stop))))

noncomputable def path2 : Paths :=
  (.next 0 0x5682ea1c11a93b23d85f0af5110 false (.next 1 0x5c03aa1690e87b0bd91f22f1510 false (.next 0 0x3a85c10ea168bd87b22f11f4540 false (.next 2 0x3c5ba310ea16b42b8422f11f4540 false (.next 1 0x9a9e33d18968b73a01c29374504 false (.next 2 0x3472582d9a86b0a8db0d2b170544 true .stop
    .stop)
    .stop)
    .stop)
    (.next 2 0x3a33c5a1690eb8434291f22f1510 false (.next 1 0x56bd19e311a93b1c2ba00af5110 false (.next 0 0x3d185691a9e31c293b0af3a05440 false (.next 2 0x6ab8b30a8eb2b9a86a8f2b04450 true (.next 1 0xca9cb22aa6b2b32a2a9da984414 true (.next 3 0x32b22a9cb18a97316295d9581114 true .stop
    .stop)
    (.next 3 0x38b06a8eb30a97994694f1701150 true .stop
    .stop))
    .stop)
    (.next 2 0x38b06a8eb30aa86ab9ab028f1150 true (.next 3 0x6ab8b30a8eb14697997014f4450 true .stop
    .stop)
    .stop))
    .stop)
    .stop))
    (.next 2 0x38b395b1430aa8694694f28f1150 true (.next 1 0xd41d59cb18a973162aa2aa71114 true (.next 0 0x2d58d414a9cb1529732ab2a2c441 true (.next 1 0x18aa94395b4b2a7157146a8ac405 true .stop
    (.next 2 0x12ab2b14a9cb2ada8c2ab2a2c441 true (.next 1 0x18a96b06ab4b2a72a82b9a8ac405 true (.next 3 0x26b28ab8b0aa96716817994a9105 true .stop
    .stop)
    (.next 3 0x2cb0caaab22a96d94c16b1629141 true (.next 2 0x2ad8ac1b31329ab18aa5b252c111 true .stop
    .stop)
    .stop))
    (.next 3 0x134335aab22aa92ab316b1629141 true (.next 1 0x26b1758740aa96729728694a9105 true .stop
    (.next 2 0x152b531b3132a54275a5b252c111 true (.next 1 0x2a73472469268eb0f58e40d28511 true (.next 0 0x3471a7126a868f58db0d28e80544 true .stop
    .stop)
    .stop)
    .stop))
    .stop)))
    (.next 2 0x32b22a9cb18aa8c29daa2aa71114 true (.next 3 0xca9cb22aa6b14c15d9629674414 true (.next 2 0xac1ad93297318a99b252a571444 true .stop
    .stop)
    .stop)
    (.next 3 0x335a3422aa6b2b32a29629674414 true (.next 1 0x6a8740f58eb146a86a8f14f4450 true .stop
    (.next 2 0x353252932973275a64252a571444 true (.next 1 0xa6a46ac71670ca8e40ed8d75044 true (.next 0 0x1468a69a72c70d40ca8db0edd011 true .stop
    .stop)
    .stop)
    .stop))
    .stop)))
    .stop)
    (.next 3 0x4e836a1a91c23b13d89f06f5410 false (.next 2 0x39338db12b0c186a4698f24f1450 true (.next 1 0xc69d99c71983330e2b228e75014 true (.next 0 0x2d98c69581c70d2b330eb322d041 true (.next 1 0x18c292b8db5326719724698a9405 true .stop
    (.next 3 0x126b39aa72380d2b330eb322d041 true (.next 1 0x27316d8728ac26719724698a9405 true .stop
    .stop)
    .stop))
    (.next 3 0x339a26a382673330e2b228e75014 true (.next 1 0x6c0728ed8f3186a4698f24f1450 true .stop
    .stop)
    .stop))
    .stop)
    .stop)
    .stop)))
    (.next 1 0x8ea1683a89c23711f0bd8775404 false (.next 0 0x11688e85c03a92f23707b0bdd101 false (.next 1 0x11c09a85682e86f0b713b23d9501 false (.next 2 0x2a7347246926b1430ab1b32d8511 true (.next 1 0x152b531b31329ab18a9a41adc111 true (.next 0 0x35325293297318a99b1ad9a81444 true (.next 1 0xa6a46ac7167335b1b312b285044 true .stop
    (.next 3 0xb29b32d3292a4aa5b26da684144 true .stop
    .stop))
    (.next 2 0x2cb0caaab22aa92ab329429d9141 true (.next 3 0x12ab2b14a9cb15297315415dc441 true .stop
    .stop)
    (.next 3 0x2b30b2a52ad326b24aa6426d9411 true .stop
    .stop)))
    .stop)
    .stop)
    (.next 2 0x28f317344322a1690eb4b38d8151 false (.next 1 0x1d015719b1a29e312a8a6ba58115 false (.next 0 0x2572d016295b11a9d33a98aa8445 false (.next 3 0x1b013729b2a2a1aad336986a8145 false (.next 2 0x1929733930b2a58257279a4ac105 true (.next 1 0x2c7327146a268ed8f30d40e28541 true .stop
    .stop)
    .stop)
    .stop)
    (.next 2 0x26b28ab8b0aaa98297286ab59105 true (.next 3 0x18a96b06ab4b158157146975c405 true .stop
    .stop)
    (.next 3 0x2372b0262a5b2e322a866b658415 false (.next 1 0x1628e40b70cf05688eacb1cdc051 false (.next 2 0x1268c6aa71c70d28cc0eb0ddd041 true .stop
    .stop)
    (.next 2 0x273292872b53267268246a759405 true .stop
    .stop))
    .stop)))
    .stop)
    .stop))
    (.next 2 0x31718f322b8410ea26b8db470454 false (.next 1 0xe299b0d73903b18a69329c74054 false (.next 0 0x29b0e2b500d7096bb19cb1329051 false (.next 2 0x146b59a582c732b0ca8db312d011 true (.next 1 0x14c34da52ad326b24a99b1929411 true .stop
    (.next 3 0x2b98a69a713832b0ca8db312d011 true .stop
    .stop))
    .stop)
    (.next 2 0x359a46ac72980cab1b3128d75044 true (.next 3 0xa69b99381670cab1b3128d75044 true .stop
    .stop)
    (.next 3 0x31b262b30077371866a32ac71054 false (.next 1 0xe42628cf07708e8669cdac71054 false (.next 2 0xc6a269c72670cc0e28dd8e75014 true .stop
    .stop)
    .stop)
    .stop)))
    .stop)
    .stop))
    (.next 2 0x395b8b30ab14146a86a8f14f4450 true (.next 1 0xca9cb1d59942b32a29629674414 true (.next 0 0x2cb0ca9541d5a92ab316b1629141 true (.next 1 0x19428ab8b35596729728694a9105 true .stop
    (.next 2 0x152b5324c2cd9ab18aa5b252c111 true (.next 1 0x158347246ad98eb30ab1b0d28511 true (.next 3 0x2a70b81b99268eb30ab1b0d28511 true .stop
    .stop)
    (.next 3 0x2b30b29ad92c26b24a99b1929411 true .stop
    .stop))
    (.next 3 0x12ab2b2b5a341529732ab2a2c441 true (.next 1 0x27596b06a8b42a7157146a8ac405 true .stop
    .stop)
    .stop)))
    (.next 2 0x353252acda8c18a99b252a571444 true (.next 3 0xb29b312c16da4aa5b1929974144 true (.next 1 0xb81a7126979b0a8db0d2b170544 true .stop
    .stop)
    .stop)
    (.next 3 0x32b22aa34275973162aa2aa71114 true (.next 1 0x7406a8eb0f5a8694694f28f1150 true .stop
    .stop)
    .stop)))
    .stop)
    (.next 3 0x3684e91c21a93da3b06f09f5140 false (.next 1 0x9c21a83688e87709f13da371504 false (.next 0 0x11a89c04e8368af07723b13dc501 false (.next 2 0x2c7327146a26b12b0c32b31d8541 true (.next 1 0x1929733930b29a71a81869b5c105 true (.next 0 0x273292872b531981971b998a9405 true (.next 1 0x1268c6aa71c732db33314322d041 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    (.next 2 0x3271c7226986b0c322b1db270514 true (.next 1 0x72b930f33129b99869b018f4150 true (.next 0 0x393072b128f31869b998f1b01450 true (.next 1 0xc6a269c726733331db22b185014 true .stop
    (.next 3 0x72b930f3312a46a79a4f2704150 true (.next 1 0x3271c72269868f30dd8e28d80514 true .stop
    .stop)
    .stop))
    (.next 3 0x393072b128f3279a46a7024f1450 true .stop
    .stop))
    .stop)
    (.next 3 0x9aa1c02e8968b705f23d9374504 false (.next 2 0x3471a7126a86b0ab2432db170544 true (.next 1 0xb29b32d32929b59a41929974144 true (.next 0 0x2b30b2a52ad31941b599b1929411 true (.next 1 0x1468a69a72c732b335b24312d011 true .stop
    .stop)
    (.next 2 0x34da4c2d3292a4aa5b1929974144 true .stop
    .stop))
    .stop)
    .stop)
    .stop)))
    (.next 2 0x38db9330c312a46986a4f18f4150 true (.next 1 0xd81c71d99868f33228e2b270514 true (.next 0 0x2c70d81469d9b128f332b0e28541 true (.next 1 0x192a8c39334d9a7257186a4ac105 true .stop
    (.next 3 0x1383272b9a26b128f332b0e28541 true (.next 1 0x26d97306c0b29a7257186a4ac105 true .stop
    .stop)
    .stop))
    (.next 3 0x327238226a798f33228e2b270514 true (.next 1 0x7286c0f30eda46986a4f18f4150 true .stop
    .stop)
    .stop))
    .stop)
    .stop))
    .stop))))

noncomputable def path3 : Paths :=
  (.next 0 0x3a982ea1c2e5ac423d85f3505110 false (.next 1 0x5c03a9e9af187b0bdae01d01510 false (.next 0 0x3a85c2f19e98bd87b1d02e04540 false (.next 1 0x365a1c02eb69b4805f23dac84504 false (.next 2 0xb81a71269798f5b2432d8e80544 true (.next 1 0xb29b312c16d9b59a426da684144 true (.next 0 0x2b30b29ad92c1941b5a6426d9411 true (.next 1 0x2b98a69a71380d4335b240edd011 true .stop
    .stop)
    (.next 2 0x34da4c12c16da4aa5b26da684144 true .stop
    .stop))
    (.next 3 0x3472582d9a868f5b2432d8e80544 true (.next 1 0x34da4c2d32929b59a426da684144 true .stop
    .stop)
    .stop))
    (.next 3 0x9c1e5bc988eb8809f13d9c81504 false (.next 2 0xd81c71d9986b0c0ddb1d8d80514 true (.next 3 0x327238226a79b0c0ddb1d8d80514 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x3c5ba32f19e9b42b841d02e04540 false (.next 1 0x3659e33d1b69b483a01c2ac84504 false (.next 2 0xb82582d99798f58db0d28e80544 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x3a33c59e9af1b84342ae01d01510 false (.next 1 0x3a9bd19e32e5ac41c2ba03505110 false (.next 0 0x3d1ba9ae59e31c2ac43503a05440 false (.next 2 0x6a8740f58eb2b99799702b04450 true (.next 1 0x335a3422aa6b14c15da9da984414 true .stop
    .stop)
    (.next 3 0x3c9bb1ae31e5ac29c43903605140 false (.next 2 0x7286c0f30ed9b9a799b02704150 true .stop
    .stop)
    .stop))
    (.next 2 0x7406a8eb0f5979ab9ab01701150 true .stop
    (.next 3 0x3b1bc99e5ae31c42c2b603905410 false (.next 2 0x6c0728ed8f32799b9a701b01450 true .stop
    .stop)
    .stop)))
    .stop)
    .stop))
    (.next 2 0x74395b140f597994694f1701150 true (.next 1 0xd41d5a3427597316295d9581114 true (.next 0 0x2d58d42b5a3415297315415dc441 true (.next 1 0x275a943958b4158157146975c405 true (.next 3 0x194175874355a98297286ab59105 true .stop
    .stop)
    (.next 2 0x12ab2b2b5a342ada8c15415dc441 true (.next 1 0x27596b06a8b41582a82b9975c405 true .stop
    (.next 3 0x2cb0ca9541d596d94c29429d9141 true (.next 1 0x19428ab8b355a98168179ab59105 true (.next 0 0x18aa94395b4b1582a82b9975c405 true .stop
    .stop)
    .stop)
    .stop))
    (.next 3 0x1343359541d5a92ab329429d9141 true (.next 2 0x152b5324c2cda542759a41adc111 true .stop
    .stop)
    .stop)))
    (.next 2 0x32b22aa34275a8c29d95d9581114 true (.next 3 0xca9cb1d599414c15da9da984414 true (.next 1 0x395b8b30ab142b99799702b04450 true .stop
    (.next 2 0xac1adacda8c18a99b1ad9a81444 true (.next 1 0x3599b9938298335b1b312b285044 true .stop
    .stop)
    .stop))
    .stop)
    (.next 3 0x335a341d59942b32a2a9da984414 true (.next 2 0x353252acda8c275a641ad9a81444 true (.next 1 0x359a46ac72983358e40edb285044 true (.next 0 0x146b59a582c70d4335b240edd011 true .stop
    (.next 3 0xa69b99381673358e40edb285044 true .stop
    .stop))
    .stop)
    .stop)
    .stop)))
    (.next 3 0x3958740f5b142b9a86a8f2b04450 true .stop
    .stop))
    (.next 3 0x4ebc99e591c1c413d89f3905410 false (.next 1 0x3b1bc9a1a91c23b13db603905410 false (.next 0 0x3c9bb191c21a93da3b3903605140 false (.next 2 0x38db9330c3129b9a799b02704150 true .stop
    .stop)
    (.next 2 0x39338db12b0c2799b9a701b01450 true (.next 1 0xc69d99c71980cc31d8ddb185014 true (.next 0 0x2d98c69581c732d8cc3140ddd041 true (.next 1 0x18c292b8db531982681b9a759405 true .stop
    (.next 3 0x126b39aa723832d8cc3140ddd041 true .stop
    .stop))
    (.next 3 0x339a26a382670cc31d8ddb185014 true .stop
    .stop))
    .stop)
    (.next 3 0x3a9bd1a1c11a93b23dba03505110 false (.next 2 0x38b395b1430a979ab9ab01701150 true (.next 1 0xd41d59cb18aa8c29d95d9581114 true (.next 0 0x2d58d414a9cb2ada8c15415dc441 true .stop
    .stop)
    .stop)
    .stop)
    .stop)))
    (.next 2 0x6c38d8edb0c1869b998f1b01450 true (.next 1 0x3399d9a3819833331db22b185014 true (.next 0 0x2d9b3995823832db33314322d041 true (.next 1 0x18c16db8d8ac1981971b998a9405 true (.next 3 0x26da8c06c34da58257279a4ac105 true .stop
    .stop)
    .stop)
    .stop)
    (.next 3 0x38d86c30c0eda46a79a4f2704150 true (.next 1 0xd82381d9a798f30dd8e28d80514 true (.next 0 0x1380d82b99d98ed8f30d40e28541 true .stop
    .stop)
    .stop)
    .stop))
    .stop))
    .stop)))
    (.next 1 0x3719e983a89c1c82e00bd8775404 false (.next 0 0x2e9b7185c03aad01c807b0bdd101 false (.next 1 0x11c365ba982e86f3482c423d9501 false (.next 2 0x2a70b81b9926b140f58e432d8511 true (.next 1 0x2ad8ac1b3132a542759a41adc111 true (.next 0 0xac1ad932973275a641ad9a81444 true .stop
    (.next 2 0x134335aab22a96d94c29429d9141 true .stop
    (.next 3 0x14c34da52ad31941b5a6426d9411 true .stop
    .stop)))
    (.next 3 0x158347246ad9b140f58e432d8511 true .stop
    .stop))
    (.next 3 0x2e589c04ebc98af3881c413dc501 false (.next 2 0x2c70d81469d98edb0c0d431d8541 true (.next 1 0x192a8c39334da581a82799b5c105 true .stop
    (.next 3 0x1383272b9a268edb0c0d431d8541 true (.next 1 0x26d97306c0b2a581a82799b5c105 true .stop
    .stop)
    .stop))
    .stop)
    .stop))
    (.next 2 0x1700e83443229e9af1b4b38d8151 false (.next 1 0x1d02a82641a29e32d5b59ba58115 false (.next 2 0x26b1758740aaa98168179ab59105 true .stop
    (.next 3 0x1c82b02629a42e31d5b99b658415 false (.next 2 0x27316d8728ac1982681b9a759405 true .stop
    .stop)
    .stop))
    .stop)
    .stop))
    (.next 2 0xe8270322b842f19d9b8db470454 false (.next 1 0xe2a643283903b1b59acd9c74054 false (.next 0 0x1640e2b50328369bb19cb2cd9051 false (.next 2 0x2b9b59a581380d40ca8db0edd011 true (.next 1 0x14c34d9ad92c26b24aa6426d9411 true .stop
    .stop)
    .stop)
    (.next 2 0x3599b99382980ca8e40ed8d75044 true .stop
    .stop))
    .stop)
    .stop))
    (.next 2 0x3958740f5b1414697997014f4450 true (.next 1 0x335a341d599414c15d9629674414 true (.next 0 0x1343359541d596d94c16b1629141 true (.next 1 0x19417587435596716817994a9105 true (.next 3 0x275a943958b42a72a82b9a8ac405 true .stop
    .stop)
    (.next 2 0x2ad8ac24c2cda54275a5b252c111 true (.next 1 0x1580b81b9ad98eb0f58e40d28511 true .stop
    (.next 3 0x14c34d9ad92c1941b599b1929411 true (.next 1 0x2b9b59a5813832b335b24312d011 true .stop
    .stop)
    .stop))
    (.next 3 0x2d58d42b5a342ada8c2ab2a2c441 true .stop
    .stop)))
    (.next 2 0xac1adacda8c275a64252a571444 true (.next 3 0x34da4c12c16d9b59a41929974144 true .stop
    .stop)
    (.next 3 0xd41d5a34275a8c29daa2aa71114 true .stop
    .stop)))
    (.next 3 0x74395b140f5a86ab9ab028f1150 true .stop
    .stop))
    (.next 3 0x3c984e91c1e593d9c439009f5140 false (.next 1 0x9c21abc9b71b8836013da371504 false (.next 0 0x11a89c3b1bc9b5038823b13dc501 false (.next 2 0x1380d82b99d9b12b0c32b31d8541 true (.next 1 0x26da8c06c34d9a71a81869b5c105 true (.next 3 0x18c16db8d8ac267268246a759405 true .stop
    .stop)
    .stop)
    (.next 3 0x11c09aba9bd1b9034813b23d9501 false (.next 2 0x1580b81b9ad9b1430ab1b32d8511 true (.next 1 0x2ad8ac24c2cd9ab18a9a41adc111 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0xd82381d9a79b0c322b1db270514 true .stop
    (.next 3 0x9aa1c3d1b69b483a023d9374504 false (.next 2 0xb82582d9979b0ab2432db170544 true .stop
    .stop)
    .stop)))
    (.next 2 0x38d86c30c0ed9b99869b018f4150 true (.next 3 0x6c38d8edb0c279a46a7024f1450 true (.next 1 0x3399d9a381980cc0e28dd8e75014 true (.next 0 0x2d9b399582380d28cc0eb0ddd041 true .stop
    .stop)
    .stop)
    .stop)
    .stop))
    .stop))))

noncomputable def path4 : Paths :=
  (.next 0 0x38187eb1e8e1bc683980f3f05550 true (.next 1 0xdea3e9c1a6183301dbe2bd85514 true (.next 0 0x13e8deaa19c182d8333d43e2d541 true (.next 1 0x261a9e87eb41bd8017039bcad505 true (.next 2 0x1f81073668598e1b2eb098fa8555 true (.next 1 0x1f291336c04d9a19aea49a7ac155 true (.next 0 0x2132f288dbac19e991a76a459455 true (.next 1 0x219ae68873b80deb11b368c5d055 true .stop
    .stop)
    (.next 3 0x2132f288dbac261a6e9899ba9455 true (.next 1 0x219ae68873b83218ee8c9b3ad055 true .stop
    .stop)
    .stop))
    (.next 3 0x2072f8099ba68e1b2eb098fa8555 true (.next 1 0x20daec0933b29a19aea49a7ac155 true .stop
    .stop)
    .stop))
    (.next 3 0x19e961b818bebd8017039bcad505 true (.next 2 0x1f8107099ba6b1e8d1b098fa8555 true (.next 1 0x20d91336c3b29a1a519b6a7ac155 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x285b030b18c9b56b8e9f42f2c551 false (.next 3 0x2833058a98d1b96b4eaf41f29551 false (.next 1 0x229951983245adc1eaba6b5ad115 false (.next 0 0x251929a859431daaec356baad445 false (.next 2 0x1eaaf409584b2a1951976abac455 true .stop
    .stop)
    (.next 2 0x1f42ea88b055961a91ab697a9155 true (.next 1 0x20b2eab74055a9ea9194997a9155 true .stop
    .stop)
    .stop))
    (.next 2 0x15e8be9a1ac182b035be43d2d511 true .stop
    .stop))
    .stop)
    .stop))
    (.next 2 0x3031858c9871b8eb66af29f81554 false (.next 1 0x3099918c3065ace9e6bb2b785154 false (.next 0 0x291b098a58c31d6aceb743b2d451 false (.next 1 0x231949985a431dc2eab66b9ad415 false (.next 2 0x1ec2f288d853261991a769ba9455 true (.next 1 0x219ae6b780470deb118c9b3ad055 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    (.next 3 0x3059830d1869b4eba69f2af84554 false (.next 2 0xbea5eac196183581b3d2be85544 true (.next 1 0x341a5e93e961bca81b02dbe85544 true .stop
    .stop)
    .stop)
    .stop))
    .stop))
    (.next 2 0x7eb81b1e8e1839bc680f3f05550 true (.next 1 0xde9c1a3ea618333e281dbd85514 true (.next 0 0x2c18deaa1a3ebd28333d401dd541 true (.next 1 0x261a9eb818bebd80173c6835d505 true (.next 2 0x1f8107099ba68e1b2e8f6b058555 true (.next 1 0x20d91336c3b2a5e9aea49985c155 true .stop
    .stop)
    (.next 3 0x19e96187eb41bd80173c6835d505 true .stop
    .stop))
    (.next 2 0x17ab030b1b368a9b8e9f410dc551 false (.next 3 0x2830fab568d1869b4eaf420d9551 false (.next 1 0x1d6aae983245adc1ea8598a5d115 false (.next 0 0x1aead6a859431daaec0a9855d445 false (.next 2 0x1eaaf409584b15eaaea89945c455 true .stop
    .stop)
    (.next 2 0x1f42ea88b055a9e96e949a859155 true .stop
    .stop))
    (.next 2 0x2a18bea5eac182b3cabe402dd511 true .stop
    .stop))
    .stop)
    (.next 3 0x13eb2195e9c1bd28333d401dd541 true .stop
    .stop)))
    (.next 2 0x30327ab36871b8e89990d9f81554 false (.next 3 0xfa9830d1b96b4e859a0daf84554 false (.next 2 0xbe9a1ac1a9ebca81b02dbe85544 true .stop
    .stop)
    .stop)
    (.next 3 0x321a3e9c199e8333e281dbd85514 true .stop
    .stop)))
    (.next 3 0x38187e8e1b1e839bc680f3f05550 true .stop
    .stop))
    (.next 3 0x7eb818e1b1ebc683980f3f05550 true (.next 1 0x3219c1a3e99e83301dbe2bd85514 true (.next 0 0x2c1b2195ea3e82d8333d43e2d541 true (.next 2 0x285b0334eb368a98719f42f2c551 false (.next 3 0x283305b56b2e8698b1af41f29551 false (.next 1 0x1d69519831baadc215859b5ad115 false (.next 2 0x1f411588b3aaa9ea9194997a9155 true .stop
    .stop)
    (.next 2 0x2a1b41a5e93e82b035be43d2d511 true .stop
    .stop))
    .stop)
    .stop)
    (.next 2 0x303185b36b8e871899af29f81554 false (.next 3 0x30598332eb968b18599f2af84554 false (.next 2 0x3419a193ea9e83581b3d2be85544 true .stop
    .stop)
    .stop)
    .stop))
    .stop)
    .stop)))
    (.next 1 0x3219c1a3e99ebcc3e281d8275514 true (.next 0 0x2c1b2195ea3ebd2bcc02b01dd541 true (.next 1 0x19e961b818be8273e83c6835d505 true (.next 2 0x2072f8099ba6b1e8d18f6b058555 true (.next 1 0x20daec0933b2a5ea519b6985c155 true (.next 0 0x1ec10db72853261a6e9899ba9455 true (.next 1 0x1e6919b780473218ee8c9b3ad055 true .stop
    .stop)
    (.next 2 0x1b6931a832ba9259ec396895d145 false (.next 3 0x251ad697a943225aec356855d445 false (.next 2 0x215af436a84b2a1aae976945c455 true .stop
    .stop)
    .stop)
    (.next 3 0x1ec10db7285319e991a76a459455 true (.next 1 0x1e6919b780470deb11b368c5d055 true .stop
    .stop)
    .stop)))
    (.next 3 0x1f8107366859b1e8d18f6b058555 true (.next 1 0x1f291336c04da5ea519b6985c155 true .stop
    .stop)
    .stop))
    (.next 3 0x261a9e87eb418273e83c6835d505 true (.next 2 0x2072f83668598e1b2e8f6b058555 true (.next 1 0x1f2aec09304da5e9aea49985c155 true (.next 0 0x1ec2f288d85319ea6e989a459455 true (.next 1 0x219ae6b780473218eeb368c5d055 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    .stop))
    (.next 2 0x17a8fc34eb368a9871a0b10dc551 false (.next 3 0x17c0fab56b2e8698b190b20d9551 false (.next 1 0x1d6aaea7c1ba9232158598a5d115 false (.next 0 0x1aead697aabc2259130a9855d445 false (.next 2 0x21590b36abb415eaaea89945c455 true (.next 1 0x1ea90b095bb42a1aae976945c455 true .stop
    .stop)
    .stop)
    (.next 2 0x20b115b743aaa9e96e949a859155 true (.next 1 0x1f411588b3aa96196eab6a859155 true (.next 0 0x215af436a84b15e951a89abac455 true .stop
    .stop)
    .stop)
    .stop))
    (.next 2 0x2a1b41a5e93ebd43ca81b02dd511 true (.next 1 0x15eb419a193e82b3cabe402dd511 true .stop
    .stop)
    .stop))
    .stop)
    .stop))
    (.next 2 0xfc27ab36b8e87189990da071554 false (.next 1 0xf6a6eb3c39a931a1984d8875154 false (.next 0 0x16e8f6b5ab3c22993188b04dd451 false (.next 1 0x1ceab6a7a9bc223115899865d415 false (.next 2 0x21310db72bac19ea6e989a459455 true (.next 1 0x1e69198873b83218eeb368c5d055 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    (.next 3 0xfaa7c32eb968b1859a0d9074554 false (.next 2 0x3419a193ea9ebcabe402d8175544 true (.next 1 0xbe9a1ac1a9e835be43d28175544 true (.next 0 0x2a18bea5eac1bd403581b3d2d511 true .stop
    .stop)
    .stop)
    .stop)
    .stop))
    .stop))
    (.next 2 0x38187e8e1b1ebc6839bf000f5550 true (.next 1 0x321a3e9c199ebcc01dbe28275514 true (.next 0 0x13eb2195e9c182dbcc02b3e2d541 true (.next 1 0x19e96187eb418273e8039bcad505 true (.next 2 0x2072f8366859b1e8d1b098fa8555 true (.next 1 0x1f2aec09304d9a1a519b6a7ac155 true .stop
    .stop)
    (.next 3 0x261a9eb818be8273e8039bcad505 true .stop
    .stop))
    (.next 2 0x2858fc34e8c9b56871a0b2f2c551 false (.next 3 0x17c3058a9b2eb968b190b1f29551 false (.next 1 0x229951a7c1ba923215ba6b5ad115 false (.next 0 0x25192997aabc225913356baad445 false (.next 2 0x21590b36abb42a1951976abac455 true .stop
    .stop)
    (.next 2 0x20b115b743aa961a91ab697a9155 true .stop
    .stop))
    (.next 2 0x15eb419a193ebd403581b3d2d511 true .stop
    .stop))
    .stop)
    (.next 3 0x2c18deaa1a3e82dbcc02b3e2d541 true .stop
    .stop)))
    (.next 2 0xfc1858c9b8e871b66af2a071554 false (.next 3 0x305a7c32e8698b1ba69f29074554 false (.next 2 0x341a5e93e961835be43d28175544 true .stop
    .stop)
    .stop)
    (.next 3 0xde9c1a3ea61bcc01dbe28275514 true .stop
    .stop)))
    (.next 3 0x7eb81b1e8e1bc6839bf000f5550 true .stop
    .stop))
    (.next 3 0x38187eb1e8e1839bc6bf000f5550 true (.next 1 0xdea3e9c1a61bcc3e281d8275514 true (.next 0 0x13e8deaa19c1bd2bcc02b01dd541 true (.next 2 0x17a8fc0b18c9b56b8ea0b10dc551 false (.next 3 0x17c0fa8a98d1b96b4e90b20d9551 false (.next 1 0x229aaea7c2459231eaba68a5d115 false (.next 0 0x1ae929a85abc1da9130a9baad445 false (.next 2 0x1ea90b095bb415e951a89abac455 true .stop
    .stop)
    (.next 2 0x20b2eab7405596196eab6a859155 true .stop
    .stop))
    (.next 2 0x15e8be9a1ac1bd43ca81b02dd511 true .stop
    .stop))
    .stop)
    .stop)
    (.next 2 0xfc27a8c9871b8eb6690da071554 false (.next 1 0x309a6eb3c0659319e6bb28875154 false (.next 0 0x16eb098a5b3c1d693188b3b2d451 false (.next 1 0x231949a7a9bc223115b66b9ad415 false (.next 2 0x21310db72bac261991a769ba9455 true (.next 1 0x1e69198873b80deb118c9b3ad055 true .stop
    .stop)
    .stop)
    .stop)
    .stop)
    (.next 3 0xfaa7c0d1869b4eba6a0d9074554 false (.next 2 0xbea5eac1961bcabe402d8175544 true .stop
    .stop)
    .stop))
    .stop))
    .stop)
    .stop))))

noncomputable def seeds : List (ℕ × Paths) := [
  (0x68068180180c00c03003005000,path0), (0x6bf98183e70c033f3000ff5000,path1),
  (0x2e85691aa1c23d93b0af05f5440,path2), (0x2eba9ae5a1c23dac435005f5440,path3),
  (0x7eb818e1b1e839bc6bf000f5550,path4)]

def reps : List ℕ := [
  0x68068180180c00c03003005000, 0x6bf98183e70c033f3000ff5000, 0x2e85691aa1c23d93b0af05f5440,
  0x2eba9ae5a1c23dac435005f5440, 0x7eb818e1b1e839bc6bf000f5550]

def kids : List ℕ := [
  0x68068180180c00c03003005000, 0xc01281280c1802402401801400, 0x1280c00c012a401801802404100,
  0x18018006806b003000c00c00500, 0xa81400a8141402801402804400, 0x1400a81400aa801402801401100,
  0x600603003000068068300300050, 0xc022022018000c0228228180014, 0x1200c014022001280c0140228041,
  0x1802800600a001802800680a8005, 0x1400a024012001400a8240128011, 0xa024012028000a8240128280044,
  0x6bf98183e70c033f3000ff5000, 0x3f9806be701833f0c00ff3005000, 0x3f3012bed80c27f2401bf1801400,
  0x12bf300c3eda4027f1801bf4100, 0x183e7006bf9b000ff0c033f0500, 0xabeb3f58142bf28014017f4400,
  0x3eb00a8143f5a802bf17f1401100, 0x1400abeb3f597f2bf2801401100, 0xabeb3f581414017f2bf2804400,
  0x3f5beb00a8142bf17f1402804400, 0x12bf300c3ed9bf18027f2404100, 0x183e7006bf98ff30033f0c00500,
  0x3e7018006bf9b000ff33f0c00500, 0x1280c3f33ed9bf27f1802404100, 0x183e73f9806b000ff33f0c00500,
  0x3edbf300c0129bf27f1802404100, 0x2bf35f2401203eb3f58240128011, 0x35f1bf1202803f5bdb0128280044,
  0x39f0600ff3003f9806bcf0300050, 0x33f2201df1803f3022bdd8180014, 0x12033f1401df012bf30143dd8041,
  0x18017f06035f0183d7006bf58005, 0x27f28039f0a00183d7006bf58005, 0x14035f1bf1203eb00a8243ed8011,
  0x2bf0a02402df3eb00a8243ed8011, 0x2df0c02bf220012bf30143dd8041, 0x35f24012017f00abdb3ed8280044,
  0xa02402df17f3f5bdb0128280044, 0xa01bf2df28000abdb3ed8280044, 0xc01df22027f3f3022bdd8180014,
  0x6039f3000ff3f9806bcf0300050, 0x3f98068183e70c033f0ff3005000, 0xc012bedbf327f1bf2401801400,
  0x6bf9be70180c033f0ff3005000, 0x3f33ed81280c27f1bf2401801400, 0x6bf98183e733f0c00ff3005000,
  0xc3ed812bf327f2401bf1801400, 0x3eb3f581400a97f2bf2801401100, 0x143f5beb00aa802bf17f1401100,
  0x39f0603000ff006bf9bcf0300050, 0xc02201df27f3f33dd8228180014, 0x1200c02bf1df3edbf30140228041,
  0x27f28006035f0183d73f980a8005, 0x18017f39f0a00183d73f980a8005, 0x6039f0ff300006bf9bcf0300050,
  0x33f1df2201803f33dd8228180014, 0x2df33f1402203edbf30140228041, 0xc3ed812bf31801bf24027f1400,
  0x3ed80c3f30129bf18027f2404100, 0x3e70183f98068ff30033f0c00500, 0x3f581400abeb14017f2bf2804400,
  0xa8143f5beb2bf17f1402804400, 0x143f5beb00a97f1402802bf1100, 0x3eb3f581400aa8014017f2bf1100,
  0x3f5beb00a8141402802bf17f4400, 0x3f581400abeb2bf28014017f4400, 0xa8143f5beb1402802bf17f4400,
  0x3ed80c3f3012a4027f1801bf4100, 0x3e70183f9806b000ff0c033f0500, 0x183e73f98068ff3000c033f0500,
  0x3edbf300c012a4018027f1bf4100, 0x3e7018006bf98ff3000c033f0500, 0x1280c3f33eda4018027f1bf4100,
  0x1400a01bf2df01400abdb3ed8011, 0xa02402df17f00a8243edbd70044, 0x6039f3000ff006bf98303cf0050,
  0xc01df22027f00c3dd822be70014, 0x2df0c02bf2203ed80c3eb0228041, 0x27f28039f0a03e70283f980a8005,
  0x18017f06035f3e70283f980a8005, 0x2bf0a02402df0143f5bdb0128011, 0x1400a01bf2df3eb3f58240128011,
  0x14035f1bf1200143f5bdb0128011, 0x12033f1401df3ed80c3eb0228041, 0xa01bf2df2803f5824012bd70044,
  0x35f1bf12028000a8243edbd70044, 0x2bf35f24012001400abdb3ed8011, 0x35f24012017f3f5824012bd70044,
  0x33f2201df18000c3dd822be70014, 0x39f0600ff300006bf98303cf0050, 0x6bf9be701833f0c03000ff5000,
  0x3f33ed81280c1802401bf27f1400, 0x3f98068183e733f0c03000ff5000, 0xc012bedbf31802401bf27f1400,
  0x3f9806be70180c033f3000ff5000, 0x3f3012bed80c1801bf24027f1400, 0x1400abeb3f5a8014017f2bf1100,
  0x3eb00a8143f597f1402802bf1100, 0x6039f0ff3003f98068303cf0050, 0x33f1df22018000c022bddbe70014,
  0x2df33f14022001280c3eb3dd8041, 0x18017f39f0a03e7028006bf58005, 0x27f28006035f3e7028006bf58005,
  0x39f0603000ff3f98068303cf0050, 0xc02201df27f00c022bddbe70014, 0x1200c02bf1df01280c3eb3dd8041,
  0x2e85691aa1c23d93b0af05f5440, 0x3472582d9a86b0a8db0d2b170544, 0x6ab8b30a8eb2b9a86a8f2b04450,
  0xca9cb22aa6b2b32a2a9da984414, 0x32b22a9cb18a97316295d9581114, 0x38b06a8eb30a97994694f1701150,
  0x38b06a8eb30aa86ab9ab028f1150, 0x6ab8b30a8eb14697997014f4450, 0x38b395b1430aa8694694f28f1150,
  0xd41d59cb18a973162aa2aa71114, 0x2d58d414a9cb1529732ab2a2c441, 0x18aa94395b4b2a7157146a8ac405,
  0x12ab2b14a9cb2ada8c2ab2a2c441, 0x18a96b06ab4b2a72a82b9a8ac405, 0x26b28ab8b0aa96716817994a9105,
  0x2cb0caaab22a96d94c16b1629141, 0x2ad8ac1b31329ab18aa5b252c111, 0x134335aab22aa92ab316b1629141,
  0x26b1758740aa96729728694a9105, 0x152b531b3132a54275a5b252c111, 0x2a73472469268eb0f58e40d28511,
  0x3471a7126a868f58db0d28e80544, 0x32b22a9cb18aa8c29daa2aa71114, 0xca9cb22aa6b14c15d9629674414,
  0xac1ad93297318a99b252a571444, 0x335a3422aa6b2b32a29629674414, 0x6a8740f58eb146a86a8f14f4450,
  0x353252932973275a64252a571444, 0xa6a46ac71670ca8e40ed8d75044, 0x1468a69a72c70d40ca8db0edd011,
  0x39338db12b0c186a4698f24f1450, 0xc69d99c71983330e2b228e75014, 0x2d98c69581c70d2b330eb322d041,
  0x18c292b8db5326719724698a9405, 0x126b39aa72380d2b330eb322d041, 0x27316d8728ac26719724698a9405,
  0x339a26a382673330e2b228e75014, 0x6c0728ed8f3186a4698f24f1450, 0x2a7347246926b1430ab1b32d8511,
  0x152b531b31329ab18a9a41adc111, 0x35325293297318a99b1ad9a81444, 0xa6a46ac7167335b1b312b285044,
  0xb29b32d3292a4aa5b26da684144, 0x2cb0caaab22aa92ab329429d9141, 0x12ab2b14a9cb15297315415dc441,
  0x2b30b2a52ad326b24aa6426d9411, 0x1929733930b2a58257279a4ac105, 0x2c7327146a268ed8f30d40e28541,
  0x26b28ab8b0aaa98297286ab59105, 0x18a96b06ab4b158157146975c405, 0x1268c6aa71c70d28cc0eb0ddd041,
  0x273292872b53267268246a759405, 0x146b59a582c732b0ca8db312d011, 0x14c34da52ad326b24a99b1929411,
  0x2b98a69a713832b0ca8db312d011, 0x359a46ac72980cab1b3128d75044, 0xa69b99381670cab1b3128d75044,
  0xc6a269c72670cc0e28dd8e75014, 0x395b8b30ab14146a86a8f14f4450, 0xca9cb1d59942b32a29629674414,
  0x2cb0ca9541d5a92ab316b1629141, 0x19428ab8b35596729728694a9105, 0x152b5324c2cd9ab18aa5b252c111,
  0x158347246ad98eb30ab1b0d28511, 0x2a70b81b99268eb30ab1b0d28511, 0x2b30b29ad92c26b24a99b1929411,
  0x12ab2b2b5a341529732ab2a2c441, 0x27596b06a8b42a7157146a8ac405, 0x353252acda8c18a99b252a571444,
  0xb29b312c16da4aa5b1929974144, 0xb81a7126979b0a8db0d2b170544, 0x32b22aa34275973162aa2aa71114,
  0x7406a8eb0f5a8694694f28f1150, 0x2c7327146a26b12b0c32b31d8541, 0x1929733930b29a71a81869b5c105,
  0x273292872b531981971b998a9405, 0x1268c6aa71c732db33314322d041, 0x3271c7226986b0c322b1db270514,
  0x72b930f33129b99869b018f4150, 0x393072b128f31869b998f1b01450, 0xc6a269c726733331db22b185014,
  0x72b930f3312a46a79a4f2704150, 0x3271c72269868f30dd8e28d80514, 0x393072b128f3279a46a7024f1450,
  0x3471a7126a86b0ab2432db170544, 0xb29b32d32929b59a41929974144, 0x2b30b2a52ad31941b599b1929411,
  0x1468a69a72c732b335b24312d011, 0x34da4c2d3292a4aa5b1929974144, 0x38db9330c312a46986a4f18f4150,
  0xd81c71d99868f33228e2b270514, 0x2c70d81469d9b128f332b0e28541, 0x192a8c39334d9a7257186a4ac105,
  0x1383272b9a26b128f332b0e28541, 0x26d97306c0b29a7257186a4ac105, 0x327238226a798f33228e2b270514,
  0x7286c0f30eda46986a4f18f4150, 0x2eba9ae5a1c23dac435005f5440, 0xb81a71269798f5b2432d8e80544,
  0xb29b312c16d9b59a426da684144, 0x2b30b29ad92c1941b5a6426d9411, 0x2b98a69a71380d4335b240edd011,
  0x34da4c12c16da4aa5b26da684144, 0x3472582d9a868f5b2432d8e80544, 0x34da4c2d32929b59a426da684144,
  0xd81c71d9986b0c0ddb1d8d80514, 0x327238226a79b0c0ddb1d8d80514, 0xb82582d99798f58db0d28e80544,
  0x6a8740f58eb2b99799702b04450, 0x335a3422aa6b14c15da9da984414, 0x7286c0f30ed9b9a799b02704150,
  0x7406a8eb0f5979ab9ab01701150, 0x6c0728ed8f32799b9a701b01450, 0x74395b140f597994694f1701150,
  0xd41d5a3427597316295d9581114, 0x2d58d42b5a3415297315415dc441, 0x275a943958b4158157146975c405,
  0x194175874355a98297286ab59105, 0x12ab2b2b5a342ada8c15415dc441, 0x27596b06a8b41582a82b9975c405,
  0x2cb0ca9541d596d94c29429d9141, 0x19428ab8b355a98168179ab59105, 0x18aa94395b4b1582a82b9975c405,
  0x1343359541d5a92ab329429d9141, 0x152b5324c2cda542759a41adc111, 0x32b22aa34275a8c29d95d9581114,
  0xca9cb1d599414c15da9da984414, 0x395b8b30ab142b99799702b04450, 0xac1adacda8c18a99b1ad9a81444,
  0x3599b9938298335b1b312b285044, 0x335a341d59942b32a2a9da984414, 0x353252acda8c275a641ad9a81444,
  0x359a46ac72983358e40edb285044, 0x146b59a582c70d4335b240edd011, 0xa69b99381673358e40edb285044,
  0x3958740f5b142b9a86a8f2b04450, 0x38db9330c3129b9a799b02704150, 0x39338db12b0c2799b9a701b01450,
  0xc69d99c71980cc31d8ddb185014, 0x2d98c69581c732d8cc3140ddd041, 0x18c292b8db531982681b9a759405,
  0x126b39aa723832d8cc3140ddd041, 0x339a26a382670cc31d8ddb185014, 0x38b395b1430a979ab9ab01701150,
  0xd41d59cb18aa8c29d95d9581114, 0x2d58d414a9cb2ada8c15415dc441, 0x6c38d8edb0c1869b998f1b01450,
  0x3399d9a3819833331db22b185014, 0x2d9b3995823832db33314322d041, 0x18c16db8d8ac1981971b998a9405,
  0x26da8c06c34da58257279a4ac105, 0x38d86c30c0eda46a79a4f2704150, 0xd82381d9a798f30dd8e28d80514,
  0x1380d82b99d98ed8f30d40e28541, 0x2a70b81b9926b140f58e432d8511, 0x2ad8ac1b3132a542759a41adc111,
  0xac1ad932973275a641ad9a81444, 0x134335aab22a96d94c29429d9141, 0x14c34da52ad31941b5a6426d9411,
  0x158347246ad9b140f58e432d8511, 0x2c70d81469d98edb0c0d431d8541, 0x192a8c39334da581a82799b5c105,
  0x1383272b9a268edb0c0d431d8541, 0x26d97306c0b2a581a82799b5c105, 0x26b1758740aaa98168179ab59105,
  0x27316d8728ac1982681b9a759405, 0x2b9b59a581380d40ca8db0edd011, 0x14c34d9ad92c26b24aa6426d9411,
  0x3599b99382980ca8e40ed8d75044, 0x3958740f5b1414697997014f4450, 0x335a341d599414c15d9629674414,
  0x1343359541d596d94c16b1629141, 0x19417587435596716817994a9105, 0x275a943958b42a72a82b9a8ac405,
  0x2ad8ac24c2cda54275a5b252c111, 0x1580b81b9ad98eb0f58e40d28511, 0x14c34d9ad92c1941b599b1929411,
  0x2b9b59a5813832b335b24312d011, 0x2d58d42b5a342ada8c2ab2a2c441, 0xac1adacda8c275a64252a571444,
  0x34da4c12c16d9b59a41929974144, 0xd41d5a34275a8c29daa2aa71114, 0x74395b140f5a86ab9ab028f1150,
  0x1380d82b99d9b12b0c32b31d8541, 0x26da8c06c34d9a71a81869b5c105, 0x18c16db8d8ac267268246a759405,
  0x1580b81b9ad9b1430ab1b32d8511, 0x2ad8ac24c2cd9ab18a9a41adc111, 0xd82381d9a79b0c322b1db270514,
  0xb82582d9979b0ab2432db170544, 0x38d86c30c0ed9b99869b018f4150, 0x6c38d8edb0c279a46a7024f1450,
  0x3399d9a381980cc0e28dd8e75014, 0x2d9b399582380d28cc0eb0ddd041, 0x7eb818e1b1e839bc6bf000f5550,
  0x38187eb1e8e1bc683980f3f05550, 0xdea3e9c1a6183301dbe2bd85514, 0x13e8deaa19c182d8333d43e2d541,
  0x261a9e87eb41bd8017039bcad505, 0x1f81073668598e1b2eb098fa8555, 0x1f291336c04d9a19aea49a7ac155,
  0x2132f288dbac19e991a76a459455, 0x219ae68873b80deb11b368c5d055, 0x2132f288dbac261a6e9899ba9455,
  0x219ae68873b83218ee8c9b3ad055, 0x2072f8099ba68e1b2eb098fa8555, 0x20daec0933b29a19aea49a7ac155,
  0x19e961b818bebd8017039bcad505, 0x1f8107099ba6b1e8d1b098fa8555, 0x20d91336c3b29a1a519b6a7ac155,
  0x1eaaf409584b2a1951976abac455, 0x1f42ea88b055961a91ab697a9155, 0x20b2eab74055a9ea9194997a9155,
  0x15e8be9a1ac182b035be43d2d511, 0x1ec2f288d853261991a769ba9455, 0x219ae6b780470deb118c9b3ad055,
  0xbea5eac196183581b3d2be85544, 0x341a5e93e961bca81b02dbe85544, 0x7eb81b1e8e1839bc680f3f05550,
  0xde9c1a3ea618333e281dbd85514, 0x2c18deaa1a3ebd28333d401dd541, 0x261a9eb818bebd80173c6835d505,
  0x1f8107099ba68e1b2e8f6b058555, 0x20d91336c3b2a5e9aea49985c155, 0x19e96187eb41bd80173c6835d505,
  0x1eaaf409584b15eaaea89945c455, 0x1f42ea88b055a9e96e949a859155, 0x2a18bea5eac182b3cabe402dd511,
  0x13eb2195e9c1bd28333d401dd541, 0xbe9a1ac1a9ebca81b02dbe85544, 0x321a3e9c199e8333e281dbd85514,
  0x38187e8e1b1e839bc680f3f05550, 0x7eb818e1b1ebc683980f3f05550, 0x3219c1a3e99e83301dbe2bd85514,
  0x2c1b2195ea3e82d8333d43e2d541, 0x1f411588b3aaa9ea9194997a9155, 0x2a1b41a5e93e82b035be43d2d511,
  0x3419a193ea9e83581b3d2be85544, 0x3219c1a3e99ebcc3e281d8275514, 0x2c1b2195ea3ebd2bcc02b01dd541,
  0x19e961b818be8273e83c6835d505, 0x2072f8099ba6b1e8d18f6b058555, 0x20daec0933b2a5ea519b6985c155,
  0x1ec10db72853261a6e9899ba9455, 0x1e6919b780473218ee8c9b3ad055, 0x215af436a84b2a1aae976945c455,
  0x1ec10db7285319e991a76a459455, 0x1e6919b780470deb11b368c5d055, 0x1f8107366859b1e8d18f6b058555,
  0x1f291336c04da5ea519b6985c155, 0x261a9e87eb418273e83c6835d505, 0x2072f83668598e1b2e8f6b058555,
  0x1f2aec09304da5e9aea49985c155, 0x1ec2f288d85319ea6e989a459455, 0x219ae6b780473218eeb368c5d055,
  0x21590b36abb415eaaea89945c455, 0x1ea90b095bb42a1aae976945c455, 0x20b115b743aaa9e96e949a859155,
  0x1f411588b3aa96196eab6a859155, 0x215af436a84b15e951a89abac455, 0x2a1b41a5e93ebd43ca81b02dd511,
  0x15eb419a193e82b3cabe402dd511, 0x21310db72bac19ea6e989a459455, 0x1e69198873b83218eeb368c5d055,
  0x3419a193ea9ebcabe402d8175544, 0xbe9a1ac1a9e835be43d28175544, 0x2a18bea5eac1bd403581b3d2d511,
  0x38187e8e1b1ebc6839bf000f5550, 0x321a3e9c199ebcc01dbe28275514, 0x13eb2195e9c182dbcc02b3e2d541,
  0x19e96187eb418273e8039bcad505, 0x2072f8366859b1e8d1b098fa8555, 0x1f2aec09304d9a1a519b6a7ac155,
  0x261a9eb818be8273e8039bcad505, 0x21590b36abb42a1951976abac455, 0x20b115b743aa961a91ab697a9155,
  0x15eb419a193ebd403581b3d2d511, 0x2c18deaa1a3e82dbcc02b3e2d541, 0x341a5e93e961835be43d28175544,
  0xde9c1a3ea61bcc01dbe28275514, 0x7eb81b1e8e1bc6839bf000f5550, 0x38187eb1e8e1839bc6bf000f5550,
  0xdea3e9c1a61bcc3e281d8275514, 0x13e8deaa19c1bd2bcc02b01dd541, 0x1ea90b095bb415e951a89abac455,
  0x20b2eab7405596196eab6a859155, 0x15e8be9a1ac1bd43ca81b02dd511, 0x21310db72bac261991a769ba9455,
  0x1e69198873b80deb118c9b3ad055, 0xbea5eac1961bcabe402d8175544]

theorem representatives : seeds.map Prod.fst = reps := by decide +kernel

theorem coverage : forest letters seeds = kids := by decide +kernel

theorem children (f : Forced system points first) :
    ∀ y ∈ kids, Forced system points y := by
  rw [← coverage]
  apply forest_forced (P := points) (z := system) letters shift
  rw [representatives]
  intro y m
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact fun {_} => f
  · exact fun {_} => Branch1.forced
  · exact fun {_} => Branch2.forced
  · exact fun {_} => Branch3.forced
  · exact fun {_} => Branch4.forced

end Support425.Case1
