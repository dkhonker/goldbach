import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors057
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(18039003,5)]
private theorem part0 (prev : WindowThrough 4294967296 1210578743853057) : WindowThrough 4294967296 1210581293989889 :=
  gridWindow_sound (e:=25) data0 1210578743853057 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1210581293989883 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 35605332176173]},.lucas {root := 2, primeFactors := [2, 3, 11, 107, 6907, 364979]},.lucas {root := 2, primeFactors := [2, 3, 1151]},.lucas {root := 17, primeFactors := [2, 5, 23]},.lucas {root := 2, primeFactors := [2, 182489]},.lucas {root := 3, primeFactors := [2, 22811]},.lucas {root := 6, primeFactors := [2, 5, 2281]},.lucas {root := 7, primeFactors := [2, 3, 5, 19]}])
private theorem part1 (prev : WindowThrough 4294967296 1210581293989889) : WindowThrough 4294967296 1210585588957179 :=
  single_window_step p1 ⟨605290646994941,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(18039123,5),(18039175,3),(18039234,5),(18039295,3),(18039345,11),(18039385,3),(18039444,5),(18039507,7),(18039564,5),(18039627,7),(18039660,11),(18039703,3),(18039763,3),(18039795,7),(18039858,5),(18039909,5),(18039972,11),(18040032,7),(18040053,5),(18040108,3),(18040165,3),(18040228,3),(18040257,7)]
private theorem part2 (prev : WindowThrough 4294967296 1210585588957179) : WindowThrough 4294967296 1210665448505345 :=
  gridWindow_sound (e:=25) data2 1210585588957179 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1210665448505339 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 139, 967, 3889, 23633]},.lucas {root := 11, primeFactors := [2, 3]},.lucas {root := 5, primeFactors := [2, 7, 211]}])
private theorem part3 (prev : WindowThrough 4294967296 1210665448505345) : WindowThrough 4294967296 1210669743472635 :=
  single_window_step p3 ⟨605332724252669,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(18040383,5),(18040420,3),(18040462,3),(18040513,3),(18040572,7),(18040582,3)]
private theorem part4 (prev : WindowThrough 4294967296 1210669743472635) : WindowThrough 4294967296 1210687258886145 :=
  gridWindow_sound (e:=25) data4 1210669743472635 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1210687258886113 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 17, 59, 103, 17439119]},.lucas {root := 11, primeFactors := [2, 233, 37423]},.lucas {root := 6, primeFactors := [2, 3, 7, 11]}])
private theorem part5 (prev : WindowThrough 4294967296 1210687258886145) : WindowThrough 4294967296 1210691553853409 :=
  single_window_step p5 ⟨605343629443056,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(18040708,3),(18040758,5),(18040815,11),(18040869,5),(18040932,11),(18040995,11),(18041032,3),(18041088,5),(18041142,17),(18041202,7),(18041263,3),(18041317,3),(18041349,5),(18041404,3),(18041467,3),(18041487,11),(18041538,5),(18041580,7),(18041638,3),(18041688,5),(18041748,5),(18041809,3),(18041862,11),(18041914,3),(18041950,3),(18042013,3),(18042045,13),(18042103,3),(18042163,3),(18042207,7),(18042262,3),(18042304,3)]
private theorem part6 (prev : WindowThrough 4294967296 1210691553853409) : WindowThrough 4294967296 1210802820349953 :=
  gridWindow_sound (e:=25) data6 1210691553853409 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1210802820349921 := by primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2, 3, 5, 7, 229, 1573615643]},.lucas {root := 2, primeFactors := [2, 17, 46282813]},.lucas {root := 2, primeFactors := [2, 3, 683, 5647]},.lucas {root := 3, primeFactors := [2, 3, 941]}])
private theorem part7 (prev : WindowThrough 4294967296 1210802820349953) : WindowThrough 4294967296 1210807115317217 :=
  single_window_step p7 ⟨605401410174960,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(18042412,3),(18042457,3),(18042513,5),(18042574,3),(18042637,3),(18042700,3),(18042748,3),(18042805,3),(18042867,7),(18042874,3)]
private theorem part8 (prev : WindowThrough 4294967296 1210807115317217) : WindowThrough 4294967296 1210841072402433 :=
  gridWindow_sound (e:=25) data8 1210807115317217 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1210841072402407 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5441, 37090028561]},.lucas {root := 3, primeFactors := [2, 5, 17]},.lucas {root := 3, primeFactors := [2, 5, 13, 631, 56519]},.lucas {root := 13, primeFactors := [2, 7, 11, 367]}])
private theorem part9 (prev : WindowThrough 4294967296 1210841072402433) : WindowThrough 4294967296 1210845367369703 :=
  single_window_step p9 ⟨605420536201203,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(18042997,3),(18043060,3),(18043110,7),(18043168,3),(18043225,3),(18043285,3),(18043344,5),(18043404,5),(18043459,3),(18043500,11),(18043560,7),(18043612,3),(18043672,3),(18043707,7),(18043749,5),(18043797,11),(18043843,3),(18043897,3),(18043942,3),(18043980,7),(18044023,3),(18044079,5),(18044103,5),(18044152,3)]
private theorem part10 (prev : WindowThrough 4294967296 1210845367369703) : WindowThrough 4294967296 1210926837530625 :=
  gridWindow_sound (e:=25) data10 1210845367369703 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1210926837530573 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 67, 3701, 1220854829]},.lucas {root := 2, primeFactors := [2, 5, 37]},.lucas {root := 2, primeFactors := [2, 305213707]},.lucas {root := 3, primeFactors := [2, 3, 7, 509, 4759]},.lucas {root := 3, primeFactors := [2, 3, 13, 61]}])
private theorem part11 (prev : WindowThrough 4294967296 1210926837530625) : WindowThrough 4294967296 1210931132497869 :=
  single_window_step p11 ⟨605463418765286,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(18044277,17),(18044337,7),(18044400,7),(18044424,5),(18044478,5),(18044517,7),(18044574,5),(18044623,3),(18044680,3),(18044728,3),(18044755,3),(18044793,5),(18044842,3),(18044904,5),(18044958,5),(18045012,13),(18045063,5),(18045105,7),(18045162,11),(18045190,3),(18045243,5),(18045289,3),(18045322,3),(18045358,3),(18045415,3),(18045477,13),(18045535,3),(18045595,3),(18045643,3),(18045699,5),(18045729,5),(18045790,3),(18045834,5),(18045885,7),(18045939,5),(18045988,3),(18046032,7),(18046060,3),(18046120,3),(18046129,3),(18046189,3),(18046225,3),(18046272,11),(18046314,5),(18046359,5),(18046420,3),(18046465,3),(18046504,3),(18046560,23),(18046597,3),(18046627,3),(18046687,3),(18046737,11),(18046794,5),(18046833,5),(18046884,5)]
private theorem part12 (prev : WindowThrough 4294967296 1210931132497869) : WindowThrough 4294967296 1211110178947073 :=
  gridWindow_sound (e:=25) data12 1210931132497869 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1211110178947007 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 13, 5191981, 8971751]},.lucas {root := 2, primeFactors := [2, 3, 5, 86533]},.lucas {root := 2, primeFactors := [2, 3, 7211]},.lucas {root := 2, primeFactors := [2, 5, 7, 103]},.lucas {root := 23, primeFactors := [2, 5, 17, 2111]},.lucas {root := 7, primeFactors := [2, 5, 211]}])
private theorem part13 (prev : WindowThrough 4294967296 1211110178947073) : WindowThrough 4294967296 1211114473914303 :=
  single_window_step p13 ⟨605555089473503,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(18046998,5),(18047050,3),(18047103,5),(18047163,5),(18047224,3),(18047269,3),(18047329,3),(18047389,3),(18047439,5),(18047484,5),(18047520,7),(18047575,3),(18047635,3),(18047679,5),(18047718,5),(18047778,5),(18047823,5),(18047875,3),(18047938,3),(18047982,7),(18048027,7),(18048078,5),(18048129,5),(18048165,11),(18048198,5),(18048247,3),(18048288,5),(18048324,5),(18048379,3),(18048442,3),(18048493,3),(18048555,11),(18048607,3),(18048633,5),(18048675,7),(18048738,5)]
private theorem part14 (prev : WindowThrough 4294967296 1211114473914303) : WindowThrough 4294967296 1211234598780929 :=
  gridWindow_sound (e:=25) data14 1211114473914303 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1211234598780923 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 739, 72461, 11309659]},.lucas {root := 2, primeFactors := [2, 5, 3623]},.lucas {root := 5, primeFactors := [2, 1811]},.lucas {root := 6, primeFactors := [2, 5, 181]},.lucas {root := 3, primeFactors := [2, 3, 17, 110879]},.lucas {root := 13, primeFactors := [2, 55439]},.lucas {root := 13, primeFactors := [2, 53, 523]}])
private theorem part15 (prev : WindowThrough 4294967296 1211234598780929) : WindowThrough 4294967296 1211238893748219 :=
  single_window_step p15 ⟨605617299390461,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(18048825,7)]
private theorem part16 (prev : WindowThrough 4294967296 1211238893748219) : WindowThrough 4294967296 1211240437252097 :=
  gridWindow_sound (e:=25) data16 1211238893748219 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1211240437252091 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 7, 61, 593, 1571, 304489]},.lucas {root := 2, primeFactors := [2, 5, 157]},.lucas {root := 7, primeFactors := [2, 3, 4229]},.lucas {root := 2, primeFactors := [2, 7, 151]}])
private theorem part17 (prev : WindowThrough 4294967296 1211240437252097) : WindowThrough 4294967296 1211244732219387 :=
  single_window_step p17 ⟨605620218626045,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(18048948,5),(18048975,13),(18049027,3),(18049087,3),(18049105,3)]
private theorem part18 (prev : WindowThrough 4294967296 1211244732219387) : WindowThrough 4294967296 1211259227734017 :=
  gridWindow_sound (e:=25) data18 1211244732219387 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1211259227733983 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 7, 53, 983, 1660655987]},.lucas {root := 2, primeFactors := [2, 11, 2819, 26777]},.lucas {root := 2, primeFactors := [2, 1409]},.lucas {root := 3, primeFactors := [2, 11]},.lucas {root := 3, primeFactors := [2, 3347]},.lucas {root := 2, primeFactors := [2, 7, 239]}])
private theorem part19 (prev : WindowThrough 4294967296 1211259227734017) : WindowThrough 4294967296 1211263522701279 :=
  single_window_step p19 ⟨605629613866991,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(18049228,3),(18049275,11),(18049324,3),(18049374,5),(18049434,5),(18049492,3),(18049552,3),(18049602,7),(18049644,5),(18049690,3),(18049753,3),(18049810,3),(18049872,7),(18049923,5),(18049984,3),(18050034,5),(18050080,3),(18050130,19),(18050190,7),(18050238,5),(18050284,3),(18050328,5),(18050377,3),(18050440,3),(18050484,5),(18050535,11),(18050563,3),(18050613,5),(18050662,3),(18050713,3),(18050752,3),(18050809,3),(18050860,3),(18050920,3),(18050970,11),(18051015,7),(18051078,5),(18051139,3),(18051183,5),(18051225,7),(18051285,13),(18051345,7),(18051405,7),(18051463,3),(18051489,5),(18051550,3),(18051588,5),(18051637,3),(18051679,3),(18051715,3),(18051778,3),(18051837,11),(18051849,5)]
private theorem part20 (prev : WindowThrough 4294967296 1211263522701279) : WindowThrough 4294967296 1211443374456833 :=
  gridWindow_sound (e:=25) data20 1211263522701279 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1211443374456793 := by primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2, 3, 16825602423011]},.lucas {root := 2, primeFactors := [2, 5, 88813, 18944977]},.lucas {root := 5, primeFactors := [2, 3, 2467]},.lucas {root := 2, primeFactors := [2, 3, 137]},.lucas {root := 5, primeFactors := [2, 3, 19, 20773]},.lucas {root := 2, primeFactors := [2, 3, 577]}])
private theorem part21 (prev : WindowThrough 4294967296 1211443374456833) : WindowThrough 4294967296 1211447669424089 :=
  single_window_step p21 ⟨605721687228396,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(18051958,3),(18052017,7),(18052078,3),(18052138,3),(18052197,17),(18052239,5),(18052267,3),(18052327,3),(18052383,5),(18052432,3),(18052485,7),(18052530,11),(18052588,3),(18052639,3),(18052677,11),(18052723,3),(18052782,41),(18052822,3),(18052855,3),(18052903,3),(18052965,13),(18053014,3),(18053059,3),(18053112,19),(18053172,7),(18053214,5),(18053277,7),(18053323,3),(18053380,3),(18053442,7),(18053500,3)]
private theorem part22 (prev : WindowThrough 4294967296 1211447669424089) : WindowThrough 4294967296 1211554171191297 :=
  gridWindow_sound (e:=25) data22 1211447669424089 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1211554171191229 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 43, 269, 1231, 7090597]},.lucas {root := 3, primeFactors := [2, 3, 5, 41]},.lucas {root := 2, primeFactors := [2, 3, 196961]},.lucas {root := 6, primeFactors := [2, 5, 1231]}])
private theorem part23 (prev : WindowThrough 4294967296 1211554171191297) : WindowThrough 4294967296 1211558466158525 :=
  single_window_step p23 ⟨605777085595614,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(18053622,19),(18053665,3),(18053704,3),(18053760,7),(18053787,7),(18053850,7)]
private theorem part24 (prev : WindowThrough 4294967296 1211558466158525) : WindowThrough 4294967296 1211577659293697 :=
  gridWindow_sound (e:=25) data24 1211558466158525 prev (by decide +kernel)
private theorem p25 : Nat.Prime 1211577659293681 := by primality (cert := .witnesses [.lucas {root := 69, primeFactors := [2, 3, 5, 7, 61, 56533, 69709]},.lucas {root := 5, primeFactors := [2, 3, 7, 673]},.lucas {root := 11, primeFactors := [2, 3, 37, 157]}])
private theorem part25 (prev : WindowThrough 4294967296 1211577659293697) : WindowThrough 4294967296 1211581954260977 :=
  single_window_step p25 ⟨605788829646840,by decide⟩ (by decide) prev
private def data26 : List (ℕ × ℕ) := [(18053959,3),(18053995,3),(18054045,13),(18054103,3),(18054147,11),(18054204,5),(18054267,13),(18054330,11),(18054393,5),(18054445,3),(18054487,3),(18054547,3),(18054604,3),(18054648,5),(18054705,7),(18054760,3),(18054805,3),(18054868,3),(18054927,17),(18054978,5)]
private theorem part26 (prev : WindowThrough 4294967296 1211581954260977) : WindowThrough 4294967296 1211653358092289 :=
  gridWindow_sound (e:=25) data26 1211581954260977 prev (by decide +kernel)
private theorem p27 : Nat.Prime 1211653358092267 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 89, 81551, 27823249]},.lucas {root := 7, primeFactors := [2, 5, 7, 233]},.lucas {root := 7, primeFactors := [2, 3, 47, 4111]},.lucas {root := 12, primeFactors := [2, 3, 5, 137]}])
private theorem part27 (prev : WindowThrough 4294967296 1211653358092289) : WindowThrough 4294967296 1211657653059563 :=
  single_window_step p27 ⟨605826679046133,by decide⟩ (by decide) prev
private def data28 : List (ℕ × ℕ) := [(18055095,11),(18055152,7),(18055204,3),(18055260,11),(18055290,7),(18055348,3),(18055408,3),(18055468,3),(18055519,3)]
private theorem part28 (prev : WindowThrough 4294967296 1211657653059563) : WindowThrough 4294967296 1211689663987713 :=
  gridWindow_sound (e:=25) data28 1211657653059563 prev (by decide +kernel)
private theorem p29 : Nat.Prime 1211689663987681 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 5, 2113, 4799, 82981]},.lucas {root := 5, primeFactors := [2, 3, 11]},.lucas {root := 7, primeFactors := [2, 2399]},.lucas {root := 11, primeFactors := [2, 11, 109]},.lucas {root := 2, primeFactors := [2, 3, 5, 461]}])
private theorem part29 (prev : WindowThrough 4294967296 1211689663987713) : WindowThrough 4294967296 1211693958954977 :=
  single_window_step p29 ⟨605844831993840,by decide⟩ (by decide) prev
private def data30 : List (ℕ × ℕ) := [(18055594,3)]
private theorem part30 (prev : WindowThrough 4294967296 1211693958954977) : WindowThrough 4294967296 1211694697152513 :=
  gridWindow_sound (e:=25) data30 1211693958954977 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1211694697152487 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 107, 69902774729]},.lucas {root := 3, primeFactors := [2, 59, 12071, 12269]},.lucas {root := 11, primeFactors := [2, 5, 17, 71]},.lucas {root := 2, primeFactors := [2, 3067]},.lucas {root := 2, primeFactors := [2, 3, 7, 73]}])
private theorem part31 (prev : WindowThrough 4294967296 1211694697152513) : WindowThrough 4294967296 1211698992119783 :=
  single_window_step p31 ⟨605847348576243,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(18055710,7),(18055764,5),(18055795,3),(18055848,5),(18055909,3),(18055962,7),(18056017,3),(18056074,3),(18056128,3),(18056188,3),(18056245,3),(18056278,3),(18056335,3),(18056383,3),(18056439,5),(18056488,3),(18056542,3),(18056592,7),(18056650,3),(18056710,3),(18056772,11),(18056835,11),(18056893,3),(18056952,7),(18057007,3),(18057039,5),(18057102,11),(18057162,7),(18057208,3),(18057249,5),(18057304,3),(18057337,3),(18057390,7),(18057447,11),(18057493,3),(18057553,3),(18057612,11),(18057669,5),(18057720,13),(18057777,7)]
private theorem part32 (prev : WindowThrough 4294967296 1211698992119783) : WindowThrough 4294967296 1211841195802625 :=
  gridWindow_sound (e:=25) data32 1211698992119783 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1211841195802603 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 19, 643547, 16518119]},.lucas {root := 2, primeFactors := [2, 233, 1381]},.lucas {root := 2, primeFactors := [2, 3, 5, 23]},.lucas {root := 7, primeFactors := [2, 17, 485827]},.lucas {root := 2, primeFactors := [2, 3, 11, 17, 433]}])
private theorem part33 (prev : WindowThrough 4294967296 1211841195802625) : WindowThrough 4294967296 1211845490769899 :=
  single_window_step p33 ⟨605920597901301,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(18057904,3),(18057967,3),(18058014,5),(18058072,3),(18058132,3),(18058165,3),(18058204,3),(18058249,3),(18058284,5),(18058344,5),(18058399,3),(18058447,3),(18058503,5),(18058564,3),(18058624,3),(18058683,5),(18058734,5),(18058770,17),(18058830,13),(18058870,3),(18058930,3),(18058975,3),(18059017,3),(18059073,5),(18059134,3),(18059197,3),(18059260,3),(18059302,3),(18059353,3),(18059412,11),(18059475,11),(18059517,11),(18059560,3),(18059602,3),(18059647,3),(18059670,11),(18059724,5),(18059782,3),(18059842,3),(18059899,3),(18059962,3),(18060013,3),(18060064,3),(18060105,11)]
private theorem part34 (prev : WindowThrough 4294967296 1211845490769899) : WindowThrough 4294967296 1211997425238017 :=
  gridWindow_sound (e:=25) data34 1211845490769899 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1211997425238013 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 1433, 5297, 271549]},.lucas {root := 3, primeFactors := [2, 179]},.lucas {root := 3, primeFactors := [2, 331]},.lucas {root := 6, primeFactors := [2, 3, 19, 397]}])
private theorem part35 (prev : WindowThrough 4294967296 1211997425238017) : WindowThrough 4294967296 1212001720205309 :=
  single_window_step p35 ⟨605998712619006,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(18060232,3),(18060280,3),(18060307,3)]
private theorem part36 (prev : WindowThrough 4294967296 1212001720205309) : WindowThrough 4294967296 1212010981228545 :=
  gridWindow_sound (e:=25) data36 1212001720205309 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1212010981228501 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 14071, 57423589]},.lucas {root := 7, primeFactors := [2, 3, 5, 7, 67]},.lucas {root := 6, primeFactors := [2, 3, 131, 36529]},.lucas {root := 7, primeFactors := [2, 3, 761]}])
private theorem part37 (prev : WindowThrough 4294967296 1212010981228545) : WindowThrough 4294967296 1212015276195797 :=
  single_window_step p37 ⟨606005490614250,by decide⟩ (by decide) prev
private def data38 : List (ℕ × ℕ) := [(18060373,3)]
private theorem part38 (prev : WindowThrough 4294967296 1212015276195797) : WindowThrough 4294967296 1212015410413569 :=
  gridWindow_sound (e:=25) data38 1212015276195797 prev (by decide +kernel)
private theorem p39 : Nat.Prime 1212015410413537 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 39799, 317223059]},.lucas {root := 3, primeFactors := [2, 3, 11, 67]},.lucas {root := 2, primeFactors := [2, 59, 61, 44071]},.lucas {root := 3, primeFactors := [2, 3, 5, 13, 113]}])
private theorem part39 (prev : WindowThrough 4294967296 1212015410413569) : WindowThrough 4294967296 1212019705380833 :=
  single_window_step p39 ⟨606007705206768,by decide⟩ (by decide) prev
private def data40 : List (ℕ × ℕ) := [(18060492,13),(18060538,3),(18060589,3)]
private theorem part40 (prev : WindowThrough 4294967296 1212019705380833) : WindowThrough 4294967296 1212029905928193 :=
  gridWindow_sound (e:=25) data40 1212019705380833 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1212029905928143 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 7, 337, 443, 2393, 80777]},.lucas {root := 3, primeFactors := [2, 13, 23]},.lucas {root := 3, primeFactors := [2, 23, 439]}])
private theorem part41 (prev : WindowThrough 4294967296 1212029905928193) : WindowThrough 4294967296 1212034200895439 :=
  single_window_step p41 ⟨606014952964071,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(18060690,7),(18060717,7),(18060772,3),(18060834,5),(18060865,3),(18060913,3),(18060973,3),(18061009,3)]
private theorem part42 (prev : WindowThrough 4294967296 1212034200895439) : WindowThrough 4294967296 1212058091651073 :=
  gridWindow_sound (e:=25) data42 1212034200895439 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1212058091651047 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 151, 167, 8010853073]},.lucas {root := 3, primeFactors := [2, 1399, 357883]},.lucas {root := 13, primeFactors := [2, 3, 233]},.lucas {root := 2, primeFactors := [2, 3, 7, 8521]},.lucas {root := 13, primeFactors := [2, 3, 5, 71]}])
private theorem part43 (prev : WindowThrough 4294967296 1212058091651073) : WindowThrough 4294967296 1212062386618343 :=
  single_window_step p43 ⟨606029045825523,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(18061120,3),(18061164,5),(18061224,5),(18061284,5),(18061338,5),(18061393,3),(18061455,11),(18061513,3),(18061575,17),(18061627,3),(18061663,3),(18061723,3),(18061777,3),(18061840,3),(18061899,5),(18061957,3),(18062005,3),(18062064,5),(18062118,5),(18062158,3),(18062208,5),(18062263,3),(18062310,11),(18062344,3),(18062403,5),(18062425,3),(18062488,3),(18062550,17),(18062608,3),(18062670,7),(18062718,5),(18062764,3),(18062817,7),(18062863,3),(18062925,11),(18062967,23),(18063030,13),(18063088,3),(18063145,3),(18063202,3),(18063262,3),(18063324,5),(18063384,5),(18063433,3),(18063493,3),(18063538,3),(18063600,11),(18063649,3),(18063703,3),(18063765,11),(18063814,3),(18063877,3),(18063933,5),(18063972,7),(18064033,3),(18064080,11),(18064143,5),(18064182,7),(18064237,3),(18064258,3),(18064320,7),(18064377,11),(18064438,3),(18064489,3)]
private theorem part44 (prev : WindowThrough 4294967296 1212062386618343) : WindowThrough 4294967296 1212291630497793 :=
  gridWindow_sound (e:=25) data44 1212062386618343 prev (by decide +kernel)
private def data45 : List (ℕ × ℕ) := [(18064540,3),(18064593,5),(18064650,19),(18064710,13),(18064770,7),(18064827,7),(18064885,3),(18064927,3),(18064990,3),(18065029,3),(18065085,7),(18065148,5),(18065187,11),(18065250,11),(18065305,3),(18065334,5)]
private theorem part45 (prev : WindowThrough 4294967296 1212291630497793) : WindowThrough 4294967296 1212348337487873 :=
  gridWindow_sound (e:=25) data45 1212291630497793 prev (by decide +kernel)
private theorem p46 : Nat.Prime 1212348337487869 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 2267, 2383, 2671607]},.lucas {root := 2, primeFactors := [2, 11, 103]},.lucas {root := 5, primeFactors := [2, 3, 397]},.lucas {root := 5, primeFactors := [2, 7, 190829]},.lucas {root := 2, primeFactors := [2, 11, 4337]},.lucas {root := 3, primeFactors := [2, 271]}])
private theorem part46 (prev : WindowThrough 4294967296 1212348337487873) : WindowThrough 4294967296 1212352632455165 :=
  single_window_step p46 ⟨606174168743934,by decide⟩ (by decide) prev
private def data47 : List (ℕ × ℕ) := [(18065443,3),(18065499,5),(18065533,3),(18065589,5),(18065643,5),(18065704,3),(18065754,5),(18065800,3),(18065847,11),(18065890,3)]
private theorem part47 (prev : WindowThrough 4294967296 1212352632455165) : WindowThrough 4294967296 1212385650016257 :=
  gridWindow_sound (e:=25) data47 1212352632455165 prev (by decide +kernel)
private theorem p48 : Nat.Prime 1212385650016249 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 563, 3907, 2551733]},.lucas {root := 2, primeFactors := [2, 3, 7, 31]},.lucas {root := 2, primeFactors := [2, 637933]},.lucas {root := 2, primeFactors := [2, 3, 53161]},.lucas {root := 14, primeFactors := [2, 3, 5, 443]}])
private theorem part48 (prev : WindowThrough 4294967296 1212385650016257) : WindowThrough 4294967296 1212389944983545 :=
  single_window_step p48 ⟨606192825008124,by decide⟩ (by decide) prev
private def data49 : List (ℕ × ℕ) := [(18066015,19),(18066033,5),(18066085,3),(18066138,5),(18066198,5),(18066238,3),(18066289,3),(18066327,29),(18066388,3),(18066442,3),(18066495,13),(18066540,11),(18066600,11),(18066663,5),(18066709,3),(18066738,5),(18066777,7),(18066840,7),(18066903,5),(18066960,19),(18067023,5),(18067074,5),(18067122,7),(18067183,3),(18067219,3),(18067255,3),(18067294,3),(18067354,3),(18067380,11),(18067443,5),(18067503,5),(18067560,11),(18067620,7),(18067675,3),(18067720,3),(18067783,3),(18067833,5),(18067848,5)]
private theorem part49 (prev : WindowThrough 4294967296 1212389944983545) : WindowThrough 4294967296 1212517049171969 :=
  gridWindow_sound (e:=25) data49 1212389944983545 prev (by decide +kernel)
private theorem p50 : Nat.Prime 1212517049171957 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 19, 683, 6779, 16487]},.lucas {root := 2, primeFactors := [2, 3389]},.lucas {root := 3, primeFactors := [2, 7, 11]},.lucas {root := 5, primeFactors := [2, 8243]},.lucas {root := 2, primeFactors := [2, 13, 317]}])
private theorem part50 (prev : WindowThrough 4294967296 1212517049171969) : WindowThrough 4294967296 1212521344139253 :=
  single_window_step p50 ⟨606258524585978,by decide⟩ (by decide) prev
private def data51 : List (ℕ × ℕ) := [(18067954,3),(18067987,3),(18068049,5),(18068073,5),(18068119,3),(18068175,13),(18068229,5),(18068292,7),(18068329,3)]
private theorem part51 (prev : WindowThrough 4294967296 1212521344139253) : WindowThrough 4294967296 1212549328535553 :=
  gridWindow_sound (e:=25) data51 1212521344139253 prev (by decide +kernel)
private theorem p52 : Nat.Prime 1212549328535539 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 28870222107989]},.lucas {root := 2, primeFactors := [2, 7217555526997]},.lucas {root := 2, primeFactors := [2, 3, 223, 619, 4357259]},.lucas {root := 2, primeFactors := [2, 23, 94723]},.lucas {root := 2, primeFactors := [2, 3, 15787]},.lucas {root := 2, primeFactors := [2, 3, 877]}])
private theorem part52 (prev : WindowThrough 4294967296 1212549328535553) : WindowThrough 4294967296 1212553623502835 :=
  single_window_step p52 ⟨606274664267769,by decide⟩ (by decide) prev
private def data53 : List (ℕ × ℕ) := [(18068449,3),(18068500,3),(18068548,3),(18068605,3),(18068637,19)]
private theorem part53 (prev : WindowThrough 4294967296 1212553623502835) : WindowThrough 4294967296 1212569998065665 :=
  gridWindow_sound (e:=25) data53 1212553623502835 prev (by decide +kernel)
private theorem p54 : Nat.Prime 1212569998065653 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 29, 151, 673, 1931, 53269]},.lucas {root := 2, primeFactors := [2, 5, 193]},.lucas {root := 7, primeFactors := [2, 3, 23, 193]}])
private theorem part54 (prev : WindowThrough 4294967296 1212569998065665) : WindowThrough 4294967296 1212574293032949 :=
  single_window_step p54 ⟨606284999032826,by decide⟩ (by decide) prev
private def data55 : List (ℕ × ℕ) := [(18068733,5),(18068784,5),(18068842,3),(18068890,3)]
private theorem part55 (prev : WindowThrough 4294967296 1212574293032949) : WindowThrough 4294967296 1212586976608257 :=
  gridWindow_sound (e:=25) data55 1212574293032949 prev (by decide +kernel)
private theorem p56 : Nat.Prime 1212586976608243 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 10883, 18570047729]},.lucas {root := 2, primeFactors := [2, 5441]},.lucas {root := 3, primeFactors := [2, 5, 17]},.lucas {root := 3, primeFactors := [2, 71, 16346873]},.lucas {root := 3, primeFactors := [2, 397, 5147]},.lucas {root := 2, primeFactors := [2, 31, 83]}])
private theorem part56 (prev : WindowThrough 4294967296 1212586976608257) : WindowThrough 4294967296 1212591271575539 :=
  single_window_step p56 ⟨606293488304121,by decide⟩ (by decide) prev
private def data57 : List (ℕ × ℕ) := [(18068995,3),(18069037,3),(18069088,3),(18069127,3),(18069190,3),(18069243,5),(18069303,5),(18069342,7),(18069400,3),(18069433,3),(18069493,3),(18069544,3),(18069603,5),(18069645,13),(18069699,5),(18069744,5),(18069793,3)]
private theorem part57 (prev : WindowThrough 4294967296 1212591271575539) : WindowThrough 4294967296 1212647575912449 :=
  gridWindow_sound (e:=25) data57 1212591271575539 prev (by decide +kernel)
private theorem p58 : Nat.Prime 1212647575912363 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 17, 811, 4886437207]},.lucas {root := 5, primeFactors := [2, 3, 7, 1543, 75401]},.lucas {root := 5, primeFactors := [2, 3, 257]},.lucas {root := 3, primeFactors := [2, 5, 13, 29]}])
private theorem part58 (prev : WindowThrough 4294967296 1212647575912449) : WindowThrough 4294967296 1212651870879659 :=
  single_window_step p58 ⟨606323787956181,by decide⟩ (by decide) prev
private def data59 : List (ℕ × ℕ) := [(18069918,5),(18069979,3),(18070027,3),(18070090,3)]
private theorem part59 (prev : WindowThrough 4294967296 1212651870879659) : WindowThrough 4294967296 1212667507245057 :=
  gridWindow_sound (e:=25) data59 1212651870879659 prev (by decide +kernel)
private theorem p60 : Nat.Prime 1212667507245049 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 50527812801877]},.lucas {root := 2, primeFactors := [2, 3, 101, 353, 7417, 15923]},.lucas {root := 5, primeFactors := [2, 3, 103]},.lucas {root := 2, primeFactors := [2, 19, 419]}])
private theorem part60 (prev : WindowThrough 4294967296 1212667507245057) : WindowThrough 4294967296 1212671802212345 :=
  single_window_step p60 ⟨606333753622524,by decide⟩ (by decide) prev
private def data61 : List (ℕ × ℕ) := [(18070210,3),(18070252,3),(18070279,3),(18070320,13),(18070353,5),(18070398,5),(18070459,3),(18070515,7),(18070570,3),(18070612,3),(18070654,3),(18070683,5),(18070734,5),(18070797,7),(18070852,3),(18070908,5),(18070957,3),(18071019,5),(18071077,3),(18071113,3),(18071152,3),(18071209,3),(18071269,3),(18071332,3),(18071374,3),(18071398,3),(18071442,7),(18071493,5),(18071542,3),(18071575,3),(18071638,3),(18071683,3),(18071734,3),(18071773,3),(18071824,3),(18071850,11)]
private theorem part61 (prev : WindowThrough 4294967296 1212671802212345) : WindowThrough 4294967296 1212785618845697 :=
  gridWindow_sound (e:=25) data61 1212671802212345 prev (by decide +kernel)
private theorem p62 : Nat.Prime 1212785618845657 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 41, 1232505710209]},.lucas {root := 26, primeFactors := [2, 3, 1069883429]},.lucas {root := 2, primeFactors := [2, 29, 9223133]},.lucas {root := 2, primeFactors := [2, 19, 121357]},.lucas {root := 5, primeFactors := [2, 3, 3371]},.lucas {root := 2, primeFactors := [2, 5, 337]}])
private theorem part62 (prev : WindowThrough 4294967296 1212785618845697) : WindowThrough 4294967296 1212789913812953 :=
  single_window_step p62 ⟨606392809422828,by decide⟩ (by decide) prev
private def data63 : List (ℕ × ℕ) := [(18071974,3),(18072028,3),(18072072,7),(18072127,3)]
private theorem part63 (prev : WindowThrough 4294967296 1212789913812953) : WindowThrough 4294967296 1212804208001025 :=
  gridWindow_sound (e:=25) data63 1212789913812953 prev (by decide +kernel)
private theorem p64 : Nat.Prime 1212804208000967 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 7, 29, 67, 10427, 610847]},.lucas {root := 2, primeFactors := [2, 13, 401]},.lucas {root := 5, primeFactors := [2, 305423]},.lucas {root := 5, primeFactors := [2, 13, 17, 691]}])
private theorem part64 (prev : WindowThrough 4294967296 1212804208001025) : WindowThrough 4294967296 1212808502968263 :=
  single_window_step p64 ⟨606402104000483,by decide⟩ (by decide) prev
private def data65 : List (ℕ × ℕ) := [(18072249,5),(18072267,7),(18072328,3),(18072385,3),(18072427,3),(18072463,3),(18072508,3),(18072565,3),(18072613,3),(18072672,11),(18072727,3),(18072768,5),(18072820,3),(18072867,7)]
private theorem part65 (prev : WindowThrough 4294967296 1212808502968263) : WindowThrough 4294967296 1212853868560385 :=
  gridWindow_sound (e:=25) data65 1212808502968263 prev (by decide +kernel)
private theorem p66 : Nat.Prime 1212853868560343 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 606426934280171]},.lucas {root := 2, primeFactors := [2, 5, 60642693428017]},.lucas {root := 5, primeFactors := [2, 3, 7, 352819, 511549]},.lucas {root := 2, primeFactors := [2, 3, 17, 1153]},.lucas {root := 5, primeFactors := [2, 3]},.lucas {root := 2, primeFactors := [2, 3, 47, 907]}])
private theorem part66 (prev : WindowThrough 4294967296 1212853868560385) : WindowThrough 4294967296 1212858163527639 :=
  single_window_step p66 ⟨606426934280171,by decide⟩ (by decide) prev
private def data67 : List (ℕ × ℕ) := [(18072987,13),(18073048,3)]
private theorem part67 (prev : WindowThrough 4294967296 1212858163527639) : WindowThrough 4294967296 1212866015264769 :=
  gridWindow_sound (e:=25) data67 1212858163527639 prev (by decide +kernel)
private theorem p68 : Nat.Prime 1212866015264759 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 43, 1847, 7635675799]},.lucas {root := 5, primeFactors := [2, 13, 71]},.lucas {root := 6, primeFactors := [2, 3, 3323, 127657]},.lucas {root := 2, primeFactors := [2, 11, 151]},.lucas {root := 5, primeFactors := [2, 3, 197]}])
private theorem part68 (prev : WindowThrough 4294967296 1212866015264769) : WindowThrough 4294967296 1212870310232055 :=
  single_window_step p68 ⟨606433007632379,by decide⟩ (by decide) prev
private def data69 : List (ℕ × ℕ) := [(18073168,3),(18073222,3),(18073275,7),(18073300,3)]
private theorem part69 (prev : WindowThrough 4294967296 1212870310232055) : WindowThrough 4294967296 1212882926698497 :=
  gridWindow_sound (e:=25) data69 1212870310232055 prev (by decide +kernel)
private theorem p70 : Nat.Prime 1212882926698393 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 3071381, 16454093]},.lucas {root := 3, primeFactors := [2, 5, 13, 11813]},.lucas {root := 2, primeFactors := [2, 2953]},.lucas {root := 13, primeFactors := [2, 3, 41]},.lucas {root := 2, primeFactors := [2, 691, 5953]},.lucas {root := 7, primeFactors := [2, 3, 31]}])
private theorem part70 (prev : WindowThrough 4294967296 1212882926698497) : WindowThrough 4294967296 1212887221665689 :=
  single_window_step p70 ⟨606441463349196,by decide⟩ (by decide) prev
private def data71 : List (ℕ × ℕ) := [(18073408,3),(18073470,11),(18073533,5),(18073593,5)]
private theorem part71 (prev : WindowThrough 4294967296 1212887221665689) : WindowThrough 4294967296 1212902589595649 :=
  gridWindow_sound (e:=25) data71 1212887221665689 prev (by decide +kernel)
private theorem p72 : Nat.Prime 1212902589595637 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 31, 67, 145992126817]},.lucas {root := 5, primeFactors := [2, 3, 181, 311183]},.lucas {root := 5, primeFactors := [2, 19, 431]}])
private theorem part72 (prev : WindowThrough 4294967296 1212902589595649) : WindowThrough 4294967296 1212906884562933 :=
  single_window_step p72 ⟨606451294797818,by decide⟩ (by decide) prev
private def data73 : List (ℕ × ℕ) := [(18073717,3),(18073768,3),(18073819,3),(18073848,5),(18073905,7),(18073954,3),(18074017,3),(18074074,3),(18074125,3),(18074175,31)]
private theorem part73 (prev : WindowThrough 4294967296 1212906884562933) : WindowThrough 4294967296 1212941646954497 :=
  gridWindow_sound (e:=25) data73 1212906884562933 prev (by decide +kernel)
private theorem p74 : Nat.Prime 1212941646954491 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 821, 147739542869]},.lucas {root := 2, primeFactors := [2, 67, 551266951]},.lucas {root := 11, primeFactors := [2, 3, 5, 13, 19, 14879]},.lucas {root := 7, primeFactors := [2, 43, 173]}])
private theorem part74 (prev : WindowThrough 4294967296 1212941646954497) : WindowThrough 4294967296 1212945941921787 :=
  single_window_step p74 ⟨606470823477245,by decide⟩ (by decide) prev
private def data75 : List (ℕ × ℕ) := [(18074247,13)]
private theorem part75 (prev : WindowThrough 4294967296 1212945941921787) : WindowThrough 4294967296 1212946478792705 :=
  gridWindow_sound (e:=25) data75 1212945941921787 prev (by decide +kernel)
private theorem p76 : Nat.Prime 1212946478792579 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 1155457, 524877377]},.lucas {root := 5, primeFactors := [2, 3, 17, 59]},.lucas {root := 3, primeFactors := [2, 157, 52237]},.lucas {root := 6, primeFactors := [2, 3, 1451]},.lucas {root := 2, primeFactors := [2, 5, 29]}])
private theorem part76 (prev : WindowThrough 4294967296 1212946478792705) : WindowThrough 4294967296 1212950773759875 :=
  single_window_step p76 ⟨606473239396289,by decide⟩ (by decide) prev
private def data77 : List (ℕ × ℕ) := [(18074365,3),(18074427,11),(18074490,11),(18074548,3),(18074589,5),(18074647,3),(18074695,3),(18074757,7),(18074805,11),(18074868,5),(18074902,3),(18074958,5),(18075018,5),(18075078,5),(18075117,7)]
private theorem part77 (prev : WindowThrough 4294967296 1212950773759875) : WindowThrough 4294967296 1213004863504385 :=
  gridWindow_sound (e:=25) data77 1212950773759875 prev (by decide +kernel)
private theorem p78 : Nat.Prime 1213004863504271 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 5, 23, 5273934189149]},.lucas {root := 2, primeFactors := [2, 1318483547287]},.lucas {root := 3, primeFactors := [2, 3, 53, 4146174677]},.lucas {root := 2, primeFactors := [2, 7, 17, 503, 17317]},.lucas {root := 2, primeFactors := [2, 3, 13, 37]}])
private theorem part78 (prev : WindowThrough 4294967296 1213004863504385) : WindowThrough 4294967296 1213009158471567 :=
  single_window_step p78 ⟨606502431752135,by decide⟩ (by decide) prev
private def data79 : List (ℕ × ℕ) := [(18075243,5),(18075297,37),(18075345,7),(18075397,3),(18075460,3),(18075513,5),(18075574,3),(18075634,3),(18075675,11),(18075717,13),(18075763,3),(18075817,3),(18075843,5),(18075904,3),(18075952,3),(18076012,3),(18076072,3),(18076134,5),(18076167,7),(18076227,7),(18076272,7),(18076300,3),(18076348,3),(18076375,3),(18076432,3),(18076459,3),(18076513,3),(18076558,3),(18076615,3),(18076677,7),(18076729,3),(18076788,5),(18076848,5),(18076909,3),(18076965,7),(18077017,3),(18077070,7),(18077112,7),(18077170,3),(18077227,3),(18077259,5),(18077319,5),(18077377,3),(18077424,5),(18077445,7),(18077503,3),(18077539,3)]
private theorem part79 (prev : WindowThrough 4294967296 1213009158471567) : WindowThrough 4294967296 1213167401172993 :=
  gridWindow_sound (e:=25) data79 1213009158471567 prev (by decide +kernel)
private theorem p80 : Nat.Prime 1213167401172989 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 43, 7053298844029]},.lucas {root := 17, primeFactors := [2, 3, 487, 1206929987]},.lucas {root := 2, primeFactors := [2, 131, 251, 18353]},.lucas {root := 3, primeFactors := [2, 31, 37]}])
private theorem part80 (prev : WindowThrough 4294967296 1213167401172993) : WindowThrough 4294967296 1213171696140285 :=
  single_window_step p80 ⟨606583700586494,by decide⟩ (by decide) prev
private def data81 : List (ℕ × ℕ) := [(18077658,5),(18077710,3),(18077773,3),(18077823,5),(18077874,5),(18077902,3),(18077943,5)]
private theorem part81 (prev : WindowThrough 4294967296 1213171696140285) : WindowThrough 4294967296 1213194513154049 :=
  gridWindow_sound (e:=25) data81 1213171696140285 prev (by decide +kernel)
private theorem p82 : Nat.Prime 1213194513153971 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 26641, 4553862517]},.lucas {root := 7, primeFactors := [2, 3, 5, 37]},.lucas {root := 5, primeFactors := [2, 3, 7, 1399, 12917]},.lucas {root := 13, primeFactors := [2, 3, 233]},.lucas {root := 2, primeFactors := [2, 3229]},.lucas {root := 6, primeFactors := [2, 3, 269]}])
private theorem part82 (prev : WindowThrough 4294967296 1213194513154049) : WindowThrough 4294967296 1213198808121267 :=
  single_window_step p82 ⟨606597256576985,by decide⟩ (by decide) prev
private def data83 : List (ℕ × ℕ) := [(18078070,3),(18078133,3),(18078172,3),(18078225,7),(18078288,5),(18078337,3),(18078372,7),(18078412,3),(18078469,3),(18078522,37),(18078549,5),(18078612,11),(18078669,5),(18078717,11),(18078742,3),(18078795,17),(18078823,3),(18078868,3),(18078927,13),(18078988,3),(18079044,5),(18079057,3),(18079119,5),(18079180,3)]
private theorem part83 (prev : WindowThrough 4294967296 1213198808121267) : WindowThrough 4294967296 1213277526818817 :=
  gridWindow_sound (e:=25) data83 1213198808121267 prev (by decide +kernel)
private theorem p84 : Nat.Prime 1213277526818813 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 13, 4001, 833086733]},.lucas {root := 3, primeFactors := [2, 5]},.lucas {root := 2, primeFactors := [2, 349, 596767]},.lucas {root := 3, primeFactors := [2, 3, 79, 1259]},.lucas {root := 2, primeFactors := [2, 17, 37]}])
private theorem part84 (prev : WindowThrough 4294967296 1213277526818817) : WindowThrough 4294967296 1213281821786109 :=
  single_window_step p84 ⟨606638763409406,by decide⟩ (by decide) prev
private def data85 : List (ℕ × ℕ) := [(18079284,5)]
private theorem part85 (prev : WindowThrough 4294967296 1213281821786109) : WindowThrough 4294967296 1213284506140673 :=
  gridWindow_sound (e:=25) data85 1213281821786109 prev (by decide +kernel)
private theorem p86 : Nat.Prime 1213284506140643 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 46664788697717]},.lucas {root := 2, primeFactors := [2, 7, 67, 83, 42813461]},.lucas {root := 2, primeFactors := [2, 5, 19, 61, 1847]},.lucas {root := 5, primeFactors := [2, 13, 71]}])
private theorem part86 (prev : WindowThrough 4294967296 1213284506140673) : WindowThrough 4294967296 1213288801107939 :=
  single_window_step p86 ⟨606642253070321,by decide⟩ (by decide) prev
private def data87 : List (ℕ × ℕ) := [(18079404,5),(18079455,19),(18079498,3),(18079557,11),(18079615,3),(18079645,3)]
private theorem part87 (prev : WindowThrough 4294967296 1213288801107939) : WindowThrough 4294967296 1213308732440577 :=
  gridWindow_sound (e:=25) data87 1213288801107939 prev (by decide +kernel)
private theorem p88 : Nat.Prime 1213308732440569 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 50554530518357]},.lucas {root := 2, primeFactors := [2, 19, 41, 4813, 3370907]},.lucas {root := 2, primeFactors := [2, 3, 401]},.lucas {root := 2, primeFactors := [2, 7, 11, 53, 59]}])
private theorem part88 (prev : WindowThrough 4294967296 1213308732440577) : WindowThrough 4294967296 1213313027407865 :=
  single_window_step p88 ⟨606654366220284,by decide⟩ (by decide) prev
private def data89 : List (ℕ × ℕ) := [(18079765,3),(18079828,3),(18079879,3),(18079924,3),(18079972,3),(18079999,3),(18080040,19),(18080094,5),(18080154,5),(18080215,3),(18080272,3),(18080328,5),(18080352,7),(18080412,17),(18080443,3),(18080502,13),(18080560,3),(18080604,5),(18080665,3),(18080727,11),(18080785,3),(18080818,3),(18080868,5),(18080929,3),(18080989,3),(18081052,3),(18081099,5),(18081160,3),(18081213,5),(18081252,11),(18081315,13),(18081370,3),(18081420,11),(18081475,3),(18081538,3),(18081592,3),(18081648,5),(18081709,3),(18081760,3),(18081823,3),(18081868,3),(18081930,13),(18081970,3),(18082024,3),(18082084,3),(18082144,3),(18082182,11),(18082228,3),(18082260,13),(18082320,7),(18082350,17)]
private theorem part89 (prev : WindowThrough 4294967296 1213313027407865) : WindowThrough 4294967296 1213490261917697 :=
  gridWindow_sound (e:=25) data89 1213313027407865 prev (by decide +kernel)
private theorem p90 : Nat.Prime 1213490261917657 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 29, 193724499029]},.lucas {root := 2, primeFactors := [2, 31, 1562294347]},.lucas {root := 2, primeFactors := [2, 3, 260382391]},.lucas {root := 19, primeFactors := [2, 3, 5, 41, 211693]},.lucas {root := 2, primeFactors := [2, 3, 13, 23, 59]}])
private theorem part90 (prev : WindowThrough 4294967296 1213490261917697) : WindowThrough 4294967296 1213494556884953 :=
  single_window_step p90 ⟨606745130958828,by decide⟩ (by decide) prev
private def data91 : List (ℕ × ℕ) := [(18082464,5),(18082494,5),(18082542,11),(18082605,11)]
private theorem part91 (prev : WindowThrough 4294967296 1213494556884953) : WindowThrough 4294967296 1213507374678017 :=
  gridWindow_sound (e:=25) data91 1213494556884953 prev (by decide +kernel)
private theorem p92 : Nat.Prime 1213507374677989 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 13, 17, 109, 4133, 1015727]},.lucas {root := 2, primeFactors := [2, 1033]},.lucas {root := 5, primeFactors := [2, 3, 43]},.lucas {root := 5, primeFactors := [2, 23, 71, 311]}])
private theorem part92 (prev : WindowThrough 4294967296 1213507374678017) : WindowThrough 4294967296 1213511669645285 :=
  single_window_step p92 ⟨606753687338994,by decide⟩ (by decide) prev
private def data93 : List (ℕ × ℕ) := [(18082732,3),(18082789,3),(18082852,3),(18082908,5),(18082969,3),(18083008,3),(18083052,7),(18083092,3),(18083155,3),(18083164,3),(18083220,7),(18083260,3),(18083317,3)]
private theorem part93 (prev : WindowThrough 4294967296 1213511669645285) : WindowThrough 4294967296 1213555156189185 :=
  gridWindow_sound (e:=25) data93 1213511669645285 prev (by decide +kernel)
private theorem p94 : Nat.Prime 1213555156189171 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 47, 907, 5507, 172313]},.lucas {root := 2, primeFactors := [2, 2753]},.lucas {root := 3, primeFactors := [2, 43]},.lucas {root := 3, primeFactors := [2, 7, 17, 181]}])
private theorem part94 (prev : WindowThrough 4294967296 1213555156189185) : WindowThrough 4294967296 1213559451156467 :=
  single_window_step p94 ⟨606777578094585,by decide⟩ (by decide) prev
private theorem p95 : Nat.Prime 1213559451156449 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 11, 3447612077149]},.lucas {root := 2, primeFactors := [2, 3, 95767002143]},.lucas {root := 5, primeFactors := [2, 7, 149, 45909397]},.lucas {root := 2, primeFactors := [2, 3, 13, 19, 1721]},.lucas {root := 3, primeFactors := [2, 5, 43]}])
private theorem part95 (prev : WindowThrough 4294967296 1213559451156467) : WindowThrough 4294967296 1213563746123745 :=
  single_window_step p95 ⟨606779725578224,by decide⟩ (by decide) prev
private def data96 : List (ℕ × ℕ) := [(18083487,17),(18083547,13),(18083605,3)]
private theorem part96 (prev : WindowThrough 4294967296 1213563746123745) : WindowThrough 4294967296 1213574483542017 :=
  gridWindow_sound (e:=25) data96 1213563746123745 prev (by decide +kernel)
private theorem p97 : Nat.Prime 1213574483541977 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 1031, 106019, 1387823]},.lucas {root := 14, primeFactors := [2, 5, 103]},.lucas {root := 2, primeFactors := [2, 11, 61, 79]},.lucas {root := 5, primeFactors := [2, 103, 6737]},.lucas {root := 3, primeFactors := [2, 421]}])
private theorem part97 (prev : WindowThrough 4294967296 1213574483542017) : WindowThrough 4294967296 1213578778509273 :=
  single_window_step p97 ⟨606787241770988,by decide⟩ (by decide) prev
private def data98 : List (ℕ × ℕ) := [(18083719,3),(18083779,3),(18083842,3),(18083869,3),(18083908,3),(18083950,3),(18084010,3),(18084073,3),(18084124,3),(18084187,3),(18084234,5),(18084265,3)]
private theorem part98 (prev : WindowThrough 4294967296 1213578778509273) : WindowThrough 4294967296 1213618775392257 :=
  gridWindow_sound (e:=25) data98 1213578778509273 prev (by decide +kernel)
private theorem p99 : Nat.Prime 1213618775392213 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 1117, 12934505429]},.lucas {root := 2, primeFactors := [2, 3, 31]},.lucas {root := 3, primeFactors := [2, 13, 367, 677767]},.lucas {root := 3, primeFactors := [2, 3, 37, 43, 71]}])
private theorem part99 (prev : WindowThrough 4294967296 1213618775392257) : WindowThrough 4294967296 1213623070359509 :=
  single_window_step p99 ⟨606809387696106,by decide⟩ (by decide) prev
private def data100 : List (ℕ × ℕ) := [(18084363,5)]
private theorem part100 (prev : WindowThrough 4294967296 1213623070359509) : WindowThrough 4294967296 1213625352060929 :=
  gridWindow_sound (e:=25) data100 1213623070359509 prev (by decide +kernel)
private theorem p101 : Nat.Prime 1213625352060917 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 317, 957117785537]},.lucas {root := 3, primeFactors := [2, 11, 17, 43, 317, 5867]},.lucas {root := 5, primeFactors := [2, 7, 419]}])
private theorem part101 (prev : WindowThrough 4294967296 1213625352060929) : WindowThrough 4294967296 1213629647028213 :=
  single_window_step p101 ⟨606812676030458,by decide⟩ (by decide) prev
private theorem p102 : Nat.Prime 1213629647028181 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 20227160783803]},.lucas {root := 2, primeFactors := [2, 3, 7, 31, 599, 25935649]},.lucas {root := 17, primeFactors := [2, 3, 270163]},.lucas {root := 2, primeFactors := [2, 3, 5003]},.lucas {root := 2, primeFactors := [2, 41, 61]}])
private theorem part102 (prev : WindowThrough 4294967296 1213629647028213) : WindowThrough 4294967296 1213633941995477 :=
  single_window_step p102 ⟨606814823514090,by decide⟩ (by decide) prev
private def data103 : List (ℕ × ℕ) := [(18084543,5),(18084594,5),(18084649,3),(18084705,11),(18084730,3),(18084777,7),(18084828,5),(18084868,3),(18084928,3),(18084982,3),(18085039,3)]
private theorem part103 (prev : WindowThrough 4294967296 1213633941995477) : WindowThrough 4294967296 1213670717652993 :=
  gridWindow_sound (e:=25) data103 1213633941995477 prev (by decide +kernel)
private theorem p104 : Nat.Prime 1213670717652989 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 139, 164309, 1897871]},.lucas {root := 2, primeFactors := [2, 41077]},.lucas {root := 2, primeFactors := [2, 3, 7, 163]},.lucas {root := 23, primeFactors := [2, 5, 13, 1123]},.lucas {root := 2, primeFactors := [2, 3, 11, 17]}])
private theorem part104 (prev : WindowThrough 4294967296 1213670717652993) : WindowThrough 4294967296 1213675012620285 :=
  single_window_step p104 ⟨606835358826494,by decide⟩ (by decide) prev
private def data105 : List (ℕ × ℕ) := [(18085158,5),(18085207,3),(18085243,3),(18085299,5)]
private theorem part105 (prev : WindowThrough 4294967296 1213675012620285) : WindowThrough 4294967296 1213688165957633 :=
  gridWindow_sound (e:=25) data105 1213675012620285 prev (by decide +kernel)
private theorem p106 : Nat.Prime 1213688165957629 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 101140680496469]},.lucas {root := 2, primeFactors := [2, 29, 871902418073]},.lucas {root := 3, primeFactors := [2, 7, 1787, 8712751]},.lucas {root := 2, primeFactors := [2, 19, 47]},.lucas {root := 3, primeFactors := [2, 3, 5, 11617]},.lucas {root := 10, primeFactors := [2, 3, 11]}])
private theorem part106 (prev : WindowThrough 4294967296 1213688165957633) : WindowThrough 4294967296 1213692460924925 :=
  single_window_step p106 ⟨606844082978814,by decide⟩ (by decide) prev
private def data107 : List (ℕ × ℕ) := [(18085377,11)]
private theorem part107 (prev : WindowThrough 4294967296 1213692460924925) : WindowThrough 4294967296 1213693400449025 :=
  gridWindow_sound (e:=25) data107 1213692460924925 prev (by decide +kernel)
private theorem p108 : Nat.Prime 1213693400448943 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 31, 932176190821]},.lucas {root := 10, primeFactors := [2, 3, 5, 7, 19, 29, 138899]},.lucas {root := 2, primeFactors := [2, 37, 1877]},.lucas {root := 2, primeFactors := [2, 7, 67]}])
private theorem part108 (prev : WindowThrough 4294967296 1213693400449025) : WindowThrough 4294967296 1213697695416239 :=
  single_window_step p108 ⟨606846700224471,by decide⟩ (by decide) prev
private def data109 : List (ℕ × ℕ) := [(18085474,3),(18085528,3),(18085588,3),(18085647,11),(18085708,3),(18085768,3),(18085825,3),(18085857,13)]
private theorem part109 (prev : WindowThrough 4294967296 1213697695416239) : WindowThrough 4294967296 1213725612703745 :=
  gridWindow_sound (e:=25) data109 1213697695416239 prev (by decide +kernel)
private theorem p110 : Nat.Prime 1213725612703741 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 19, 1823, 584021717]},.lucas {root := 5, primeFactors := [2, 911]},.lucas {root := 2, primeFactors := [2, 146005429]},.lucas {root := 6, primeFactors := [2, 3, 41, 167, 1777]},.lucas {root := 5, primeFactors := [2, 3, 37]}])
private theorem part110 (prev : WindowThrough 4294967296 1213725612703745) : WindowThrough 4294967296 1213729907671037 :=
  single_window_step p110 ⟨606862806351870,by decide⟩ (by decide) prev
private def data111 : List (ℕ × ℕ) := [(18085978,3),(18086025,11),(18086088,5),(18086137,3),(18086172,11)]
private theorem part111 (prev : WindowThrough 4294967296 1213729907671037) : WindowThrough 4294967296 1213746751995905 :=
  gridWindow_sound (e:=25) data111 1213729907671037 prev (by decide +kernel)
private theorem p112 : Nat.Prime 1213746751995863 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 7, 257, 337339286269]},.lucas {root := 2, primeFactors := [2, 3, 7213, 3897353]},.lucas {root := 5, primeFactors := [2, 3, 601]},.lucas {root := 3, primeFactors := [2, 17, 28657]},.lucas {root := 5, primeFactors := [2, 3, 199]}])
private theorem part112 (prev : WindowThrough 4294967296 1213746751995905) : WindowThrough 4294967296 1213751046963159 :=
  single_window_step p112 ⟨606873375997931,by decide⟩ (by decide) prev
private def data113 : List (ℕ × ℕ) := [(18086263,3),(18086323,3),(18086385,13),(18086424,5),(18086473,3),(18086524,3),(18086587,3),(18086607,17),(18086670,11),(18086733,5),(18086788,3)]
private theorem part113 (prev : WindowThrough 4294967296 1213751046963159) : WindowThrough 4294967296 1213788091056129 :=
  gridWindow_sound (e:=25) data113 1213751046963159 prev (by decide +kernel)
private theorem p114 : Nat.Prime 1213788091056103 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 199, 2143, 11897, 13291]},.lucas {root := 3, primeFactors := [2, 3, 7, 17]},.lucas {root := 3, primeFactors := [2, 1487]},.lucas {root := 5, primeFactors := [2, 743]},.lucas {root := 2, primeFactors := [2, 3, 5, 443]}])
private theorem part114 (prev : WindowThrough 4294967296 1213788091056129) : WindowThrough 4294967296 1213792386023399 :=
  single_window_step p114 ⟨606894045528051,by decide⟩ (by decide) prev
private def data115 : List (ℕ × ℕ) := [(18086905,3),(18086952,19),(18087010,3),(18087073,3),(18087132,11),(18087184,3),(18087220,3),(18087252,7),(18087297,7),(18087357,7),(18087408,5),(18087433,3),(18087495,11),(18087558,5),(18087595,3)]
private theorem part115 (prev : WindowThrough 4294967296 1213792386023399) : WindowThrough 4294967296 1213842247909377 :=
  gridWindow_sound (e:=25) data115 1213792386023399 prev (by decide +kernel)
private theorem p116 : Nat.Prime 1213842247909321 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 5, 38113, 265404247]},.lucas {root := 7, primeFactors := [2, 3, 397]},.lucas {root := 3, primeFactors := [2, 3, 44234041]},.lucas {root := 31, primeFactors := [2, 3, 5, 211, 1747]},.lucas {root := 2, primeFactors := [2, 3, 97]}])
private theorem part116 (prev : WindowThrough 4294967296 1213842247909377) : WindowThrough 4294967296 1213846542876617 :=
  single_window_step p116 ⟨606921123954660,by decide⟩ (by decide) prev
private def data117 : List (ℕ × ℕ) := [(18087720,11),(18087765,7),(18087825,11),(18087883,3),(18087937,3),(18087979,3),(18088039,3),(18088083,5),(18088113,5),(18088168,3),(18088227,7),(18088284,5),(18088332,7),(18088353,5),(18088399,3),(18088440,17),(18088470,7),(18088533,5),(18088573,3),(18088618,3),(18088675,3),(18088722,7),(18088779,5),(18088792,3)]
private theorem part117 (prev : WindowThrough 4294967296 1213846542876617) : WindowThrough 4294967296 1213922577219585 :=
  gridWindow_sound (e:=25) data117 1213846542876617 prev (by decide +kernel)
private theorem p118 : Nat.Prime 1213922577219563 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 148933, 83171393]},.lucas {root := 6, primeFactors := [2, 3, 7, 197]},.lucas {root := 3, primeFactors := [2, 1299553]},.lucas {root := 7, primeFactors := [2, 3, 13537]},.lucas {root := 7, primeFactors := [2, 3, 47]}])
private theorem part118 (prev : WindowThrough 4294967296 1213922577219585) : WindowThrough 4294967296 1213926872186859 :=
  single_window_step p118 ⟨606961288609781,by decide⟩ (by decide) prev
private def data119 : List (ℕ × ℕ) := [(18088917,17),(18088977,7),(18089005,3),(18089068,3),(18089124,5),(18089182,3),(18089232,13),(18089278,3),(18089338,3),(18089400,23),(18089443,3)]
private theorem part119 (prev : WindowThrough 4294967296 1213926872186859) : WindowThrough 4294967296 1213966265090049 :=
  gridWindow_sound (e:=25) data119 1213926872186859 prev (by decide +kernel)
private theorem p120 : Nat.Prime 1213966265090017 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 113, 111906919717]},.lucas {root := 5, primeFactors := [2, 3, 31, 9281, 32413]},.lucas {root := 3, primeFactors := [2, 5, 29]},.lucas {root := 5, primeFactors := [2, 3, 37, 73]}])
private theorem part120 (prev : WindowThrough 4294967296 1213966265090049) : WindowThrough 4294967296 1213970560057313 :=
  single_window_step p120 ⟨606983132545008,by decide⟩ (by decide) prev
private def data121 : List (ℕ × ℕ) := [(18089553,5),(18089575,3),(18089628,5),(18089673,5),(18089710,3),(18089764,3),(18089820,11),(18089842,3),(18089905,3),(18089953,3),(18090013,3),(18090040,3),(18090099,5),(18090145,3),(18090204,5),(18090255,7),(18090300,7),(18090363,5),(18090417,19),(18090454,3),(18090514,3),(18090549,5),(18090604,3),(18090652,3),(18090702,11),(18090754,3),(18090810,7)]
private theorem part121 (prev : WindowThrough 4294967296 1213970560057313) : WindowThrough 4294967296 1214058002907137 :=
  gridWindow_sound (e:=25) data121 1213970560057313 prev (by decide +kernel)
private theorem p122 : Nat.Prime 1214058002907119 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 4013, 151265637043]},.lucas {root := 2, primeFactors := [2, 17, 59]},.lucas {root := 3, primeFactors := [2, 3, 13, 19, 109, 757, 1237]},.lucas {root := 2, primeFactors := [2, 3, 103]}])
private theorem part122 (prev : WindowThrough 4294967296 1214058002907137) : WindowThrough 4294967296 1214062297874415 :=
  single_window_step p122 ⟨607029001453559,by decide⟩ (by decide) prev
private def data123 : List (ℕ × ℕ) := [(18090918,5),(18090970,3),(18091033,3),(18091087,3),(18091122,11),(18091179,5)]
private theorem part123 (prev : WindowThrough 4294967296 1214062297874415) : WindowThrough 4294967296 1214082766077953 :=
  gridWindow_sound (e:=25) data123 1214062297874415 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1210578743853057) : WindowThrough 4294967296 1214082766077953 := part123 (part122 (part121 (part120 (part119 (part118 (part117 (part116 (part115 (part114 (part113 (part112 (part111 (part110 (part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors057
