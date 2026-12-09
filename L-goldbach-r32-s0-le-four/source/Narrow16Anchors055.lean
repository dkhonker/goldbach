import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors055
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(17934903,5),(17934954,5),(17934997,3)]
private theorem part0 (prev : WindowThrough 4294967296 1203591905804289) : WindowThrough 4294967296 1203601569480705 :=
  gridWindow_sound (e:=25) data0 1203591905804289 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1203601569480679 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 71, 2825355796903]},.lucas {root := 3, primeFactors := [2, 3, 67, 953, 1051, 2339]},.lucas {root := 7, primeFactors := [2, 3, 5, 7]},.lucas {root := 2, primeFactors := [2, 7, 167]}])
private theorem part1 (prev : WindowThrough 4294967296 1203601569480705) : WindowThrough 4294967296 1203605864447975 :=
  single_window_step p1 ⟨601800784740339,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(17935105,3),(17935164,5),(17935227,11),(17935263,5),(17935320,7),(17935372,3),(17935389,5),(17935438,3),(17935488,5),(17935537,3),(17935578,5),(17935612,3),(17935675,3),(17935729,3),(17935780,3),(17935828,3),(17935857,11),(17935897,3),(17935954,3),(17936004,5),(17936065,3),(17936118,5),(17936172,11),(17936190,11)]
private theorem part2 (prev : WindowThrough 4294967296 1203605864447975) : WindowThrough 4294967296 1203681630355457 :=
  gridWindow_sound (e:=25) data2 1203605864447975 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1203681630355453 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 61, 73, 1171, 1453, 1471]},.lucas {root := 2, primeFactors := [2, 3, 5, 13]},.lucas {root := 2, primeFactors := [2, 3, 11]},.lucas {root := 6, primeFactors := [2, 3, 5, 7]}])
private theorem part3 (prev : WindowThrough 4294967296 1203681630355457) : WindowThrough 4294967296 1203685925322749 :=
  single_window_step p3 ⟨601840815177726,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(17936277,13),(17936338,3),(17936388,5),(17936442,17),(17936503,3),(17936559,5),(17936593,3),(17936647,3),(17936709,5),(17936764,3),(17936809,3),(17936862,13),(17936904,5),(17936965,3),(17937007,3),(17937069,5),(17937108,5),(17937160,3),(17937210,7),(17937238,3),(17937300,7),(17937363,5),(17937423,5),(17937478,3),(17937525,7),(17937570,11),(17937628,3),(17937688,3),(17937705,11)]
private theorem part4 (prev : WindowThrough 4294967296 1203685925322749) : WindowThrough 4294967296 1203783300284417 :=
  gridWindow_sound (e:=25) data4 1203685925322749 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1203783300284387 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19563391, 30766223]},.lucas {root := 7, primeFactors := [2, 3, 5, 7, 11, 941]},.lucas {root := 5, primeFactors := [2, 15383111]},.lucas {root := 7, primeFactors := [2, 5, 1538311]},.lucas {root := 3, primeFactors := [2, 3, 5, 47, 1091]},.lucas {root := 2, primeFactors := [2, 5, 109]}])
private theorem part5 (prev : WindowThrough 4294967296 1203783300284417) : WindowThrough 4294967296 1203787595251683 :=
  single_window_step p5 ⟨601891650142193,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(17937817,3),(17937874,3),(17937930,7),(17937990,13),(17938045,3),(17938084,3),(17938122,17),(17938182,7),(17938237,3),(17938293,5),(17938330,3),(17938393,3),(17938452,17),(17938512,7),(17938572,7),(17938635,7),(17938687,3),(17938747,3),(17938788,5),(17938827,7),(17938882,3)]
private theorem part6 (prev : WindowThrough 4294967296 1203787595251683) : WindowThrough 4294967296 1203862287417345 :=
  gridWindow_sound (e:=25) data6 1203787595251683 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1203862287417329 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 7, 11, 21863, 44694733]},.lucas {root := 5, primeFactors := [2, 17, 643]},.lucas {root := 6, primeFactors := [2, 3, 89, 41849]},.lucas {root := 3, primeFactors := [2, 5231]},.lucas {root := 7, primeFactors := [2, 5, 523]}])
private theorem part7 (prev : WindowThrough 4294967296 1203862287417345) : WindowThrough 4294967296 1203866582384625 :=
  single_window_step p7 ⟨601931143708664,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(17939008,3),(17939053,3),(17939109,5),(17939167,3),(17939230,3),(17939233,3)]
private theorem part8 (prev : WindowThrough 4294967296 1203866582384625) : WindowThrough 4294967296 1203885842628609 :=
  gridWindow_sound (e:=25) data8 1203866582384625 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1203885842628559 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 577, 347742877709]},.lucas {root := 2, primeFactors := [2, 86935719427]},.lucas {root := 3, primeFactors := [2, 3, 31, 47, 131, 75913]},.lucas {root := 5, primeFactors := [2, 3, 3163]},.lucas {root := 3, primeFactors := [2, 3, 17, 31]}])
private theorem part9 (prev : WindowThrough 4294967296 1203885842628609) : WindowThrough 4294967296 1203890137595855 :=
  single_window_step p9 ⟨601942921314279,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(17939358,5),(17939415,7),(17939469,5),(17939503,3),(17939559,5),(17939589,5),(17939634,5),(17939695,3),(17939727,7),(17939790,7),(17939844,5),(17939905,3),(17939949,5),(17940009,5),(17940064,3),(17940124,3),(17940187,3),(17940199,3),(17940262,3),(17940300,13),(17940358,3),(17940409,3),(17940472,3),(17940525,7),(17940579,5),(17940633,5),(17940684,5),(17940735,7),(17940793,3),(17940855,13),(17940880,3)]
private theorem part10 (prev : WindowThrough 4294967296 1203890137595855) : WindowThrough 4294967296 1203996370927617 :=
  gridWindow_sound (e:=25) data10 1203890137595855 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1203996370927613 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 2141, 9257, 15187219]},.lucas {root := 2, primeFactors := [2, 5, 107]},.lucas {root := 3, primeFactors := [2, 13, 89]},.lucas {root := 2, primeFactors := [2, 3, 2531203]},.lucas {root := 2, primeFactors := [2, 3, 73, 5779]},.lucas {root := 2, primeFactors := [2, 3, 107]}])
private theorem part11 (prev : WindowThrough 4294967296 1203996370927617) : WindowThrough 4294967296 1204000665894909 :=
  single_window_step p11 ⟨601998185463806,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(17941000,3),(17941063,3),(17941098,5)]
private theorem part12 (prev : WindowThrough 4294967296 1204000665894909) : WindowThrough 4294967296 1204011000659969 :=
  gridWindow_sound (e:=25) data12 1204000665894909 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1204011000659963 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 67, 816832429213]},.lucas {root := 6, primeFactors := [2, 3, 23, 431, 6866677]},.lucas {root := 15, primeFactors := [2, 3, 19, 10039]},.lucas {root := 3, primeFactors := [2, 3, 7, 239]}])
private theorem part13 (prev : WindowThrough 4294967296 1204011000659969) : WindowThrough 4294967296 1204015295627259 :=
  single_window_step p13 ⟨602005500329981,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(17941224,5),(17941279,3),(17941332,7),(17941393,3),(17941444,3),(17941494,5),(17941548,5),(17941609,3),(17941662,7),(17941717,3),(17941764,5),(17941822,3),(17941882,3),(17941939,3),(17942002,3),(17942043,5),(17942100,7),(17942143,3),(17942184,5),(17942245,3),(17942308,3),(17942368,3),(17942430,17),(17942455,3),(17942514,5),(17942562,7),(17942602,3),(17942635,3),(17942698,3),(17942749,3),(17942803,3),(17942844,5),(17942869,3),(17942932,3),(17942989,3),(17943048,5),(17943103,3),(17943144,5)]
private theorem part14 (prev : WindowThrough 4294967296 1204015295627259) : WindowThrough 4294967296 1204148305395713 :=
  gridWindow_sound (e:=25) data14 1204015295627259 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1204148305395703 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 31, 4493, 160098811]},.lucas {root := 2, primeFactors := [2, 1123]},.lucas {root := 2, primeFactors := [2, 3, 11, 17]},.lucas {root := 2, primeFactors := [2, 3, 5, 139, 38393]},.lucas {root := 3, primeFactors := [2, 4799]},.lucas {root := 7, primeFactors := [2, 2399]},.lucas {root := 11, primeFactors := [2, 11, 109]}])
private theorem part15 (prev : WindowThrough 4294967296 1204148305395713) : WindowThrough 4294967296 1204152600362999 :=
  single_window_step p15 ⟨602074152697851,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(17943262,3),(17943312,11),(17943367,3),(17943418,3),(17943475,3),(17943519,5),(17943568,3),(17943622,3),(17943645,11),(17943687,11)]
private theorem part16 (prev : WindowThrough 4294967296 1204152600362999) : WindowThrough 4294967296 1204184745508865 :=
  gridWindow_sound (e:=25) data16 1204152600362999 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1204184745508777 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 53, 229, 1877, 2202451]},.lucas {root := 2, primeFactors := [2, 7, 67]},.lucas {root := 3, primeFactors := [2, 3, 5, 14683]},.lucas {root := 3, primeFactors := [2, 3, 2447]},.lucas {root := 5, primeFactors := [2, 1223]},.lucas {root := 5, primeFactors := [2, 13, 47]}])
private theorem part17 (prev : WindowThrough 4294967296 1204184745508865) : WindowThrough 4294967296 1204189040476073 :=
  single_window_step p17 ⟨602092372754388,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(17943780,7),(17943835,3),(17943894,5),(17943940,3)]
private theorem part18 (prev : WindowThrough 4294967296 1204189040476073) : WindowThrough 4294967296 1204201724051457 :=
  gridWindow_sound (e:=25) data18 1204189040476073 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1204201724051437 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 11, 29, 109, 1031, 2799253]},.lucas {root := 14, primeFactors := [2, 5, 103]},.lucas {root := 2, primeFactors := [2, 3, 25919]},.lucas {root := 11, primeFactors := [2, 12959]},.lucas {root := 7, primeFactors := [2, 11, 19, 31]}])
private theorem part19 (prev : WindowThrough 4294967296 1204201724051457) : WindowThrough 4294967296 1204206019018733 :=
  single_window_step p19 ⟨602100862025718,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(17944060,3),(17944122,13),(17944138,3)]
private theorem part20 (prev : WindowThrough 4294967296 1204206019018733) : WindowThrough 4294967296 1204215011606529 :=
  gridWindow_sound (e:=25) data20 1204206019018733 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1204215011606471 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 4937, 34381, 709451]},.lucas {root := 3, primeFactors := [2, 617]},.lucas {root := 6, primeFactors := [2, 3, 5, 191]},.lucas {root := 2, primeFactors := [2, 5, 7, 2027]},.lucas {root := 2, primeFactors := [2, 1013]}])
private theorem part21 (prev : WindowThrough 4294967296 1204215011606529) : WindowThrough 4294967296 1204219306573767 :=
  single_window_step p21 ⟨602107505803235,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(17944249,3),(17944299,5),(17944342,3),(17944390,3),(17944450,3),(17944465,3),(17944528,3),(17944585,3),(17944648,3),(17944678,3),(17944734,5),(17944767,7),(17944825,3),(17944888,3),(17944947,19),(17944990,3),(17945028,5),(17945055,13),(17945115,11),(17945155,3),(17945199,5),(17945262,11),(17945305,3),(17945365,3),(17945412,11),(17945473,3),(17945529,5),(17945557,3),(17945617,3),(17945665,3),(17945712,7),(17945773,3),(17945818,3),(17945872,3),(17945928,5),(17945955,11),(17946012,23),(17946030,7),(17946093,5),(17946117,11),(17946177,7),(17946238,3),(17946294,5),(17946355,3),(17946417,11),(17946468,5),(17946525,11)]
private theorem part22 (prev : WindowThrough 4294967296 1204219306573767) : WindowThrough 4294967296 1204375200464897 :=
  gridWindow_sound (e:=25) data22 1204219306573767 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1204375200464857 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 7, 211, 29389, 1156073]},.lucas {root := 2, primeFactors := [2, 3, 31, 79]},.lucas {root := 3, primeFactors := [2, 23, 61, 103]}])
private theorem part23 (prev : WindowThrough 4294967296 1204375200464897) : WindowThrough 4294967296 1204379495432153 :=
  single_window_step p23 ⟨602187600232428,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(17946645,7),(17946688,3),(17946739,3),(17946793,3),(17946852,13),(17946909,5),(17946970,3),(17947033,3),(17947072,3),(17947120,3),(17947138,3)]
private theorem part24 (prev : WindowThrough 4294967296 1204379495432153) : WindowThrough 4294967296 1204416338198529 :=
  gridWindow_sound (e:=25) data24 1204379495432153 prev (by decide +kernel)
private theorem p25 : Nat.Prime 1204416338198483 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 463, 1300665592007]},.lucas {root := 5, primeFactors := [2, 11, 20693, 2857061]},.lucas {root := 2, primeFactors := [2, 7, 739]},.lucas {root := 2, primeFactors := [2, 5, 23, 6211]},.lucas {root := 2, primeFactors := [2, 3, 5, 23]}])
private theorem part25 (prev : WindowThrough 4294967296 1204416338198529) : WindowThrough 4294967296 1204420633165779 :=
  single_window_step p25 ⟨602208169099241,by decide⟩ (by decide) prev
private def data26 : List (ℕ × ℕ) := [(17947264,3),(17947303,3),(17947360,3),(17947377,11),(17947428,5),(17947468,3),(17947519,3),(17947539,5),(17947593,5),(17947638,5),(17947689,5),(17947747,3),(17947785,13),(17947825,3),(17947885,3),(17947948,3),(17947999,3),(17948059,3),(17948122,3),(17948127,7),(17948190,7),(17948253,5)]
private theorem part26 (prev : WindowThrough 4294967296 1204420633165779) : WindowThrough 4294967296 1204491164581889 :=
  gridWindow_sound (e:=25) data26 1204420633165779 prev (by decide +kernel)
private theorem p27 : Nat.Prime 1204491164581829 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 31, 9713638424047]},.lucas {root := 3, primeFactors := [2, 3, 349, 4638795809]},.lucas {root := 3, primeFactors := [2, 6967, 20807]},.lucas {root := 5, primeFactors := [2, 3, 43]},.lucas {root := 5, primeFactors := [2, 101, 103]}])
private theorem part27 (prev : WindowThrough 4294967296 1204491164581889) : WindowThrough 4294967296 1204495459549125 :=
  single_window_step p27 ⟨602245582290914,by decide⟩ (by decide) prev
private def data28 : List (ℕ × ℕ) := [(17948377,3)]
private theorem part28 (prev : WindowThrough 4294967296 1204495459549125) : WindowThrough 4294967296 1204499486081025 :=
  gridWindow_sound (e:=25) data28 1204495459549125 prev (by decide +kernel)
private theorem p29 : Nat.Prime 1204499486080939 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 200749914346823]},.lucas {root := 5, primeFactors := [2, 23, 1550771, 2814167]},.lucas {root := 2, primeFactors := [2, 5, 13, 79, 151]},.lucas {root := 5, primeFactors := [2, 19, 103, 719]}])
private theorem part29 (prev : WindowThrough 4294967296 1204499486081025) : WindowThrough 4294967296 1204503781048235 :=
  single_window_step p29 ⟨602249743040469,by decide⟩ (by decide) prev
private def data30 : List (ℕ × ℕ) := [(17948499,5),(17948562,11),(17948613,5)]
private theorem part30 (prev : WindowThrough 4294967296 1204503781048235) : WindowThrough 4294967296 1204515323772929 :=
  gridWindow_sound (e:=25) data30 1204503781048235 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1204515323772847 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 200752553962141]},.lucas {root := 6, primeFactors := [2, 3, 5, 967, 3460057807]},.lucas {root := 3, primeFactors := [2, 3, 89, 6479509]},.lucas {root := 2, primeFactors := [2, 3, 7, 77137]},.lucas {root := 13, primeFactors := [2, 3, 1607]},.lucas {root := 5, primeFactors := [2, 11, 73]}])
private theorem part31 (prev : WindowThrough 4294967296 1204515323772929) : WindowThrough 4294967296 1204519618740143 :=
  single_window_step p31 ⟨602257661886423,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(17948725,3),(17948788,3),(17948812,3),(17948863,3),(17948919,5),(17948962,3),(17948997,7),(17949042,11),(17949094,3),(17949154,3),(17949208,3),(17949270,7),(17949297,11)]
private theorem part32 (prev : WindowThrough 4294967296 1204519618740143) : WindowThrough 4294967296 1204561226235905 :=
  gridWindow_sound (e:=25) data32 1204519618740143 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1204561226235901 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 13, 59, 1181, 2003, 2213]},.lucas {root := 7, primeFactors := [2, 5, 59]},.lucas {root := 5, primeFactors := [2, 7, 11, 13]},.lucas {root := 2, primeFactors := [2, 7, 79]}])
private theorem part33 (prev : WindowThrough 4294967296 1204561226235905) : WindowThrough 4294967296 1204565521203197 :=
  single_window_step p33 ⟨602280613117950,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(17949409,3),(17949462,11),(17949507,19),(17949540,13),(17949592,3),(17949640,3),(17949702,7),(17949747,7),(17949802,3),(17949864,5),(17949918,5),(17949955,3),(17949994,3),(17950053,5),(17950089,5),(17950149,5),(17950204,3),(17950258,3),(17950320,7),(17950369,3),(17950384,3)]
private theorem part34 (prev : WindowThrough 4294967296 1204565521203197) : WindowThrough 4294967296 1204634173571073 :=
  gridWindow_sound (e:=25) data34 1204565521203197 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1204634173571047 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 6131, 10915694137]},.lucas {root := 2, primeFactors := [2, 5, 613]},.lucas {root := 7, primeFactors := [2, 3, 43, 67, 1949]},.lucas {root := 2, primeFactors := [2, 487]}])
private theorem part35 (prev : WindowThrough 4294967296 1204634173571073) : WindowThrough 4294967296 1204638468538343 :=
  single_window_step p35 ⟨602317086785523,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(17950509,5),(17950570,3),(17950633,3),(17950674,5),(17950732,3),(17950789,3),(17950849,3),(17950894,3),(17950947,11),(17951002,3)]
private theorem part36 (prev : WindowThrough 4294967296 1204638468538343) : WindowThrough 4294967296 1204675646849025 :=
  gridWindow_sound (e:=25) data36 1204638468538343 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1204675646848997 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 7, 47, 71, 113, 137, 499, 1669]},.lucas {root := 2, primeFactors := [2, 3, 139]}])
private theorem part37 (prev : WindowThrough 4294967296 1204675646849025) : WindowThrough 4294967296 1204679941816293 :=
  single_window_step p37 ⟨602337823424498,by decide⟩ (by decide) prev
private def data38 : List (ℕ × ℕ) := [(17951124,5),(17951187,11),(17951250,13),(17951299,3),(17951359,3),(17951394,5),(17951455,3),(17951514,5),(17951565,11),(17951623,3),(17951662,3),(17951718,5)]
private theorem part38 (prev : WindowThrough 4294967296 1204679941816293) : WindowThrough 4294967296 1204723696795649 :=
  gridWindow_sound (e:=25) data38 1204679941816293 prev (by decide +kernel)
private theorem p39 : Nat.Prime 1204723696795637 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 11113, 1594216229]},.lucas {root := 13, primeFactors := [2, 3, 463]},.lucas {root := 2, primeFactors := [2, 11, 43, 419, 2011]},.lucas {root := 3, primeFactors := [2, 3, 5, 67]}])
private theorem part39 (prev : WindowThrough 4294967296 1204723696795649) : WindowThrough 4294967296 1204727991762933 :=
  single_window_step p39 ⟨602361848397818,by decide⟩ (by decide) prev
private def data40 : List (ℕ × ℕ) := [(17951844,5),(17951892,11),(17951928,5),(17951977,3),(17952025,3),(17952088,3),(17952139,3),(17952192,11),(17952252,7),(17952295,3),(17952357,7),(17952403,3),(17952465,11),(17952517,3),(17952579,5),(17952630,7),(17952687,7),(17952733,3),(17952792,7),(17952829,3),(17952889,3),(17952949,3),(17952994,3),(17953047,11),(17953089,5),(17953119,5),(17953179,5),(17953207,3),(17953267,3),(17953317,7),(17953378,3),(17953438,3),(17953473,5),(17953533,5),(17953554,5),(17953617,7),(17953659,5),(17953720,3),(17953747,3)]
private theorem part40 (prev : WindowThrough 4294967296 1204727991762933) : WindowThrough 4294967296 1204859860680705 :=
  gridWindow_sound (e:=25) data40 1204727991762933 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1204859860680677 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 301214965170169]},.lucas {root := 13, primeFactors := [2, 3, 7, 597648740417]},.lucas {root := 3, primeFactors := [2, 7, 13, 19, 5400961]},.lucas {root := 7, primeFactors := [2, 3, 5, 29, 97]}])
private theorem part41 (prev : WindowThrough 4294967296 1204859860680705) : WindowThrough 4294967296 1204864155647973 :=
  single_window_step p41 ⟨602429930340338,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(17953860,7),(17953903,3),(17953945,3),(17954002,3),(17954059,3),(17954103,5),(17954143,3)]
private theorem part42 (prev : WindowThrough 4294967296 1204864155647973) : WindowThrough 4294967296 1204886435790849 :=
  gridWindow_sound (e:=25) data42 1204864155647973 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1204886435790827 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 2309, 3677, 4173973]},.lucas {root := 2, primeFactors := [2, 577]},.lucas {root := 2, primeFactors := [2, 919]},.lucas {root := 5, primeFactors := [2, 3, 11, 103, 307]}])
private theorem part43 (prev : WindowThrough 4294967296 1204886435790849) : WindowThrough 4294967296 1204890730758123 :=
  single_window_step p43 ⟨602443217895413,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(17954269,3),(17954322,7),(17954383,3),(17954442,17),(17954499,5),(17954559,5),(17954617,3),(17954664,5),(17954710,3),(17954763,5),(17954803,3),(17954863,3),(17954925,13),(17954988,5),(17955049,3),(17955090,13),(17955133,3),(17955165,7),(17955219,5),(17955247,3),(17955294,5),(17955315,13)]
private theorem part44 (prev : WindowThrough 4294967296 1204890730758123) : WindowThrough 4294967296 1204965087379457 :=
  gridWindow_sound (e:=25) data44 1204890730758123 prev (by decide +kernel)
private theorem p45 : Nat.Prime 1204965087379441 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 27407, 183189983]},.lucas {root := 5, primeFactors := [2, 71, 193]},.lucas {root := 5, primeFactors := [2, 19, 167, 28867]},.lucas {root := 3, primeFactors := [2, 3, 17, 283]}])
private theorem part45 (prev : WindowThrough 4294967296 1204965087379457) : WindowThrough 4294967296 1204969382346737 :=
  single_window_step p45 ⟨602482543689720,by decide⟩ (by decide) prev
private def data46 : List (ℕ × ℕ) := [(17955430,3),(17955484,3),(17955543,5),(17955595,3),(17955634,3),(17955690,7),(17955738,5),(17955784,3),(17955822,7),(17955883,3),(17955942,7),(17956002,7),(17956063,3),(17956119,5),(17956168,3),(17956222,3),(17956284,5),(17956345,3),(17956404,5),(17956467,7),(17956518,5),(17956575,19),(17956623,5),(17956677,7),(17956735,3),(17956794,5),(17956855,3),(17956918,3),(17956977,7),(17956992,7)]
private theorem part46 (prev : WindowThrough 4294967296 1204969382346737) : WindowThrough 4294967296 1205077628944385 :=
  gridWindow_sound (e:=25) data46 1204969382346737 prev (by decide +kernel)
private theorem p47 : Nat.Prime 1205077628944289 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 11, 17, 71, 179, 15845723]},.lucas {root := 2, primeFactors := [2, 139, 56999]},.lucas {root := 13, primeFactors := [2, 28499]},.lucas {root := 2, primeFactors := [2, 14249]},.lucas {root := 3, primeFactors := [2, 13, 137]}])
private theorem part47 (prev : WindowThrough 4294967296 1205077628944385) : WindowThrough 4294967296 1205081923911585 :=
  single_window_step p47 ⟨602538814472144,by decide⟩ (by decide) prev
private def data48 : List (ℕ × ℕ) := [(17957107,3),(17957157,7),(17957218,3),(17957265,7),(17957317,3),(17957373,5),(17957433,5),(17957485,3),(17957544,5),(17957599,3),(17957652,13),(17957667,11),(17957718,5),(17957772,11),(17957829,5),(17957892,7),(17957932,3),(17957992,3),(17958052,3),(17958105,7),(17958153,5),(17958202,3),(17958223,3)]
private theorem part48 (prev : WindowThrough 4294967296 1205081923911585) : WindowThrough 4294967296 1205160239955969 :=
  gridWindow_sound (e:=25) data48 1205081923911585 prev (by decide +kernel)
private theorem p49 : Nat.Prime 1205160239955961 := by primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2, 3, 5, 89, 97, 139, 181, 15413]},.lucas {root := 2, primeFactors := [2, 3853]},.lucas {root := 2, primeFactors := [2, 3, 107]}])
private theorem part49 (prev : WindowThrough 4294967296 1205160239955969) : WindowThrough 4294967296 1205164534923257 :=
  single_window_step p49 ⟨602580119977980,by decide⟩ (by decide) prev
private def data50 : List (ℕ × ℕ) := [(17958343,3),(17958402,17),(17958465,11),(17958504,5),(17958564,5),(17958598,3)]
private theorem part50 (prev : WindowThrough 4294967296 1205164534923257) : WindowThrough 4294967296 1205185405779969 :=
  gridWindow_sound (e:=25) data50 1205164534923257 prev (by decide +kernel)
private theorem p51 : Nat.Prime 1205185405779947 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 602592702889973]},.lucas {root := 2, primeFactors := [2, 1367, 4253, 25911943]},.lucas {root := 5, primeFactors := [2, 683]},.lucas {root := 2, primeFactors := [2, 1063]},.lucas {root := 3, primeFactors := [2, 3, 59]},.lucas {root := 3, primeFactors := [2, 3, 7, 616951]},.lucas {root := 3, primeFactors := [2, 3, 5, 457]}])
private theorem part51 (prev : WindowThrough 4294967296 1205185405779969) : WindowThrough 4294967296 1205189700747243 :=
  single_window_step p51 ⟨602592702889973,by decide⟩ (by decide) prev
private def data52 : List (ℕ × ℕ) := [(17958682,3),(17958744,5),(17958807,13),(17958858,5),(17958912,13),(17958949,3),(17959012,3),(17959053,5),(17959102,3),(17959129,3),(17959185,11),(17959242,19),(17959285,3)]
private theorem part52 (prev : WindowThrough 4294967296 1205189700747243) : WindowThrough 4294967296 1205231509569537 :=
  gridWindow_sound (e:=25) data52 1205189700747243 prev (by decide +kernel)
private theorem p53 : Nat.Prime 1205231509569487 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 7, 23, 29, 347, 5441, 22787]},.lucas {root := 3, primeFactors := [2, 5, 17]},.lucas {root := 2, primeFactors := [2, 11393]},.lucas {root := 3, primeFactors := [2, 89]}])
private theorem part53 (prev : WindowThrough 4294967296 1205231509569537) : WindowThrough 4294967296 1205235804536783 :=
  single_window_step p53 ⟨602615754784743,by decide⟩ (by decide) prev
private def data54 : List (ℕ × ℕ) := [(17959402,3),(17959465,3),(17959525,3),(17959584,5),(17959645,3),(17959708,3),(17959770,7),(17959810,3),(17959857,11),(17959888,3)]
private theorem part54 (prev : WindowThrough 4294967296 1205235804536783) : WindowThrough 4294967296 1205271976214529 :=
  gridWindow_sound (e:=25) data54 1205235804536783 prev (by decide +kernel)
private theorem p55 : Nat.Prime 1205271976214519 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 1231597, 489312647]},.lucas {root := 5, primeFactors := [2, 3, 34211]},.lucas {root := 2, primeFactors := [2, 5, 11, 311]},.lucas {root := 5, primeFactors := [2, 244656323]},.lucas {root := 2, primeFactors := [2, 937, 130553]},.lucas {root := 3, primeFactors := [2, 16319]},.lucas {root := 7, primeFactors := [2, 41, 199]}])
private theorem part55 (prev : WindowThrough 4294967296 1205271976214529) : WindowThrough 4294967296 1205276271181815 :=
  single_window_step p55 ⟨602635988107259,by decide⟩ (by decide) prev
private def data56 : List (ℕ × ℕ) := [(17959993,3),(17960019,5),(17960077,3),(17960133,5),(17960172,13)]
private theorem part56 (prev : WindowThrough 4294967296 1205276271181815) : WindowThrough 4294967296 1205291035131905 :=
  gridWindow_sound (e:=25) data56 1205276271181815 prev (by decide +kernel)
private theorem p57 : Nat.Prime 1205291035131877 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 11, 23, 31, 67758949]},.lucas {root := 2, primeFactors := [2, 3, 269, 6997]},.lucas {root := 5, primeFactors := [2, 3, 11, 53]}])
private theorem part57 (prev : WindowThrough 4294967296 1205291035131905) : WindowThrough 4294967296 1205295330099173 :=
  single_window_step p57 ⟨602645517565938,by decide⟩ (by decide) prev
private def data58 : List (ℕ × ℕ) := [(17960260,3)]
private theorem part58 (prev : WindowThrough 4294967296 1205295330099173) : WindowThrough 4294967296 1205296940711937 :=
  gridWindow_sound (e:=25) data58 1205295330099173 prev (by decide +kernel)
private theorem p59 : Nat.Prime 1205296940711921 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 7, 7331, 293591047]},.lucas {root := 2, primeFactors := [2, 5, 733]},.lucas {root := 3, primeFactors := [2, 3, 7, 47, 21247]},.lucas {root := 3, primeFactors := [2, 3, 3541]},.lucas {root := 7, primeFactors := [2, 3, 5, 59]}])
private theorem part59 (prev : WindowThrough 4294967296 1205296940711937) : WindowThrough 4294967296 1205301235679217 :=
  single_window_step p59 ⟨602648470355960,by decide⟩ (by decide) prev
private def data60 : List (ℕ × ℕ) := [(17960383,3),(17960445,11),(17960499,5),(17960554,3),(17960592,11),(17960655,13),(17960697,13),(17960755,3),(17960785,3),(17960820,7),(17960877,7),(17960932,3),(17960995,3),(17961028,3),(17961084,5),(17961108,5),(17961160,3)]
private theorem part60 (prev : WindowThrough 4294967296 1205301235679217) : WindowThrough 4294967296 1205357338689537 :=
  gridWindow_sound (e:=25) data60 1205301235679217 prev (by decide +kernel)
private theorem p61 : Nat.Prime 1205357338689487 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 200892889781581]},.lucas {root := 2, primeFactors := [2, 3, 5, 5647, 592919219]},.lucas {root := 3, primeFactors := [2, 3, 941]},.lucas {root := 2, primeFactors := [2, 2011, 147419]},.lucas {root := 3, primeFactors := [2, 3, 5, 67]},.lucas {root := 2, primeFactors := [2, 73709]},.lucas {root := 2, primeFactors := [2, 18427]},.lucas {root := 2, primeFactors := [2, 3, 37, 83]}])
private theorem part61 (prev : WindowThrough 4294967296 1205357338689537) : WindowThrough 4294967296 1205361633656783 :=
  single_window_step p61 ⟨602678669344743,by decide⟩ (by decide) prev
private def data62 : List (ℕ × ℕ) := [(17961282,7),(17961342,11),(17961402,7),(17961463,3),(17961517,3),(17961568,3),(17961628,3),(17961679,3),(17961742,3),(17961789,5),(17961828,5),(17961889,3),(17961897,11)]
private theorem part62 (prev : WindowThrough 4294967296 1205361633656783) : WindowThrough 4294967296 1205406797922305 :=
  gridWindow_sound (e:=25) data62 1205361633656783 prev (by decide +kernel)
private theorem p63 : Nat.Prime 1205406797922227 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 199, 523, 5790937469]},.lucas {root := 2, primeFactors := [2, 25469, 56843]},.lucas {root := 2, primeFactors := [2, 6367]},.lucas {root := 3, primeFactors := [2, 3, 1061]},.lucas {root := 2, primeFactors := [2, 5, 53]},.lucas {root := 2, primeFactors := [2, 97, 293]}])
private theorem part63 (prev : WindowThrough 4294967296 1205406797922305) : WindowThrough 4294967296 1205411092889523 :=
  single_window_step p63 ⟨602703398961113,by decide⟩ (by decide) prev
private def data64 : List (ℕ × ℕ) := [(17962023,5),(17962083,5),(17962120,3),(17962183,3),(17962200,7)]
private theorem part64 (prev : WindowThrough 4294967296 1205411092889523) : WindowThrough 4294967296 1205427131908097 :=
  gridWindow_sound (e:=25) data64 1205411092889523 prev (by decide +kernel)
private theorem p65 : Nat.Prime 1205427131908003 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 61, 89, 53693, 76579]},.lucas {root := 2, primeFactors := [2, 31, 433]},.lucas {root := 14, primeFactors := [2, 3, 12763]},.lucas {root := 2, primeFactors := [2, 3, 709]}])
private theorem part65 (prev : WindowThrough 4294967296 1205427131908097) : WindowThrough 4294967296 1205431426875299 :=
  single_window_step p65 ⟨602713565954001,by decide⟩ (by decide) prev
private def data66 : List (ℕ × ℕ) := [(17962309,3),(17962353,5),(17962375,3)]
private theorem part66 (prev : WindowThrough 4294967296 1205431426875299) : WindowThrough 4294967296 1205438875959297 :=
  gridWindow_sound (e:=25) data66 1205431426875299 prev (by decide +kernel)
private theorem p67 : Nat.Prime 1205438875959287 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 6359, 94782110077]},.lucas {root := 13, primeFactors := [2, 11, 17]},.lucas {root := 2, primeFactors := [2, 3, 139, 233, 81293]},.lucas {root := 2, primeFactors := [2, 20323]},.lucas {root := 2, primeFactors := [2, 3, 1129]},.lucas {root := 11, primeFactors := [2, 3, 47]}])
private theorem part67 (prev : WindowThrough 4294967296 1205438875959297) : WindowThrough 4294967296 1205443170926583 :=
  single_window_step p67 ⟨602719437979643,by decide⟩ (by decide) prev
private def data68 : List (ℕ × ℕ) := [(17962455,11),(17962518,5),(17962543,3),(17962582,3),(17962638,5),(17962674,5),(17962722,7),(17962785,7),(17962840,3),(17962882,3),(17962933,3),(17962990,3),(17963047,3),(17963103,5),(17963140,3)]
private theorem part68 (prev : WindowThrough 4294967296 1205443170926583) : WindowThrough 4294967296 1205490214240257 :=
  gridWindow_sound (e:=25) data68 1205443170926583 prev (by decide +kernel)
private theorem p69 : Nat.Prime 1205490214240237 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 61, 548948184991]},.lucas {root := 3, primeFactors := [2, 3, 5, 111323, 164371]},.lucas {root := 2, primeFactors := [2, 55661]},.lucas {root := 2, primeFactors := [2, 5, 11, 23]},.lucas {root := 7, primeFactors := [2, 3, 5, 5479]},.lucas {root := 3, primeFactors := [2, 3, 11, 83]}])
private theorem part69 (prev : WindowThrough 4294967296 1205490214240257) : WindowThrough 4294967296 1205494509207533 :=
  single_window_step p69 ⟨602745107120118,by decide⟩ (by decide) prev
private def data70 : List (ℕ × ℕ) := [(17963242,3),(17963302,3),(17963359,3),(17963392,3),(17963427,13),(17963458,3),(17963508,5),(17963563,3),(17963617,3),(17963680,3)]
private theorem part70 (prev : WindowThrough 4294967296 1205494509207533) : WindowThrough 4294967296 1205526453026817 :=
  gridWindow_sound (e:=25) data70 1205494509207533 prev (by decide +kernel)
private theorem p71 : Nat.Prime 1205526453026807 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 41, 977, 15047637779]},.lucas {root := 2, primeFactors := [2, 11777, 638857]},.lucas {root := 3, primeFactors := [2, 23]},.lucas {root := 10, primeFactors := [2, 3, 19, 467]}])
private theorem part71 (prev : WindowThrough 4294967296 1205526453026817) : WindowThrough 4294967296 1205530747994103 :=
  single_window_step p71 ⟨602763226513403,by decide⟩ (by decide) prev
private def data72 : List (ℕ × ℕ) := [(17963800,3),(17963863,3),(17963905,3),(17963943,5),(17964003,5),(17964037,3),(17964100,3),(17964148,3),(17964195,7),(17964243,5),(17964277,3),(17964340,3),(17964402,7),(17964444,5),(17964472,3),(17964519,5),(17964558,5),(17964619,3),(17964657,7),(17964718,3),(17964778,3),(17964802,3),(17964864,5),(17964922,3),(17964984,5),(17965045,3)]
private theorem part72 (prev : WindowThrough 4294967296 1205530747994103) : WindowThrough 4294967296 1205618056626177 :=
  gridWindow_sound (e:=25) data72 1205530747994103 prev (by decide +kernel)
private theorem p73 : Nat.Prime 1205618056626169 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 17, 456809, 718741]},.lucas {root := 3, primeFactors := [2, 11, 29, 179]},.lucas {root := 2, primeFactors := [2, 3, 5, 11]}])
private theorem part73 (prev : WindowThrough 4294967296 1205618056626177) : WindowThrough 4294967296 1205622351593465 :=
  single_window_step p73 ⟨602809028313084,by decide⟩ (by decide) prev
private def data74 : List (ℕ × ℕ) := [(17965165,3),(17965222,3),(17965284,5),(17965324,3),(17965387,3),(17965432,3)]
private theorem part74 (prev : WindowThrough 4294967296 1205622351593465) : WindowThrough 4294967296 1205644027756545 :=
  gridWindow_sound (e:=25) data74 1205622351593465 prev (by decide +kernel)
private theorem p75 : Nat.Prime 1205644027756481 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 13, 67, 332741993]},.lucas {root := 3, primeFactors := [2, 11, 1171, 3229]},.lucas {root := 2, primeFactors := [2, 3, 5, 13]},.lucas {root := 6, primeFactors := [2, 3, 269]}])
private theorem part75 (prev : WindowThrough 4294967296 1205644027756545) : WindowThrough 4294967296 1205648322723777 :=
  single_window_step p75 ⟨602822013878240,by decide⟩ (by decide) prev
private def data76 : List (ℕ × ℕ) := [(17965537,3),(17965578,5),(17965630,3),(17965692,7),(17965719,5),(17965779,5),(17965788,5)]
private theorem part76 (prev : WindowThrough 4294967296 1205648322723777) : WindowThrough 4294967296 1205667918512129 :=
  gridWindow_sound (e:=25) data76 1205648322723777 prev (by decide +kernel)
private theorem p77 : Nat.Prime 1205667918512081 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 15070848981401]},.lucas {root := 3, primeFactors := [2, 5, 75354244907]},.lucas {root := 2, primeFactors := [2, 367, 102662459]},.lucas {root := 2, primeFactors := [2, 51331229]},.lucas {root := 2, primeFactors := [2, 13, 17, 58067]},.lucas {root := 2, primeFactors := [2, 29033]},.lucas {root := 3, primeFactors := [2, 19, 191]}])
private theorem part77 (prev : WindowThrough 4294967296 1205667918512129) : WindowThrough 4294967296 1205672213479377 :=
  single_window_step p77 ⟨602833959256040,by decide⟩ (by decide) prev
private theorem p78 : Nat.Prime 1205672213479259 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 19, 31, 71, 2059337713]},.lucas {root := 5, primeFactors := [2, 3, 37, 47, 24671]},.lucas {root := 11, primeFactors := [2, 5, 2467]},.lucas {root := 2, primeFactors := [2, 3, 137]}])
private theorem part78 (prev : WindowThrough 4294967296 1205672213479377) : WindowThrough 4294967296 1205676508446555 :=
  single_window_step p78 ⟨602836106739629,by decide⟩ (by decide) prev
private def data79 : List (ℕ × ℕ) := [(17965969,3),(17966017,3),(17966049,5),(17966112,7),(17966140,3),(17966203,3),(17966244,5),(17966293,3),(17966353,3),(17966382,11),(17966433,5),(17966490,7),(17966550,11),(17966587,3),(17966634,5),(17966682,11),(17966745,11),(17966808,5),(17966857,3),(17966908,3),(17966967,7),(17967019,3),(17967079,3),(17967132,7)]
private theorem part79 (prev : WindowThrough 4294967296 1205676508446555) : WindowThrough 4294967296 1205758112825345 :=
  gridWindow_sound (e:=25) data79 1205676508446555 prev (by decide +kernel)
private theorem p80 : Nat.Prime 1205758112825339 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 47, 2316757, 5536711]},.lucas {root := 2, primeFactors := [2, 3, 13, 14851]},.lucas {root := 2, primeFactors := [2, 3, 5, 11]},.lucas {root := 3, primeFactors := [2, 3, 5, 61519]},.lucas {root := 3, primeFactors := [2, 3, 10253]},.lucas {root := 2, primeFactors := [2, 11, 233]}])
private theorem part80 (prev : WindowThrough 4294967296 1205758112825345) : WindowThrough 4294967296 1205762407792635 :=
  single_window_step p80 ⟨602879056412669,by decide⟩ (by decide) prev
private def data81 : List (ℕ × ℕ) := [(17967247,3)]
private theorem part81 (prev : WindowThrough 4294967296 1205762407792635) : WindowThrough 4294967296 1205765830344705 :=
  gridWindow_sound (e:=25) data81 1205762407792635 prev (by decide +kernel)
private theorem p82 : Nat.Prime 1205765830344601 := by primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2, 3, 5, 7, 31, 2083, 211711]},.lucas {root := 2, primeFactors := [2, 3, 347]},.lucas {root := 11, primeFactors := [2, 3, 5, 7057]},.lucas {root := 5, primeFactors := [2, 3, 7]}])
private theorem part82 (prev : WindowThrough 4294967296 1205765830344705) : WindowThrough 4294967296 1205770125311897 :=
  single_window_step p82 ⟨602882915172300,by decide⟩ (by decide) prev
private def data83 : List (ℕ × ℕ) := [(17967369,5),(17967379,3)]
private theorem part83 (prev : WindowThrough 4294967296 1205770125311897) : WindowThrough 4294967296 1205774688714753 :=
  gridWindow_sound (e:=25) data83 1205770125311897 prev (by decide +kernel)
private theorem p84 : Nat.Prime 1205774688714749 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 383, 23173, 33964493]},.lucas {root := 5, primeFactors := [2, 3, 1931]},.lucas {root := 2, primeFactors := [2, 5, 193]},.lucas {root := 2, primeFactors := [2, 137, 61979]},.lucas {root := 2, primeFactors := [2, 7, 19, 233]}])
private theorem part84 (prev : WindowThrough 4294967296 1205774688714753) : WindowThrough 4294967296 1205778983682045 :=
  single_window_step p84 ⟨602887344357374,by decide⟩ (by decide) prev
private def data85 : List (ℕ × ℕ) := [(17967492,7),(17967540,7),(17967588,5),(17967643,3),(17967673,3),(17967723,5),(17967775,3),(17967807,7),(17967858,5),(17967910,3),(17967973,3),(17968027,3),(17968089,5),(17968152,19),(17968192,3),(17968227,7),(17968288,3),(17968344,5),(17968405,3),(17968468,3),(17968519,3),(17968582,3),(17968617,29),(17968680,31),(17968738,3),(17968782,23),(17968842,7),(17968903,3),(17968950,17),(17968999,3),(17969037,13),(17969080,3),(17969142,13),(17969205,11),(17969262,7),(17969314,3),(17969359,3)]
private theorem part85 (prev : WindowThrough 4294967296 1205778983682045) : WindowThrough 4294967296 1205907564265473 :=
  gridWindow_sound (e:=25) data85 1205778983682045 prev (by decide +kernel)
private theorem p86 : Nat.Prime 1205907564265447 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 17, 1688946168439]},.lucas {root := 15, primeFactors := [2, 3, 17, 19, 23, 4210093]},.lucas {root := 2, primeFactors := [2, 3, 83, 1409]},.lucas {root := 3, primeFactors := [2, 11]}])
private theorem part86 (prev : WindowThrough 4294967296 1205907564265473) : WindowThrough 4294967296 1205911859232743 :=
  single_window_step p86 ⟨602953782132723,by decide⟩ (by decide) prev
private def data87 : List (ℕ × ℕ) := [(17969478,5)]
private theorem part87 (prev : WindowThrough 4294967296 1205911859232743) : WindowThrough 4294967296 1205915550220289 :=
  gridWindow_sound (e:=25) data87 1205911859232743 prev (by decide +kernel)
private theorem p88 : Nat.Prime 1205915550220231 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 40197185007341]},.lucas {root := 2, primeFactors := [2, 5, 43853, 45831739]},.lucas {root := 2, primeFactors := [2, 19, 577]},.lucas {root := 2, primeFactors := [2, 3, 107, 71389]},.lucas {root := 11, primeFactors := [2, 3, 661]}])
private theorem part88 (prev : WindowThrough 4294967296 1205915550220289) : WindowThrough 4294967296 1205919845187527 :=
  single_window_step p88 ⟨602957775110115,by decide⟩ (by decide) prev
private def data89 : List (ℕ × ℕ) := [(17969590,3),(17969647,3),(17969655,7)]
private theorem part89 (prev : WindowThrough 4294967296 1205919845187527) : WindowThrough 4294967296 1205927428489217 :=
  gridWindow_sound (e:=25) data89 1205919845187527 prev (by decide +kernel)
private theorem p90 : Nat.Prime 1205927428489193 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 244481, 616575229]},.lucas {root := 3, primeFactors := [2, 5, 191]},.lucas {root := 2, primeFactors := [2, 3, 73, 569, 1237]},.lucas {root := 2, primeFactors := [2, 3, 103]}])
private theorem part90 (prev : WindowThrough 4294967296 1205927428489217) : WindowThrough 4294967296 1205931723456489 :=
  single_window_step p90 ⟨602963714244596,by decide⟩ (by decide) prev
private def data91 : List (ℕ × ℕ) := [(17969767,3),(17969827,3),(17969883,5),(17969893,3)]
private theorem part91 (prev : WindowThrough 4294967296 1205931723456489) : WindowThrough 4294967296 1205943400398849 :=
  gridWindow_sound (e:=25) data91 1205931723456489 prev (by decide +kernel)
private theorem p92 : Nat.Prime 1205943400398839 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 602971700199419]},.lucas {root := 2, primeFactors := [2, 11, 107, 32069, 7987393]},.lucas {root := 2, primeFactors := [2, 8017]},.lucas {root := 5, primeFactors := [2, 3, 167]},.lucas {root := 5, primeFactors := [2, 3, 7, 283]}])
private theorem part92 (prev : WindowThrough 4294967296 1205943400398849) : WindowThrough 4294967296 1205947695366135 :=
  single_window_step p92 ⟨602971700199419,by decide⟩ (by decide) prev
private def data93 : List (ℕ × ℕ) := [(17970018,5),(17970063,5),(17970114,5),(17970148,3),(17970190,3),(17970217,3),(17970270,7),(17970333,5),(17970385,3),(17970435,17),(17970463,3),(17970522,7),(17970565,3),(17970604,3),(17970633,5)]
private theorem part93 (prev : WindowThrough 4294967296 1205947695366135) : WindowThrough 4294967296 1205993060958209 :=
  gridWindow_sound (e:=25) data93 1205947695366135 prev (by decide +kernel)
private theorem p94 : Nat.Prime 1205993060958173 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 6079, 49596687817]},.lucas {root := 17, primeFactors := [2, 3, 1013]},.lucas {root := 5, primeFactors := [2, 3, 13, 61, 331, 7873]},.lucas {root := 5, primeFactors := [2, 3, 41]}])
private theorem part94 (prev : WindowThrough 4294967296 1205993060958209) : WindowThrough 4294967296 1205997355925469 :=
  single_window_step p94 ⟨602996530479086,by decide⟩ (by decide) prev
private def data95 : List (ℕ × ℕ) := [(17970723,5),(17970780,11),(17970819,5),(17970862,3),(17970910,3),(17970964,3),(17971012,3),(17971075,3),(17971123,3),(17971162,3),(17971222,3),(17971264,3),(17971327,3),(17971387,3),(17971449,5)]
private theorem part95 (prev : WindowThrough 4294967296 1205997355925469) : WindowThrough 4294967296 1206047821791233 :=
  gridWindow_sound (e:=25) data95 1205997355925469 prev (by decide +kernel)
private theorem p96 : Nat.Prime 1206047821791229 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 13, 73, 277, 382329053]},.lucas {root := 3, primeFactors := [2, 7, 3463, 3943]},.lucas {root := 3, primeFactors := [2, 3, 577]},.lucas {root := 3, primeFactors := [2, 3, 73]}])
private theorem part96 (prev : WindowThrough 4294967296 1206047821791233) : WindowThrough 4294967296 1206052116758525 :=
  single_window_step p96 ⟨603023910895614,by decide⟩ (by decide) prev
private def data97 : List (ℕ × ℕ) := [(17971555,3),(17971603,3),(17971650,7),(17971678,3)]
private theorem part97 (prev : WindowThrough 4294967296 1206052116758525) : WindowThrough 4294967296 1206063189721089 :=
  gridWindow_sound (e:=25) data97 1206052116758525 prev (by decide +kernel)
private theorem p98 : Nat.Prime 1206063189721067 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 311, 397, 4884151999]},.lucas {root := 3, primeFactors := [2, 3, 11, 3947, 18749]},.lucas {root := 2, primeFactors := [2, 1973]},.lucas {root := 2, primeFactors := [2, 17, 29]},.lucas {root := 2, primeFactors := [2, 43, 109]}])
private theorem part98 (prev : WindowThrough 4294967296 1206063189721089) : WindowThrough 4294967296 1206067484688363 :=
  single_window_step p98 ⟨603031594860533,by decide⟩ (by decide) prev
private def data99 : List (ℕ × ℕ) := [(17971797,7),(17971849,3),(17971863,5),(17971920,7),(17971978,3),(17972028,5),(17972088,5),(17972130,7),(17972184,5),(17972242,3),(17972299,3),(17972329,3),(17972382,7),(17972437,3),(17972494,3),(17972553,5),(17972605,3),(17972658,5),(17972713,3),(17972773,3),(17972830,3),(17972892,11),(17972929,3),(17972979,5),(17973024,5),(17973073,3),(17973120,7),(17973180,7),(17973228,5),(17973253,3),(17973315,7),(17973372,7),(17973427,3),(17973490,3),(17973552,11),(17973607,3),(17973669,5),(17973718,3),(17973757,3),(17973817,3),(17973873,5),(17973928,3),(17973957,7),(17974015,3),(17974075,3),(17974137,11),(17974200,11),(17974260,7),(17974320,11),(17974324,3)]
private theorem part99 (prev : WindowThrough 4294967296 1206067484688363) : WindowThrough 4294967296 1206240759775233 :=
  gridWindow_sound (e:=25) data99 1206067484688363 prev (by decide +kernel)
private theorem p100 : Nat.Prime 1206240759775229 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 301560189943807]},.lucas {root := 3, primeFactors := [2, 3, 16753343885767]},.lucas {root := 3, primeFactors := [2, 3, 930741326987]},.lucas {root := 2, primeFactors := [2, 331543, 1403651]},.lucas {root := 3, primeFactors := [2, 3, 113, 163]},.lucas {root := 2, primeFactors := [2, 5, 67, 419]}])
private theorem part100 (prev : WindowThrough 4294967296 1206240759775233) : WindowThrough 4294967296 1206245054742525 :=
  single_window_step p100 ⟨603120379887614,by decide⟩ (by decide) prev
private def data101 : List (ℕ × ℕ) := [(17974422,7),(17974483,3),(17974537,3),(17974585,3),(17974618,3)]
private theorem part101 (prev : WindowThrough 4294967296 1206245054742525) : WindowThrough 4294967296 1206260489781249 :=
  gridWindow_sound (e:=25) data101 1206245054742525 prev (by decide +kernel)
private theorem p102 : Nat.Prime 1206260489781239 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 1470407, 410179117]},.lucas {root := 5, primeFactors := [2, 7, 127, 827]},.lucas {root := 6, primeFactors := [2, 3, 73, 468241]},.lucas {root := 23, primeFactors := [2, 3, 5, 1951]},.lucas {root := 3, primeFactors := [2, 3, 5, 13]}])
private theorem part102 (prev : WindowThrough 4294967296 1206260489781249) : WindowThrough 4294967296 1206264784748535 :=
  single_window_step p102 ⟨603130244890619,by decide⟩ (by decide) prev
private def data103 : List (ℕ × ℕ) := [(17974737,7),(17974783,3),(17974840,3),(17974902,7),(17974932,7),(17974977,17),(17975035,3),(17975098,3),(17975152,3),(17975203,3),(17975262,7),(17975323,3),(17975373,5),(17975412,23),(17975470,3),(17975533,3),(17975593,3),(17975653,3),(17975658,5)]
private theorem part103 (prev : WindowThrough 4294967296 1206264784748535) : WindowThrough 4294967296 1206330282999809 :=
  gridWindow_sound (e:=25) data103 1206264784748535 prev (by decide +kernel)
private theorem p104 : Nat.Prime 1206330282999767 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 89, 13879, 488301493]},.lucas {root := 6, primeFactors := [2, 3, 257]},.lucas {root := 2, primeFactors := [2, 3, 7, 97, 59929]},.lucas {root := 19, primeFactors := [2, 3, 11, 227]}])
private theorem part104 (prev : WindowThrough 4294967296 1206330282999809) : WindowThrough 4294967296 1206334577967063 :=
  single_window_step p104 ⟨603165141499883,by decide⟩ (by decide) prev
private def data105 : List (ℕ × ℕ) := [(17975778,5),(17975839,3),(17975877,7),(17975934,5),(17975992,3),(17976022,3),(17976067,3),(17976105,17),(17976157,3),(17976219,5),(17976265,3),(17976328,3),(17976385,3),(17976444,5),(17976480,7),(17976522,7),(17976583,3),(17976645,7),(17976699,5),(17976744,5),(17976802,3),(17976850,3),(17976903,5),(17976952,3),(17977005,7),(17977065,7),(17977120,3),(17977173,5),(17977203,5),(17977255,3),(17977309,3),(17977332,13)]
private theorem part105 (prev : WindowThrough 4294967296 1206334577967063) : WindowThrough 4294967296 1206442623238145 :=
  gridWindow_sound (e:=25) data105 1206334577967063 prev (by decide +kernel)
private theorem p106 : Nat.Prime 1206442623238141 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 241, 1381, 6863, 8803]},.lucas {root := 2, primeFactors := [2, 3, 5, 23]},.lucas {root := 5, primeFactors := [2, 47, 73]},.lucas {root := 2, primeFactors := [2, 3, 163]}])
private theorem part106 (prev : WindowThrough 4294967296 1206442623238145) : WindowThrough 4294967296 1206446918205437 :=
  single_window_step p106 ⟨603221311619070,by decide⟩ (by decide) prev
private def data107 : List (ℕ × ℕ) := [(17977459,3),(17977513,3),(17977564,3),(17977620,7),(17977672,3),(17977723,3),(17977774,3),(17977837,3),(17977884,5),(17977939,3),(17977987,3),(17978017,3),(17978074,3),(17978110,3),(17978160,7),(17978202,7),(17978265,7),(17978323,3),(17978383,3),(17978440,3)]
private theorem part107 (prev : WindowThrough 4294967296 1206446918205437) : WindowThrough 4294967296 1206516979859457 :=
  gridWindow_sound (e:=25) data107 1206446918205437 prev (by decide +kernel)
private theorem p108 : Nat.Prime 1206516979859449 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 43, 467, 2503438117]},.lucas {root := 5, primeFactors := [2, 3, 67, 101, 30829]},.lucas {root := 2, primeFactors := [2, 3, 7, 367]}])
private theorem part108 (prev : WindowThrough 4294967296 1206516979859457) : WindowThrough 4294967296 1206521274826745 :=
  single_window_step p108 ⟨603258489929724,by decide⟩ (by decide) prev
private def data109 : List (ℕ × ℕ) := [(17978559,5),(17978617,3),(17978649,5),(17978710,3),(17978773,3),(17978785,3),(17978839,3),(17978895,7),(17978947,3),(17979009,5),(17979048,5),(17979105,7),(17979150,11),(17979193,3),(17979223,3),(17979283,3),(17979292,3)]
private theorem part109 (prev : WindowThrough 4294967296 1206521274826745) : WindowThrough 4294967296 1206574156611585 :=
  gridWindow_sound (e:=25) data109 1206521274826745 prev (by decide +kernel)
private theorem p110 : Nat.Prime 1206574156611581 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 79, 409, 1867125989]},.lucas {root := 2, primeFactors := [2, 7, 13, 104683]},.lucas {root := 2, primeFactors := [2, 3, 73, 239]}])
private theorem part110 (prev : WindowThrough 4294967296 1206574156611585) : WindowThrough 4294967296 1206578451578877 :=
  single_window_step p110 ⟨603287078305790,by decide⟩ (by decide) prev
private def data111 : List (ℕ × ℕ) := [(17979412,3),(17979475,3),(17979535,3),(17979592,3),(17979630,7),(17979684,5),(17979699,5),(17979762,7),(17979807,13),(17979853,3),(17979912,11),(17979975,11),(17980035,7),(17980060,3),(17980119,5),(17980182,7),(17980213,3)]
private theorem part111 (prev : WindowThrough 4294967296 1206578451578877) : WindowThrough 4294967296 1206635963875329 :=
  gridWindow_sound (e:=25) data111 1206578451578877 prev (by decide +kernel)
private theorem p112 : Nat.Prime 1206635963875291 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 13, 509, 1151, 45137]},.lucas {root := 17, primeFactors := [2, 5, 23]},.lucas {root := 3, primeFactors := [2, 7, 13, 31]}])
private theorem part112 (prev : WindowThrough 4294967296 1206635963875329) : WindowThrough 4294967296 1206640258842587 :=
  single_window_step p112 ⟨603317981937645,by decide⟩ (by decide) prev
private def data113 : List (ℕ × ℕ) := [(17980335,13),(17980393,3),(17980414,3),(17980473,5),(17980528,3),(17980570,3),(17980630,3),(17980659,5),(17980714,3),(17980773,5),(17980824,5),(17980879,3),(17980942,3),(17980998,5),(17981053,3),(17981077,3),(17981137,3),(17981190,7),(17981247,7),(17981307,7),(17981362,3),(17981415,7),(17981449,3),(17981487,17),(17981527,3),(17981589,5),(17981644,3),(17981704,3),(17981764,3),(17981817,13),(17981835,7)]
private theorem part113 (prev : WindowThrough 4294967296 1206640258842587) : WindowThrough 4294967296 1206744814452737 :=
  gridWindow_sound (e:=25) data113 1206640258842587 prev (by decide +kernel)
private theorem p114 : Nat.Prime 1206744814452673 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 11, 12959, 4899001]},.lucas {root := 7, primeFactors := [2, 11, 19, 31]},.lucas {root := 11, primeFactors := [2, 3, 5, 23, 71]}])
private theorem part114 (prev : WindowThrough 4294967296 1206744814452737) : WindowThrough 4294967296 1206749109419969 :=
  single_window_step p114 ⟨603372407226336,by decide⟩ (by decide) prev
private def data115 : List (ℕ × ℕ) := [(17981935,3),(17981995,3),(17982048,5),(17982108,5),(17982132,11),(17982195,13),(17982222,11),(17982262,3),(17982313,3),(17982342,13),(17982387,7),(17982444,5),(17982507,7),(17982562,3),(17982625,3),(17982673,3),(17982724,3),(17982769,3),(17982792,11),(17982840,7),(17982889,3),(17982930,17),(17982988,3),(17983038,5),(17983077,11),(17983132,3),(17983192,3),(17983245,11),(17983294,3),(17983353,5),(17983408,3),(17983468,3),(17983528,3),(17983552,3),(17983615,3),(17983659,5),(17983713,5),(17983770,11),(17983809,5),(17983870,3),(17983903,3),(17983938,5)]
private theorem part115 (prev : WindowThrough 4294967296 1206749109419969) : WindowThrough 4294967296 1206885944393729 :=
  gridWindow_sound (e:=25) data115 1206749109419969 prev (by decide +kernel)
private theorem p116 : Nat.Prime 1206885944393711 := by primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2, 5, 7, 71, 107, 324211207]},.lucas {root := 3, primeFactors := [2, 3, 11, 31, 211, 751]}])
private theorem part116 (prev : WindowThrough 4294967296 1206885944393729) : WindowThrough 4294967296 1206890239361007 :=
  single_window_step p116 ⟨603442972196855,by decide⟩ (by decide) prev
private def data117 : List (ℕ × ℕ) := [(17984052,13),(17984089,3),(17984149,3),(17984199,5),(17984254,3),(17984310,7),(17984367,11),(17984428,3),(17984473,3),(17984523,5),(17984583,5),(17984635,3),(17984689,3),(17984724,5)]
private theorem part117 (prev : WindowThrough 4294967296 1206890239361007) : WindowThrough 4294967296 1206938691960833 :=
  gridWindow_sound (e:=25) data117 1206890239361007 prev (by decide +kernel)
private theorem p118 : Nat.Prime 1206938691960823 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 2093761, 10674913]},.lucas {root := 11, primeFactors := [2, 3, 5, 727]},.lucas {root := 13, primeFactors := [2, 3, 17, 31, 211]}])
private theorem part118 (prev : WindowThrough 4294967296 1206938691960833) : WindowThrough 4294967296 1206942986928119 :=
  single_window_step p118 ⟨603469345980411,by decide⟩ (by decide) prev
private def data119 : List (ℕ × ℕ) := [(17984823,5),(17984880,7)]
private theorem part119 (prev : WindowThrough 4294967296 1206942986928119) : WindowThrough 4294967296 1206949160943617 :=
  gridWindow_sound (e:=25) data119 1206942986928119 prev (by decide +kernel)
private theorem p120 : Nat.Prime 1206949160943577 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 73, 76544213657]},.lucas {root := 3, primeFactors := [2, 19, 43, 73, 137, 1171]},.lucas {root := 2, primeFactors := [2, 3, 5, 13]}])
private theorem part120 (prev : WindowThrough 4294967296 1206949160943617) : WindowThrough 4294967296 1206953455910873 :=
  single_window_step p120 ⟨603474580471788,by decide⟩ (by decide) prev
private def data121 : List (ℕ × ℕ) := [(17984988,5),(17985034,3),(17985097,3),(17985148,3),(17985162,11),(17985220,3),(17985265,3),(17985318,5),(17985349,3),(17985403,3),(17985454,3),(17985517,3),(17985552,7),(17985612,7),(17985663,5),(17985718,3),(17985775,3),(17985838,3),(17985898,3),(17985909,5)]
private theorem part121 (prev : WindowThrough 4294967296 1206953455910873) : WindowThrough 4294967296 1207018215964673 :=
  gridWindow_sound (e:=25) data121 1206953455910873 prev (by decide +kernel)
private theorem p122 : Nat.Prime 1207018215964669 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 67, 20549, 73057883]},.lucas {root := 2, primeFactors := [2, 11, 467]},.lucas {root := 2, primeFactors := [2, 191, 191251]},.lucas {root := 10, primeFactors := [2, 3, 5, 17]}])
private theorem part122 (prev : WindowThrough 4294967296 1207018215964673) : WindowThrough 4294967296 1207022510931965 :=
  single_window_step p122 ⟨603509107982334,by decide⟩ (by decide) prev
private def data123 : List (ℕ × ℕ) := [(17986012,3),(17986063,3),(17986098,5),(17986147,3),(17986168,3),(17986213,3),(17986252,3),(17986290,11),(17986329,5),(17986389,5),(17986420,3),(17986455,7),(17986510,3),(17986573,3),(17986597,3),(17986657,3),(17986705,3)]
private theorem part123 (prev : WindowThrough 4294967296 1207022510931965) : WindowThrough 4294967296 1207071634620417 :=
  gridWindow_sound (e:=25) data123 1207022510931965 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1203591905804289) : WindowThrough 4294967296 1207071634620417 := part123 (part122 (part121 (part120 (part119 (part118 (part117 (part116 (part115 (part114 (part113 (part112 (part111 (part110 (part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors055
