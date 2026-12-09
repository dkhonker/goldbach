import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors035
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(16891780,3),(16891840,3),(16891899,5),(16891959,5),(16892022,19),(16892067,7),(16892128,3),(16892182,3),(16892227,3),(16892284,3),(16892338,3),(16892368,3),(16892425,3),(16892458,3)]
private theorem part0 (prev : WindowThrough 4294967296 1133588435173377) : WindowThrough 4294967296 1133637961515009 :=
  gridWindow_sound (e:=25) data0 1133588435173377 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1133637961515001 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 2251, 33574351]},.lucas {root := 7, primeFactors := [2, 3, 5]},.lucas {root := 6, primeFactors := [2, 3, 5, 223829]},.lucas {root := 2, primeFactors := [2, 11, 5087]},.lucas {root := 5, primeFactors := [2, 2543]},.lucas {root := 5, primeFactors := [2, 31, 41]}])
private theorem part1 (prev : WindowThrough 4294967296 1133637961515009) : WindowThrough 4294967296 1133642256482297 :=
  single_window_step p1 ⟨566818980757500,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(16892577,23),(16892604,5)]
private theorem part2 (prev : WindowThrough 4294967296 1133642256482297) : WindowThrough 4294967296 1133647759409153 :=
  gridWindow_sound (e:=25) data2 1133642256482297 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1133647759409149 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 4051, 36011, 215863]},.lucas {root := 10, primeFactors := [2, 3, 5]},.lucas {root := 2, primeFactors := [2, 5, 13, 277]},.lucas {root := 3, primeFactors := [2, 3, 35977]},.lucas {root := 10, primeFactors := [2, 3, 1499]},.lucas {root := 2, primeFactors := [2, 7, 107]}])
private theorem part3 (prev : WindowThrough 4294967296 1133647759409153) : WindowThrough 4294967296 1133652054376445 :=
  single_window_step p3 ⟨566823879704574,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(16892719,3),(16892778,5),(16892823,5),(16892884,3),(16892943,5),(16892982,7),(16893043,3),(16893103,3),(16893132,7),(16893180,7),(16893237,7),(16893283,3),(16893340,3),(16893393,5),(16893442,3),(16893505,3),(16893549,5),(16893612,7),(16893639,5),(16893688,3),(16893730,3),(16893780,7),(16893813,5)]
private theorem part4 (prev : WindowThrough 4294967296 1133652054376445) : WindowThrough 4294967296 1133728894025729 :=
  gridWindow_sound (e:=25) data4 1133652054376445 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1133728894025671 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 5, 227, 166480013807]},.lucas {root := 5, primeFactors := [2, 31, 757, 3547109]},.lucas {root := 2, primeFactors := [2, 886777]},.lucas {root := 7, primeFactors := [2, 3, 11, 3359]},.lucas {root := 11, primeFactors := [2, 23, 73]}])
private theorem part5 (prev : WindowThrough 4294967296 1133728894025729) : WindowThrough 4294967296 1133733188992967 :=
  single_window_step p5 ⟨566864447012835,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(16893934,3),(16893988,3),(16894018,3),(16894074,5),(16894132,3),(16894173,5),(16894233,5),(16894255,3),(16894314,5),(16894377,7),(16894429,3),(16894459,3),(16894509,5),(16894527,11),(16894590,13),(16894644,5),(16894704,5),(16894747,3),(16894800,43),(16894843,3),(16894905,11),(16894948,3),(16895008,3),(16895070,7),(16895110,3),(16895140,3),(16895179,3),(16895238,5),(16895278,3),(16895320,3),(16895377,3),(16895439,5),(16895490,7),(16895547,7),(16895608,3),(16895662,3),(16895724,5),(16895763,5)]
private theorem part6 (prev : WindowThrough 4294967296 1133733188992967) : WindowThrough 4294967296 1133859756310529 :=
  gridWindow_sound (e:=25) data6 1133733188992967 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1133859756310471 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 7, 1799777390969]},.lucas {root := 3, primeFactors := [2, 224972173871]},.lucas {root := 11, primeFactors := [2, 5, 19, 173, 1229, 5569]},.lucas {root := 2, primeFactors := [2, 307]},.lucas {root := 13, primeFactors := [2, 3, 29]}])
private theorem part7 (prev : WindowThrough 4294967296 1133859756310529) : WindowThrough 4294967296 1133864051277767 :=
  single_window_step p7 ⟨566929878155235,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(16895890,3),(16895935,3),(16895985,7),(16896033,5),(16896085,3),(16896147,13),(16896169,3),(16896222,11),(16896282,7),(16896340,3),(16896399,5),(16896438,5),(16896478,3),(16896540,7),(16896594,5),(16896652,3),(16896715,3),(16896750,7),(16896804,5),(16896867,7),(16896918,5),(16896979,3),(16897038,5),(16897093,3),(16897119,5),(16897180,3),(16897240,3),(16897297,3),(16897350,7),(16897399,3),(16897453,3),(16897485,7),(16897537,3),(16897555,3),(16897615,3),(16897675,3),(16897737,7),(16897794,5),(16897828,3),(16897888,3),(16897947,7),(16898010,7),(16898059,3),(16898112,13),(16898164,3),(16898193,5),(16898254,3),(16898307,11),(16898359,3),(16898413,3),(16898452,3),(16898512,3),(16898563,3),(16898623,3),(16898665,3),(16898710,3),(16898770,3),(16898815,3),(16898857,3),(16898917,3),(16898970,7),(16899019,3),(16899078,5),(16899135,7)]
private theorem part8 (prev : WindowThrough 4294967296 1133864051277767) : WindowThrough 4294967296 1134086047399937 :=
  gridWindow_sound (e:=25) data8 1133864051277767 prev (by decide +kernel)
private def data9 : List (ℕ × ℕ) := [(16899190,3),(16899247,3),(16899292,3),(16899348,5),(16899399,5),(16899450,7),(16899465,13),(16899525,11),(16899550,3),(16899610,3),(16899654,5),(16899708,5),(16899747,7),(16899802,3),(16899865,3),(16899924,5),(16899987,11),(16900023,5),(16900075,3),(16900135,3),(16900183,3),(16900215,7),(16900278,5),(16900338,5),(16900390,3),(16900453,3),(16900492,3),(16900555,3),(16900590,11)]
private theorem part9 (prev : WindowThrough 4294967296 1134086047399937) : WindowThrough 4294967296 1134183690797057 :=
  gridWindow_sound (e:=25) data9 1134086047399937 prev (by decide +kernel)
private theorem p10 : Nat.Prime 1134183690797021 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 234007, 242339693]},.lucas {root := 7, primeFactors := [2, 3, 43, 907]},.lucas {root := 2, primeFactors := [2, 7, 17, 257, 283]}])
private theorem part10 (prev : WindowThrough 4294967296 1134183690797057) : WindowThrough 4294967296 1134187985764317 :=
  single_window_step p10 ⟨567091845398510,by decide⟩ (by decide) prev
private def data11 : List (ℕ × ℕ) := [(16900702,3),(16900752,7),(16900785,13),(16900842,11),(16900867,3),(16900927,3),(16900990,3),(16901040,11),(16901073,5),(16901130,7),(16901182,3),(16901223,5),(16901259,5),(16901320,3),(16901373,5),(16901425,3),(16901467,3),(16901500,3),(16901562,17),(16901614,3),(16901635,3),(16901697,7),(16901709,5),(16901772,11),(16901808,5)]
private theorem part11 (prev : WindowThrough 4294967296 1134187985764317) : WindowThrough 4294967296 1134265429393409 :=
  gridWindow_sound (e:=25) data11 1134187985764317 prev (by decide +kernel)
private theorem p12 : Nat.Prime 1134265429393403 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 567132714696701]},.lucas {root := 2, primeFactors := [2, 5, 5671327146967]},.lucas {root := 11, primeFactors := [2, 3, 13, 137, 281, 629567]},.lucas {root := 5, primeFactors := [2, 7, 193, 233]}])
private theorem part12 (prev : WindowThrough 4294967296 1134265429393409) : WindowThrough 4294967296 1134269724360699 :=
  single_window_step p12 ⟨567132714696701,by decide⟩ (by decide) prev
private def data13 : List (ℕ × ℕ) := [(16901934,5),(16901989,3),(16902027,17),(16902088,3),(16902123,5),(16902165,11),(16902222,7),(16902283,3),(16902333,5),(16902379,3),(16902433,3),(16902484,3),(16902547,3),(16902570,11),(16902619,3),(16902669,5),(16902718,3)]
private theorem part13 (prev : WindowThrough 4294967296 1134269724360699) : WindowThrough 4294967296 1134326498459649 :=
  gridWindow_sound (e:=25) data13 1134269724360699 prev (by decide +kernel)
private theorem p14 : Nat.Prime 1134326498459549 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 41, 521, 13275671767]},.lucas {root := 3, primeFactors := [2, 3, 7, 1381, 228883]},.lucas {root := 2, primeFactors := [2, 3, 5, 23]},.lucas {root := 2, primeFactors := [2, 3, 37, 1031]},.lucas {root := 14, primeFactors := [2, 5, 103]}])
private theorem part14 (prev : WindowThrough 4294967296 1134326498459649) : WindowThrough 4294967296 1134330793426845 :=
  single_window_step p14 ⟨567163249229774,by decide⟩ (by decide) prev
private def data15 : List (ℕ × ℕ) := [(16902834,5),(16902868,3)]
private theorem part15 (prev : WindowThrough 4294967296 1134330793426845) : WindowThrough 4294967296 1134336564789249 :=
  gridWindow_sound (e:=25) data15 1134330793426845 prev (by decide +kernel)
private theorem p16 : Nat.Prime 1134336564789209 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 11, 53, 317, 767227441]},.lucas {root := 13, primeFactors := [2, 3, 5, 7, 456683]},.lucas {root := 2, primeFactors := [2, 228341]},.lucas {root := 2, primeFactors := [2, 5, 7, 233]}])
private theorem part16 (prev : WindowThrough 4294967296 1134336564789249) : WindowThrough 4294967296 1134340859756505 :=
  single_window_step p16 ⟨567168282394604,by decide⟩ (by decide) prev
private def data17 : List (ℕ × ℕ) := [(16902987,7),(16903033,3),(16903069,3),(16903119,5),(16903158,5)]
private theorem part17 (prev : WindowThrough 4294967296 1134340859756505) : WindowThrough 4294967296 1134356026359809 :=
  gridWindow_sound (e:=25) data17 1134340859756505 prev (by decide +kernel)
private theorem p18 : Nat.Prime 1134356026359707 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 47, 71, 8945602151]},.lucas {root := 13, primeFactors := [2, 5, 67, 139, 19211]},.lucas {root := 6, primeFactors := [2, 5, 17, 113]}])
private theorem part18 (prev : WindowThrough 4294967296 1134356026359809) : WindowThrough 4294967296 1134360321327003 :=
  single_window_step p18 ⟨567178013179853,by decide⟩ (by decide) prev
private def data19 : List (ℕ × ℕ) := [(16903282,3),(16903335,7),(16903384,3),(16903419,5),(16903480,3),(16903533,5),(16903579,3),(16903639,3),(16903698,5),(16903755,7),(16903809,5),(16903872,13),(16903935,13),(16903987,3),(16904043,5),(16904103,5),(16904148,5),(16904197,3),(16904247,7),(16904308,3),(16904364,5),(16904407,3),(16904467,3),(16904518,3),(16904569,3),(16904632,3),(16904692,3),(16904755,3),(16904793,5),(16904835,7),(16904874,5)]
private theorem part19 (prev : WindowThrough 4294967296 1134360321327003) : WindowThrough 4294967296 1134471185170433 :=
  gridWindow_sound (e:=25) data19 1134360321327003 prev (by decide +kernel)
private theorem p20 : Nat.Prime 1134471185170423 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 11, 2287487, 7514341]},.lucas {root := 5, primeFactors := [2, 17, 19, 3541]},.lucas {root := 7, primeFactors := [2, 3, 5, 59]},.lucas {root := 2, primeFactors := [2, 3, 5, 17, 53, 139]}])
private theorem part20 (prev : WindowThrough 4294967296 1134471185170433) : WindowThrough 4294967296 1134475480137719 :=
  single_window_step p20 ⟨567235592585211,by decide⟩ (by decide) prev
private def data21 : List (ℕ × ℕ) := [(16905000,11),(16905058,3),(16905118,3),(16905163,3),(16905225,7),(16905277,3),(16905318,5),(16905379,3),(16905417,7),(16905475,3),(16905507,7),(16905547,3),(16905597,11),(16905660,11),(16905714,5),(16905760,3),(16905808,3)]
private theorem part21 (prev : WindowThrough 4294967296 1134475480137719) : WindowThrough 4294967296 1134533864849409 :=
  gridWindow_sound (e:=25) data21 1134475480137719 prev (by decide +kernel)
private theorem p22 : Nat.Prime 1134533864849381 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 59, 3889, 247227919]},.lucas {root := 11, primeFactors := [2, 3]},.lucas {root := 3, primeFactors := [2, 3, 7, 337, 17467]},.lucas {root := 3, primeFactors := [2, 3, 41, 71]}])
private theorem part22 (prev : WindowThrough 4294967296 1134533864849409) : WindowThrough 4294967296 1134538159816677 :=
  single_window_step p22 ⟨567266932424690,by decide⟩ (by decide) prev
private def data23 : List (ℕ × ℕ) := [(16905889,3)]
private theorem part23 (prev : WindowThrough 4294967296 1134538159816677) : WindowThrough 4294967296 1134539300667393 :=
  gridWindow_sound (e:=25) data23 1134538159816677 prev (by decide +kernel)
private theorem p24 : Nat.Prime 1134539300667323 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 409, 2683, 46995133]},.lucas {root := 2, primeFactors := [2, 3, 149]},.lucas {root := 5, primeFactors := [2, 3, 19, 31, 61, 109]}])
private theorem part24 (prev : WindowThrough 4294967296 1134539300667393) : WindowThrough 4294967296 1134543595634619 :=
  single_window_step p24 ⟨567269650333661,by decide⟩ (by decide) prev
private def data25 : List (ℕ × ℕ) := [(16906003,3),(16906059,5),(16906122,11),(16906180,3),(16906233,5),(16906285,3),(16906339,3),(16906393,3),(16906450,3),(16906465,3)]
private theorem part25 (prev : WindowThrough 4294967296 1134543595634619) : WindowThrough 4294967296 1134577955373057 :=
  gridWindow_sound (e:=25) data25 1134543595634619 prev (by decide +kernel)
private theorem p26 : Nat.Prime 1134577955373043 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 17, 67, 107, 1551585059]},.lucas {root := 2, primeFactors := [2, 41, 18921769]},.lucas {root := 7, primeFactors := [2, 3, 167, 4721]},.lucas {root := 6, primeFactors := [2, 5, 59]}])
private theorem part26 (prev : WindowThrough 4294967296 1134577955373057) : WindowThrough 4294967296 1134582250340339 :=
  single_window_step p26 ⟨567288977686521,by decide⟩ (by decide) prev
private def data27 : List (ℕ × ℕ) := [(16906575,13),(16906627,3),(16906675,3),(16906719,5),(16906782,7),(16906833,5),(16906890,17),(16906953,5),(16906978,3)]
private theorem part27 (prev : WindowThrough 4294967296 1134582250340339) : WindowThrough 4294967296 1134612382220289 :=
  gridWindow_sound (e:=25) data27 1134582250340339 prev (by decide +kernel)
private theorem p28 : Nat.Prime 1134612382220269 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 89, 169909, 893227]},.lucas {root := 2, primeFactors := [2, 3, 14159]},.lucas {root := 13, primeFactors := [2, 7079]},.lucas {root := 7, primeFactors := [2, 3539]},.lucas {root := 2, primeFactors := [2, 29, 61]},.lucas {root := 2, primeFactors := [2, 3, 41, 3631]},.lucas {root := 15, primeFactors := [2, 3, 5, 11]}])
private theorem part28 (prev : WindowThrough 4294967296 1134612382220289) : WindowThrough 4294967296 1134616677187565 :=
  single_window_step p28 ⟨567306191110134,by decide⟩ (by decide) prev
private def data29 : List (ℕ × ℕ) := [(16907089,3),(16907148,5),(16907197,3),(16907232,11),(16907293,3)]
private theorem part29 (prev : WindowThrough 4294967296 1134616677187565) : WindowThrough 4294967296 1134633521512449 :=
  gridWindow_sound (e:=25) data29 1134616677187565 prev (by decide +kernel)
private theorem p30 : Nat.Prime 1134633521512373 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 7, 89, 455310401891]},.lucas {root := 2, primeFactors := [2, 5, 23, 16193, 122251]},.lucas {root := 5, primeFactors := [2, 11, 23]},.lucas {root := 3, primeFactors := [2, 3, 5, 163]}])
private theorem part30 (prev : WindowThrough 4294967296 1134633521512449) : WindowThrough 4294967296 1134637816479669 :=
  single_window_step p30 ⟨567316760756186,by decide⟩ (by decide) prev
private def data31 : List (ℕ × ℕ) := [(16907410,3),(16907449,3),(16907482,3),(16907515,3),(16907577,7),(16907619,5),(16907668,3)]
private theorem part31 (prev : WindowThrough 4294967296 1134637816479669) : WindowThrough 4294967296 1134658687336449 :=
  gridWindow_sound (e:=25) data31 1134637816479669 prev (by decide +kernel)
private theorem p32 : Nat.Prime 1134658687336403 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 61, 9300481043741]},.lucas {root := 3, primeFactors := [2, 5, 17, 31, 113, 7808837]},.lucas {root := 2, primeFactors := [2, 7, 39841]},.lucas {root := 31, primeFactors := [2, 3, 5, 83]}])
private theorem part32 (prev : WindowThrough 4294967296 1134658687336449) : WindowThrough 4294967296 1134662982303699 :=
  single_window_step p32 ⟨567329343668201,by decide⟩ (by decide) prev
private def data33 : List (ℕ × ℕ) := [(16907773,3),(16907835,13),(16907878,3),(16907929,3),(16907989,3),(16908048,5),(16908090,7),(16908142,3),(16908199,3),(16908259,3),(16908318,5),(16908373,3),(16908384,5),(16908439,3),(16908495,19),(16908555,13),(16908607,3),(16908670,3),(16908724,3),(16908787,3),(16908825,7),(16908870,17),(16908930,7),(16908993,5),(16909048,3),(16909110,7),(16909164,5),(16909189,3),(16909237,3),(16909293,5),(16909354,3),(16909369,3),(16909420,3),(16909477,3),(16909533,5),(16909575,7),(16909612,3)]
private theorem part33 (prev : WindowThrough 4294967296 1134662982303699) : WindowThrough 4294967296 1134789146968065 :=
  gridWindow_sound (e:=25) data33 1134662982303699 prev (by decide +kernel)
private theorem p34 : Nat.Prime 1134789146968051 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 7, 22277, 16171411]},.lucas {root := 2, primeFactors := [2, 5569]},.lucas {root := 13, primeFactors := [2, 3, 29]},.lucas {root := 2, primeFactors := [2, 3, 5, 539047]},.lucas {root := 6, primeFactors := [2, 3, 29947]},.lucas {root := 3, primeFactors := [2, 3, 7, 23, 31]}])
private theorem part34 (prev : WindowThrough 4294967296 1134789146968065) : WindowThrough 4294967296 1134793441935347 :=
  single_window_step p34 ⟨567394573484025,by decide⟩ (by decide) prev
private def data35 : List (ℕ × ℕ) := [(16909732,3),(16909782,7),(16909815,19),(16909854,5),(16909902,13),(16909963,3),(16910007,13),(16910068,3),(16910118,5),(16910148,5),(16910184,5),(16910238,5),(16910292,11),(16910355,31),(16910407,3),(16910457,7),(16910518,3),(16910580,7),(16910617,3),(16910674,3),(16910733,5),(16910769,5),(16910814,5),(16910868,5),(16910893,3),(16910932,3),(16910989,3),(16911052,3),(16911103,3),(16911154,3)]
private theorem part35 (prev : WindowThrough 4294967296 1134793441935347) : WindowThrough 4294967296 1134892628836353 :=
  gridWindow_sound (e:=25) data35 1134793441935347 prev (by decide +kernel)
private theorem p36 : Nat.Prime 1134892628836313 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 133253, 1064603263]},.lucas {root := 2, primeFactors := [2, 7, 4759]},.lucas {root := 3, primeFactors := [2, 3, 13, 61]},.lucas {root := 3, primeFactors := [2, 3, 53, 103, 32503]},.lucas {root := 3, primeFactors := [2, 3, 5417]},.lucas {root := 3, primeFactors := [2, 677]}])
private theorem part36 (prev : WindowThrough 4294967296 1134892628836353) : WindowThrough 4294967296 1134896923803609 :=
  single_window_step p36 ⟨567446314418156,by decide⟩ (by decide) prev
private def data37 : List (ℕ × ℕ) := [(16911244,3),(16911297,7),(16911357,7),(16911420,7),(16911477,13),(16911540,11),(16911594,5),(16911630,7),(16911687,11),(16911745,3),(16911805,3),(16911847,3),(16911894,5),(16911948,5),(16911993,5),(16912045,3),(16912069,3),(16912123,3),(16912183,3),(16912228,3),(16912287,17),(16912302,7),(16912360,3),(16912413,5),(16912464,5),(16912518,5),(16912560,11),(16912612,3),(16912633,3),(16912695,11),(16912744,3),(16912773,5),(16912813,3),(16912867,3),(16912917,13),(16912963,3),(16913025,7),(16913079,5),(16913128,3),(16913157,11),(16913220,11),(16913283,5),(16913344,3),(16913379,5),(16913424,5),(16913473,3)]
private theorem part37 (prev : WindowThrough 4294967296 1134896923803609) : WindowThrough 4294967296 1135048254291969 :=
  gridWindow_sound (e:=25) data37 1134896923803609 prev (by decide +kernel)
private theorem p38 : Nat.Prime 1135048254291949 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 40597, 43691, 53327]},.lucas {root := 2, primeFactors := [2, 3, 17, 199]},.lucas {root := 6, primeFactors := [2, 5, 17, 257]},.lucas {root := 5, primeFactors := [2, 7, 13, 293]}])
private theorem part38 (prev : WindowThrough 4294967296 1135048254291969) : WindowThrough 4294967296 1135052549259245 :=
  single_window_step p38 ⟨567524127145974,by decide⟩ (by decide) prev
private def data39 : List (ℕ × ℕ) := [(16913598,5),(16913655,7),(16913698,3),(16913737,3),(16913799,5),(16913862,17),(16913908,3),(16913964,5),(16914015,11),(16914075,7),(16914099,5),(16914150,7),(16914193,3),(16914253,3),(16914274,3),(16914337,3),(16914397,3),(16914454,3),(16914489,5),(16914534,5),(16914597,13),(16914649,3),(16914708,5),(16914757,3),(16914813,5),(16914865,3),(16914907,3),(16914967,3),(16915027,3),(16915065,11),(16915114,3),(16915158,5),(16915198,3),(16915248,5),(16915297,3),(16915353,5),(16915402,3),(16915453,3),(16915503,5),(16915545,7)]
private theorem part39 (prev : WindowThrough 4294967296 1135052549259245) : WindowThrough 4294967296 1135187303858177 :=
  gridWindow_sound (e:=25) data39 1135052549259245 prev (by decide +kernel)
private theorem p40 : Nat.Prime 1135187303858131 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 139, 1861, 1901, 76949]},.lucas {root := 2, primeFactors := [2, 3, 5, 31]},.lucas {root := 2, primeFactors := [2, 5, 19]},.lucas {root := 2, primeFactors := [2, 19237]},.lucas {root := 2, primeFactors := [2, 3, 7, 229]}])
private theorem part40 (prev : WindowThrough 4294967296 1135187303858177) : WindowThrough 4294967296 1135191598825427 :=
  single_window_step p40 ⟨567593651929065,by decide⟩ (by decide) prev
private def data41 : List (ℕ × ℕ) := [(16915669,3),(16915698,5),(16915758,5),(16915807,3),(16915830,7)]
private theorem part41 (prev : WindowThrough 4294967296 1135191598825427) : WindowThrough 4294967296 1135206429884417 :=
  gridWindow_sound (e:=25) data41 1135191598825427 prev (by decide +kernel)
private theorem p42 : Nat.Prime 1135206429884347 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 233, 812021766727]},.lucas {root := 3, primeFactors := [2, 3, 17, 7960997713]},.lucas {root := 10, primeFactors := [2, 3, 53, 3129323]},.lucas {root := 2, primeFactors := [2, 7, 107, 2089]},.lucas {root := 7, primeFactors := [2, 3, 29]}])
private theorem part42 (prev : WindowThrough 4294967296 1135206429884417) : WindowThrough 4294967296 1135210724851643 :=
  single_window_step p42 ⟨567603214942173,by decide⟩ (by decide) prev
private def data43 : List (ℕ × ℕ) := [(16915947,13),(16915992,11),(16916053,3),(16916115,13)]
private theorem part43 (prev : WindowThrough 4294967296 1135210724851643) : WindowThrough 4294967296 1135225555910657 :=
  gridWindow_sound (e:=25) data43 1135210724851643 prev (by decide +kernel)
private theorem p44 : Nat.Prime 1135225555910651 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 62723, 361980631]},.lucas {root := 2, primeFactors := [2, 11, 2851]},.lucas {root := 2, primeFactors := [2, 3, 5, 19]},.lucas {root := 3, primeFactors := [2, 3, 5, 11, 307, 397]}])
private theorem part44 (prev : WindowThrough 4294967296 1135225555910657) : WindowThrough 4294967296 1135229850877947 :=
  single_window_step p44 ⟨567612777955325,by decide⟩ (by decide) prev
private def data45 : List (ℕ × ℕ) := [(16916230,3),(16916287,3),(16916350,3),(16916397,7),(16916460,7),(16916503,3),(16916559,5),(16916608,3),(16916638,3),(16916685,11),(16916718,5),(16916767,3),(16916820,7),(16916875,3),(16916922,7),(16916979,5),(16917042,19),(16917103,3),(16917160,3),(16917217,3),(16917253,3)]
private theorem part45 (prev : WindowThrough 4294967296 1135229850877947) : WindowThrough 4294967296 1135301925797889 :=
  gridWindow_sound (e:=25) data45 1135229850877947 prev (by decide +kernel)
private theorem p46 : Nat.Prime 1135301925797869 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 17, 29, 83, 27281, 84751]},.lucas {root := 6, primeFactors := [2, 5, 11, 31]},.lucas {root := 6, primeFactors := [2, 3, 5, 113]}])
private theorem part46 (prev : WindowThrough 4294967296 1135301925797889) : WindowThrough 4294967296 1135306220765165 :=
  single_window_step p46 ⟨567650962898934,by decide⟩ (by decide) prev
private def data47 : List (ℕ × ℕ) := [(16917372,7),(16917417,13),(16917454,3)]
private theorem part47 (prev : WindowThrough 4294967296 1135306220765165) : WindowThrough 4294967296 1135315414679553 :=
  gridWindow_sound (e:=25) data47 1135306220765165 prev (by decide +kernel)
private theorem p48 : Nat.Prime 1135315414679519 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 29, 1429, 13697973199]},.lucas {root := 6, primeFactors := [2, 3, 7, 17]},.lucas {root := 3, primeFactors := [2, 3, 7, 13, 1063, 7867]},.lucas {root := 3, primeFactors := [2, 3, 59]},.lucas {root := 3, primeFactors := [2, 3, 19, 23]}])
private theorem part48 (prev : WindowThrough 4294967296 1135315414679553) : WindowThrough 4294967296 1135319709646815 :=
  single_window_step p48 ⟨567657707339759,by decide⟩ (by decide) prev
private def data49 : List (ℕ × ℕ) := [(16917580,3),(16917607,3),(16917669,5),(16917712,3)]
private theorem part49 (prev : WindowThrough 4294967296 1135319709646815) : WindowThrough 4294967296 1135332728766465 :=
  gridWindow_sound (e:=25) data49 1135319709646815 prev (by decide +kernel)
private theorem p50 : Nat.Prime 1135332728766407 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 37, 3459917, 4434307]},.lucas {root := 2, primeFactors := [2, 864979]},.lucas {root := 3, primeFactors := [2, 3, 144163]},.lucas {root := 3, primeFactors := [2, 3, 8009]},.lucas {root := 3, primeFactors := [2, 7, 11, 13]},.lucas {root := 2, primeFactors := [2, 3, 739051]},.lucas {root := 2, primeFactors := [2, 3, 5, 13, 379]}])
private theorem part50 (prev : WindowThrough 4294967296 1135332728766465) : WindowThrough 4294967296 1135337023733703 :=
  single_window_step p50 ⟨567666364383203,by decide⟩ (by decide) prev
private def data51 : List (ℕ × ℕ) := [(16917828,5),(16917883,3),(16917903,5),(16917964,3),(16918023,5),(16918075,3),(16918104,5),(16918150,3),(16918198,3),(16918257,13),(16918293,5)]
private theorem part51 (prev : WindowThrough 4294967296 1135337023733703) : WindowThrough 4294967296 1135371719016449 :=
  gridWindow_sound (e:=25) data51 1135337023733703 prev (by decide +kernel)
private theorem p52 : Nat.Prime 1135371719016407 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 23, 2063, 11964126947]},.lucas {root := 5, primeFactors := [2, 1031]},.lucas {root := 14, primeFactors := [2, 5, 103]},.lucas {root := 2, primeFactors := [2, 149, 761, 52757]},.lucas {root := 2, primeFactors := [2, 11, 109]}])
private theorem part52 (prev : WindowThrough 4294967296 1135371719016449) : WindowThrough 4294967296 1135376013983703 :=
  single_window_step p52 ⟨567685859508203,by decide⟩ (by decide) prev
private def data53 : List (ℕ × ℕ) := [(16918395,7),(16918458,5),(16918492,3),(16918539,5),(16918573,3),(16918629,5),(16918689,5),(16918747,3),(16918785,17),(16918845,13),(16918888,3),(16918917,7),(16918962,7)]
private theorem part53 (prev : WindowThrough 4294967296 1135376013983703) : WindowThrough 4294967296 1135416614846465 :=
  gridWindow_sound (e:=25) data53 1135376013983703 prev (by decide +kernel)
private theorem p54 : Nat.Prime 1135416614846441 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 178639, 158898199]},.lucas {root := 3, primeFactors := [2, 3, 19, 1567]},.lucas {root := 3, primeFactors := [2, 3, 29]},.lucas {root := 3, primeFactors := [2, 3, 26483033]},.lucas {root := 3, primeFactors := [2, 29, 211, 541]}])
private theorem part54 (prev : WindowThrough 4294967296 1135416614846465) : WindowThrough 4294967296 1135420909813737 :=
  single_window_step p54 ⟨567708307423220,by decide⟩ (by decide) prev
private def data55 : List (ℕ × ℕ) := [(16919064,5),(16919127,7),(16919188,3),(16919235,7),(16919290,3),(16919338,3),(16919389,3),(16919452,3),(16919485,3),(16919548,3),(16919563,3),(16919625,11),(16919682,7),(16919704,3),(16919767,3),(16919829,5),(16919892,7),(16919940,13),(16920003,5),(16920058,3),(16920117,7),(16920178,3),(16920225,11),(16920255,13),(16920310,3),(16920364,3)]
private theorem part55 (prev : WindowThrough 4294967296 1135420909813737) : WindowThrough 4294967296 1135510701473793 :=
  gridWindow_sound (e:=25) data55 1135420909813737 prev (by decide +kernel)
private theorem p56 : Nat.Prime 1135510701473737 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 2252997423559]},.lucas {root := 3, primeFactors := [2, 3, 7, 17880931933]},.lucas {root := 2, primeFactors := [2, 3, 1490077661]},.lucas {root := 2, primeFactors := [2, 5, 19, 47, 83431]},.lucas {root := 12, primeFactors := [2, 3, 5, 103]}])
private theorem part56 (prev : WindowThrough 4294967296 1135510701473793) : WindowThrough 4294967296 1135514996441033 :=
  single_window_step p56 ⟨567755350736868,by decide⟩ (by decide) prev
private def data57 : List (ℕ × ℕ) := [(16920487,3),(16920540,17),(16920588,5),(16920645,11),(16920703,3),(16920744,5)]
private theorem part57 (prev : WindowThrough 4294967296 1135514996441033) : WindowThrough 4294967296 1135536202842113 :=
  gridWindow_sound (e:=25) data57 1135514996441033 prev (by decide +kernel)
private theorem p58 : Nat.Prime 1135536202842029 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 33179, 658164341]},.lucas {root := 2, primeFactors := [2, 53, 313]},.lucas {root := 10, primeFactors := [2, 5, 32908217]},.lucas {root := 3, primeFactors := [2, 11, 23, 71, 229]}])
private theorem part58 (prev : WindowThrough 4294967296 1135536202842113) : WindowThrough 4294967296 1135540497809325 :=
  single_window_step p58 ⟨567768101421014,by decide⟩ (by decide) prev
private def data59 : List (ℕ × ℕ) := [(16920808,3)]
private theorem part59 (prev : WindowThrough 4294967296 1135540497809325) : WindowThrough 4294967296 1135540497809409 :=
  gridWindow_sound (e:=25) data59 1135540497809325 prev (by decide +kernel)
private theorem p60 : Nat.Prime 1135540497809381 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 13, 17, 73, 271, 12986383]},.lucas {root := 5, primeFactors := [2, 3, 47, 46051]},.lucas {root := 3, primeFactors := [2, 3, 5, 307]}])
private theorem part60 (prev : WindowThrough 4294967296 1135540497809409) : WindowThrough 4294967296 1135544792776677 :=
  single_window_step p60 ⟨567770248904690,by decide⟩ (by decide) prev
private def data61 : List (ℕ × ℕ) := [(16920925,3),(16920982,3),(16921029,5),(16921092,11),(16921153,3),(16921197,17),(16921257,7),(16921320,7),(16921369,3),(16921428,5),(16921488,5),(16921534,3),(16921575,13),(16921638,5),(16921692,7),(16921738,3),(16921797,7),(16921842,11),(16921897,3),(16921930,3),(16921992,7),(16922019,5),(16922082,11),(16922139,5),(16922193,5),(16922254,3),(16922317,3),(16922374,3),(16922430,11),(16922488,3),(16922544,5),(16922595,7),(16922658,5),(16922718,5),(16922733,5)]
private theorem part61 (prev : WindowThrough 4294967296 1135544792776677) : WindowThrough 4294967296 1135669682372609 :=
  gridWindow_sound (e:=25) data61 1135544792776677 prev (by decide +kernel)
private theorem p62 : Nat.Prime 1135669682372569 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 7, 6759938585551]},.lucas {root := 3, primeFactors := [2, 3, 5, 787, 57263351]},.lucas {root := 17, primeFactors := [2, 5, 313, 3659]},.lucas {root := 2, primeFactors := [2, 31, 59]}])
private theorem part62 (prev : WindowThrough 4294967296 1135669682372609) : WindowThrough 4294967296 1135673977339865 :=
  single_window_step p62 ⟨567834841186284,by decide⟩ (by decide) prev
private def data63 : List (ℕ × ℕ) := [(16922833,3)]
private theorem part63 (prev : WindowThrough 4294967296 1135673977339865) : WindowThrough 4294967296 1135676393259009 :=
  gridWindow_sound (e:=25) data63 1135673977339865 prev (by decide +kernel)
private theorem p64 : Nat.Prime 1135676393258999 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 349, 1123, 6491, 223207]},.lucas {root := 2, primeFactors := [2, 3, 11, 17]},.lucas {root := 2, primeFactors := [2, 5, 11, 59]},.lucas {root := 3, primeFactors := [2, 3, 37201]},.lucas {root := 7, primeFactors := [2, 3, 5, 31]}])
private theorem part64 (prev : WindowThrough 4294967296 1135676393259009) : WindowThrough 4294967296 1135680688226295 :=
  single_window_step p64 ⟨567838196629499,by decide⟩ (by decide) prev
private def data65 : List (ℕ × ℕ) := [(16922902,3),(16922964,5),(16923003,5)]
private theorem part65 (prev : WindowThrough 4294967296 1135680688226295) : WindowThrough 4294967296 1135687801765889 :=
  gridWindow_sound (e:=25) data65 1135680688226295 prev (by decide +kernel)
private theorem p66 : Nat.Prime 1135687801765879 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 59, 39606884347]},.lucas {root := 2, primeFactors := [2, 3, 61, 139, 778529]},.lucas {root := 3, primeFactors := [2, 24329]},.lucas {root := 3, primeFactors := [2, 3041]},.lucas {root := 3, primeFactors := [2, 5, 19]}])
private theorem part66 (prev : WindowThrough 4294967296 1135687801765889) : WindowThrough 4294967296 1135692096733175 :=
  single_window_step p66 ⟨567843900882939,by decide⟩ (by decide) prev
private def data67 : List (ℕ × ℕ) := [(16923108,5),(16923159,5),(16923213,5),(16923267,7),(16923288,5),(16923342,19),(16923399,5),(16923459,5),(16923498,5),(16923543,5),(16923567,7),(16923610,3)]
private theorem part67 (prev : WindowThrough 4294967296 1135692096733175) : WindowThrough 4294967296 1135728536846337 :=
  gridWindow_sound (e:=25) data67 1135692096733175 prev (by decide +kernel)
private theorem p68 : Nat.Prime 1135728536846287 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 17, 1959253, 5683081]},.lucas {root := 5, primeFactors := [2, 3, 43, 3797]},.lucas {root := 2, primeFactors := [2, 13, 73]},.lucas {root := 14, primeFactors := [2, 3, 5, 13, 3643]},.lucas {root := 2, primeFactors := [2, 3, 607]}])
private theorem part68 (prev : WindowThrough 4294967296 1135728536846337) : WindowThrough 4294967296 1135732831813583 :=
  single_window_step p68 ⟨567864268423143,by decide⟩ (by decide) prev
private def data69 : List (ℕ × ℕ) := [(16923735,7),(16923790,3),(16923837,13),(16923885,17),(16923930,11),(16923987,7),(16924033,3),(16924072,3),(16924134,5),(16924197,7),(16924249,3),(16924275,7),(16924315,3),(16924357,3),(16924384,3),(16924432,3),(16924492,3),(16924545,7),(16924608,5),(16924662,13),(16924725,17),(16924750,3),(16924800,7),(16924842,7),(16924875,17),(16924935,11)]
private theorem part69 (prev : WindowThrough 4294967296 1135732831813583) : WindowThrough 4294967296 1135817456091137 :=
  gridWindow_sound (e:=25) data69 1135732831813583 prev (by decide +kernel)
private theorem p70 : Nat.Prime 1135817456091089 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 151, 1451, 323999393]},.lucas {root := 2, primeFactors := [2, 5, 29]},.lucas {root := 3, primeFactors := [2, 10124981]},.lucas {root := 2, primeFactors := [2, 5, 317, 1597]},.lucas {root := 11, primeFactors := [2, 3, 7, 19]}])
private theorem part70 (prev : WindowThrough 4294967296 1135817456091137) : WindowThrough 4294967296 1135821751058385 :=
  single_window_step p70 ⟨567908728045544,by decide⟩ (by decide) prev
private def data71 : List (ℕ × ℕ) := [(16925059,3),(16925098,3),(16925152,3),(16925205,7),(16925247,7),(16925280,7)]
private theorem part71 (prev : WindowThrough 4294967296 1135821751058385) : WindowThrough 4294967296 1135840608649217 :=
  gridWindow_sound (e:=25) data71 1135821751058385 prev (by decide +kernel)
private theorem p72 : Nat.Prime 1135840608649207 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 63102256036067]},.lucas {root := 2, primeFactors := [2, 13, 61, 233, 170759857]},.lucas {root := 10, primeFactors := [2, 3, 3557497]},.lucas {root := 5, primeFactors := [2, 3, 148229]},.lucas {root := 2, primeFactors := [2, 37057]},.lucas {root := 5, primeFactors := [2, 3, 193]}])
private theorem part72 (prev : WindowThrough 4294967296 1135840608649217) : WindowThrough 4294967296 1135844903616503 :=
  single_window_step p72 ⟨567920304324603,by decide⟩ (by decide) prev
private def data73 : List (ℕ × ℕ) := [(16925370,23),(16925433,5),(16925479,3),(16925542,3),(16925565,11),(16925628,5),(16925679,5),(16925727,11),(16925770,3),(16925793,5)]
private theorem part73 (prev : WindowThrough 4294967296 1135844903616503) : WindowThrough 4294967296 1135875035496449 :=
  gridWindow_sound (e:=25) data73 1135844903616503 prev (by decide +kernel)
private theorem p74 : Nat.Prime 1135875035496391 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 7, 5408928740459]},.lucas {root := 2, primeFactors := [2, 2704464370229]},.lucas {root := 2, primeFactors := [2, 19, 71, 501197993]},.lucas {root := 3, primeFactors := [2, 151, 414899]},.lucas {root := 2, primeFactors := [2, 11, 18859]},.lucas {root := 2, primeFactors := [2, 3, 7, 449]}])
private theorem part74 (prev : WindowThrough 4294967296 1135875035496449) : WindowThrough 4294967296 1135879330463687 :=
  single_window_step p74 ⟨567937517748195,by decide⟩ (by decide) prev
private def data75 : List (ℕ × ℕ) := [(16925920,3),(16925982,7),(16926024,5),(16926073,3),(16926109,3),(16926163,3),(16926225,7),(16926288,5),(16926324,5),(16926372,7),(16926420,11),(16926483,5),(16926528,5),(16926583,3),(16926633,5),(16926690,7),(16926742,3),(16926804,5),(16926867,11),(16926928,3),(16926987,19),(16927042,3),(16927080,11),(16927143,5),(16927200,7),(16927248,5),(16927299,5),(16927359,5),(16927402,3),(16927429,3),(16927492,3),(16927513,3),(16927575,11),(16927633,3),(16927668,5),(16927717,3),(16927779,5),(16927798,3)]
private theorem part75 (prev : WindowThrough 4294967296 1135879330463687) : WindowThrough 4294967296 1136009588768769 :=
  gridWindow_sound (e:=25) data75 1135879330463687 prev (by decide +kernel)
private theorem p76 : Nat.Prime 1136009588768713 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 19, 43, 1847, 497899]},.lucas {root := 5, primeFactors := [2, 13, 71]},.lucas {root := 2, primeFactors := [2, 3, 139, 199]}])
private theorem part76 (prev : WindowThrough 4294967296 1136009588768769) : WindowThrough 4294967296 1136013883736009 :=
  single_window_step p76 ⟨568004794384356,by decide⟩ (by decide) prev
private def data77 : List (ℕ × ℕ) := [(16927894,3),(16927933,3),(16927974,5),(16928029,3),(16928062,3),(16928118,5),(16928169,5),(16928232,11),(16928275,3),(16928328,5),(16928389,3),(16928449,3)]
private theorem part77 (prev : WindowThrough 4294967296 1136013883736009) : WindowThrough 4294967296 1136053276639233 :=
  gridWindow_sound (e:=25) data77 1136013883736009 prev (by decide +kernel)
private theorem p78 : Nat.Prime 1136053276639219 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 1181, 15731, 161771]},.lucas {root := 7, primeFactors := [2, 5, 59]},.lucas {root := 2, primeFactors := [2, 5, 11, 13]},.lucas {root := 6, primeFactors := [2, 5, 7, 2311]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 11]}])
private theorem part78 (prev : WindowThrough 4294967296 1136053276639233) : WindowThrough 4294967296 1136057571606515 :=
  single_window_step p78 ⟨568026638319609,by decide⟩ (by decide) prev
private def data79 : List (ℕ × ℕ) := [(16928545,3),(16928589,5)]
private theorem part79 (prev : WindowThrough 4294967296 1136057571606515) : WindowThrough 4294967296 1136062671880193 :=
  gridWindow_sound (e:=25) data79 1136057571606515 prev (by decide +kernel)
private theorem p80 : Nat.Prime 1136062671880153 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 47, 232081, 4339639]},.lucas {root := 14, primeFactors := [2, 3, 5, 967]},.lucas {root := 3, primeFactors := [2, 3, 19, 12689]},.lucas {root := 3, primeFactors := [2, 13, 61]}])
private theorem part80 (prev : WindowThrough 4294967296 1136062671880193) : WindowThrough 4294967296 1136066966847449 :=
  single_window_step p80 ⟨568031335940076,by decide⟩ (by decide) prev
private def data81 : List (ℕ × ℕ) := [(16928704,3),(16928758,3),(16928809,3),(16928832,7),(16928887,3),(16928947,3),(16928988,5),(16929048,5),(16929109,3),(16929117,13)]
private theorem part81 (prev : WindowThrough 4294967296 1136066966847449) : WindowThrough 4294967296 1136098105360385 :=
  gridWindow_sound (e:=25) data81 1136066966847449 prev (by decide +kernel)
private theorem p82 : Nat.Prime 1136098105360367 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 568049052680183]},.lucas {root := 5, primeFactors := [2, 9497, 133097, 224699]},.lucas {root := 3, primeFactors := [2, 1187]},.lucas {root := 2, primeFactors := [2, 593]},.lucas {root := 3, primeFactors := [2, 127, 131]},.lucas {root := 2, primeFactors := [2, 112349]},.lucas {root := 2, primeFactors := [2, 28087]},.lucas {root := 3, primeFactors := [2, 3, 31, 151]}])
private theorem part82 (prev : WindowThrough 4294967296 1136098105360385) : WindowThrough 4294967296 1136102400327663 :=
  single_window_step p82 ⟨568049052680183,by decide⟩ (by decide) prev
private def data83 : List (ℕ × ℕ) := [(16929238,3),(16929277,3),(16929340,3),(16929385,3),(16929433,3),(16929495,13),(16929537,13),(16929595,3),(16929634,3),(16929697,3),(16929753,5),(16929789,5),(16929847,3),(16929907,3),(16929957,13),(16930008,5),(16930054,3),(16930113,5),(16930152,7),(16930210,3),(16930272,13),(16930318,3),(16930350,7),(16930413,5),(16930468,3),(16930504,3),(16930539,5),(16930588,3),(16930642,3),(16930699,3),(16930752,11),(16930783,3),(16930840,3),(16930873,3),(16930935,13),(16930983,5),(16931020,3),(16931055,7),(16931110,3),(16931167,3)]
private theorem part83 (prev : WindowThrough 4294967296 1136102400327663) : WindowThrough 4294967296 1136235678531585 :=
  gridWindow_sound (e:=25) data83 1136102400327663 prev (by decide +kernel)
private theorem p84 : Nat.Prime 1136235678531571 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 173, 281, 259700921]},.lucas {root := 3, primeFactors := [2, 5, 6492523]},.lucas {root := 2, primeFactors := [2, 3, 523, 2069]},.lucas {root := 2, primeFactors := [2, 11, 47]}])
private theorem part84 (prev : WindowThrough 4294967296 1136235678531585) : WindowThrough 4294967296 1136239973498867 :=
  single_window_step p84 ⟨568117839265785,by decide⟩ (by decide) prev
private def data85 : List (ℕ × ℕ) := [(16931293,3),(16931329,3),(16931370,7),(16931427,19),(16931475,7)]
private theorem part85 (prev : WindowThrough 4294967296 1136239973498867) : WindowThrough 4294967296 1136256348061697 :=
  gridWindow_sound (e:=25) data85 1136239973498867 prev (by decide +kernel)
private theorem p86 : Nat.Prime 1136256348061669 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 94688029005139]},.lucas {root := 10, primeFactors := [2, 3, 43, 479, 255398653]},.lucas {root := 2, primeFactors := [2, 3, 281, 25247]},.lucas {root := 5, primeFactors := [2, 13, 971]}])
private theorem part86 (prev : WindowThrough 4294967296 1136256348061697) : WindowThrough 4294967296 1136260643028965 :=
  single_window_step p86 ⟨568128174030834,by decide⟩ (by decide) prev
private def data87 : List (ℕ × ℕ) := [(16931589,5),(16931629,3),(16931659,3),(16931718,5),(16931748,5)]
private theorem part87 (prev : WindowThrough 4294967296 1136260643028965) : WindowThrough 4294967296 1136274668781569 :=
  gridWindow_sound (e:=25) data87 1136260643028965 prev (by decide +kernel)
private theorem p88 : Nat.Prime 1136274668781559 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 157, 1951, 618265699]},.lucas {root := 3, primeFactors := [2, 3, 5, 13]},.lucas {root := 7, primeFactors := [2, 3, 103044283]},.lucas {root := 3, primeFactors := [2, 3, 11, 79, 19763]},.lucas {root := 2, primeFactors := [2, 41, 241]}])
private theorem part88 (prev : WindowThrough 4294967296 1136274668781569) : WindowThrough 4294967296 1136278963748855 :=
  single_window_step p88 ⟨568137334390779,by decide⟩ (by decide) prev
private def data89 : List (ℕ × ℕ) := [(16931854,3),(16931898,5),(16931938,3),(16931995,3),(16932045,7),(16932090,19),(16932138,5),(16932189,5),(16932220,3),(16932280,3),(16932343,3),(16932397,3),(16932454,3),(16932492,7),(16932538,3),(16932589,3),(16932604,3),(16932664,3),(16932727,3),(16932784,3),(16932832,3),(16932894,5),(16932957,11),(16933017,7),(16933063,3),(16933090,3),(16933135,3),(16933158,5),(16933203,5),(16933260,7),(16933314,5),(16933377,31),(16933435,3),(16933492,3),(16933542,7),(16933605,7),(16933650,11),(16933702,3),(16933762,3),(16933825,3),(16933878,5),(16933924,3),(16933984,3),(16934038,3),(16934073,5),(16934130,7),(16934184,5),(16934218,3),(16934263,3),(16934325,11),(16934353,3),(16934403,5),(16934457,7),(16934500,3),(16934563,3),(16934625,7),(16934652,29),(16934710,3),(16934745,11),(16934800,3),(16934844,5),(16934890,3),(16934929,3)]
private theorem part89 (prev : WindowThrough 4294967296 1136278963748855) : WindowThrough 4294967296 1136488142077953 :=
  gridWindow_sound (e:=25) data89 1136278963748855 prev (by decide +kernel)
private theorem p90 : Nat.Prime 1136488142077891 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 7, 23, 113, 2731, 108923]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 13]},.lucas {root := 2, primeFactors := [2, 11, 4951]},.lucas {root := 6, primeFactors := [2, 3, 5, 11]}])
private theorem part90 (prev : WindowThrough 4294967296 1136488142077953) : WindowThrough 4294967296 1136492437045187 :=
  single_window_step p90 ⟨568244071038945,by decide⟩ (by decide) prev
private def data91 : List (ℕ × ℕ) := [(16935033,5),(16935058,3)]
private theorem part91 (prev : WindowThrough 4294967296 1136492437045187) : WindowThrough 4294967296 1136496799121409 :=
  gridWindow_sound (e:=25) data91 1136492437045187 prev (by decide +kernel)
private theorem p92 : Nat.Prime 1136496799121401 := by primality (cert := .witnesses [.lucas {root := 34, primeFactors := [2, 3, 5, 128473, 4914551]},.lucas {root := 5, primeFactors := [2, 3, 53, 101]},.lucas {root := 22, primeFactors := [2, 5, 227, 433]}])
private theorem part92 (prev : WindowThrough 4294967296 1136496799121409) : WindowThrough 4294967296 1136501094088697 :=
  single_window_step p92 ⟨568248399560700,by decide⟩ (by decide) prev
private def data93 : List (ℕ × ℕ) := [(16935174,5),(16935187,3),(16935247,3),(16935307,3),(16935345,13)]
private theorem part93 (prev : WindowThrough 4294967296 1136501094088697) : WindowThrough 4294967296 1136516059365377 :=
  gridWindow_sound (e:=25) data93 1136501094088697 prev (by decide +kernel)
private theorem p94 : Nat.Prime 1136516059365331 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 7, 95419, 8102581]},.lucas {root := 3, primeFactors := [2, 3, 19, 31]},.lucas {root := 10, primeFactors := [2, 3, 5, 135043]},.lucas {root := 2, primeFactors := [2, 3, 71, 317]}])
private theorem part94 (prev : WindowThrough 4294967296 1136516059365377) : WindowThrough 4294967296 1136520354332627 :=
  single_window_step p94 ⟨568258029682665,by decide⟩ (by decide) prev
private def data95 : List (ℕ × ℕ) := [(16935468,5),(16935510,7),(16935559,3),(16935622,3),(16935678,5),(16935732,13),(16935787,3),(16935850,3),(16935907,3),(16935963,5),(16935990,7)]
private theorem part95 (prev : WindowThrough 4294967296 1136520354332627) : WindowThrough 4294967296 1136559344582657 :=
  gridWindow_sound (e:=25) data95 1136520354332627 prev (by decide +kernel)
private theorem p96 : Nat.Prime 1136559344582617 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 43, 1399, 17491, 45007]},.lucas {root := 13, primeFactors := [2, 3, 233]},.lucas {root := 3, primeFactors := [2, 3, 5, 11, 53]},.lucas {root := 3, primeFactors := [2, 3, 13, 577]}])
private theorem part96 (prev : WindowThrough 4294967296 1136559344582657) : WindowThrough 4294967296 1136563639549913 :=
  single_window_step p96 ⟨568279672291308,by decide⟩ (by decide) prev
private def data97 : List (ℕ × ℕ) := [(16936077,7),(16936138,3),(16936180,3),(16936243,3),(16936282,3),(16936345,3),(16936399,3),(16936447,3),(16936510,3),(16936539,5)]
private theorem part97 (prev : WindowThrough 4294967296 1136563639549913) : WindowThrough 4294967296 1136596187348993 :=
  gridWindow_sound (e:=25) data97 1136563639549913 prev (by decide +kernel)
private theorem p98 : Nat.Prime 1136596187348971 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 61, 109, 677, 8416663]},.lucas {root := 3, primeFactors := [2, 3, 607, 2311]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 11]}])
private theorem part98 (prev : WindowThrough 4294967296 1136596187348993) : WindowThrough 4294967296 1136600482316267 :=
  single_window_step p98 ⟨568298093674485,by decide⟩ (by decide) prev
private def data99 : List (ℕ × ℕ) := [(16936647,11)]
private theorem part99 (prev : WindowThrough 4294967296 1136600482316267) : WindowThrough 4294967296 1136603435106305 :=
  gridWindow_sound (e:=25) data99 1136600482316267 prev (by decide +kernel)
private theorem p100 : Nat.Prime 1136603435106301 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 7, 691, 27943, 28031]},.lucas {root := 5, primeFactors := [2, 3, 4657]},.lucas {root := 15, primeFactors := [2, 3, 97]},.lucas {root := 19, primeFactors := [2, 5, 2803]},.lucas {root := 2, primeFactors := [2, 3, 467]}])
private theorem part100 (prev : WindowThrough 4294967296 1136603435106305) : WindowThrough 4294967296 1136607730073597 :=
  single_window_step p100 ⟨568301717553150,by decide⟩ (by decide) prev
private def data101 : List (ℕ × ℕ) := [(16936765,3),(16936828,3),(16936885,3),(16936894,3),(16936950,11),(16936983,5),(16937038,3),(16937064,5),(16937112,7),(16937148,5),(16937193,5),(16937250,7),(16937298,5),(16937329,3),(16937364,5),(16937418,5),(16937455,3),(16937518,3),(16937565,7),(16937598,5),(16937644,3),(16937692,3),(16937754,5),(16937815,3),(16937853,5),(16937914,3),(16937974,3),(16938013,3),(16938075,13),(16938118,3),(16938172,3),(16938225,7),(16938282,7),(16938343,3),(16938399,5),(16938462,11),(16938520,3),(16938580,3),(16938628,3),(16938684,5),(16938732,11),(16938792,7),(16938852,13),(16938874,3),(16938930,7),(16938988,3),(16939020,17),(16939083,5),(16939143,5),(16939189,3),(16939219,3),(16939282,3),(16939342,3),(16939402,3),(16939444,3),(16939495,3),(16939542,7),(16939597,3),(16939609,3),(16939663,3),(16939723,3),(16939752,7),(16939812,7)]
private theorem part101 (prev : WindowThrough 4294967296 1136607730073597) : WindowThrough 4294967296 1136815834660865 :=
  gridWindow_sound (e:=25) data101 1136607730073597 prev (by decide +kernel)
private theorem p102 : Nat.Prime 1136815834660843 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 67, 20407, 19796429]},.lucas {root := 5, primeFactors := [2, 3, 19, 179]},.lucas {root := 2, primeFactors := [2, 4949107]},.lucas {root := 5, primeFactors := [2, 3, 853, 967]}])
private theorem part102 (prev : WindowThrough 4294967296 1136815834660865) : WindowThrough 4294967296 1136820129628139 :=
  single_window_step p102 ⟨568407917330421,by decide⟩ (by decide) prev
private def data103 : List (ℕ × ℕ) := [(16939933,3),(16939989,5),(16940023,3),(16940067,7),(16940118,5),(16940178,5),(16940235,7),(16940293,3),(16940352,23),(16940398,3),(16940452,3),(16940493,5),(16940529,5),(16940590,3),(16940652,7),(16940715,7),(16940778,5),(16940800,3),(16940860,3),(16940917,3),(16940967,7),(16941025,3),(16941079,3),(16941114,5),(16941177,7),(16941204,5),(16941264,5),(16941312,7)]
private theorem part103 (prev : WindowThrough 4294967296 1136820129628139) : WindowThrough 4294967296 1136916497956865 :=
  gridWindow_sound (e:=25) data103 1136820129628139 prev (by decide +kernel)
private theorem p104 : Nat.Prime 1136916497956847 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 2383, 33637, 7091813]},.lucas {root := 5, primeFactors := [2, 3, 397]},.lucas {root := 2, primeFactors := [2, 3, 2803]},.lucas {root := 2, primeFactors := [2, 3, 467]},.lucas {root := 2, primeFactors := [2, 7, 13, 19483]},.lucas {root := 2, primeFactors := [2, 3, 17, 191]}])
private theorem part104 (prev : WindowThrough 4294967296 1136916497956865) : WindowThrough 4294967296 1136920792924143 :=
  single_window_step p104 ⟨568458248978423,by decide⟩ (by decide) prev
private def data105 : List (ℕ × ℕ) := [(16941438,5),(16941478,3),(16941522,7),(16941583,3),(16941640,3),(16941703,3),(16941742,3),(16941805,3),(16941859,3),(16941919,3),(16941982,3),(16942023,5),(16942080,7),(16942134,5),(16942158,5)]
private theorem part105 (prev : WindowThrough 4294967296 1136920792924143) : WindowThrough 4294967296 1136973272055809 :=
  gridWindow_sound (e:=25) data105 1136920792924143 prev (by decide +kernel)
private theorem p106 : Nat.Prime 1136973272055799 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 359, 527842744687]},.lucas {root := 3, primeFactors := [2, 3, 3821, 7674587]},.lucas {root := 3, primeFactors := [2, 5, 191]},.lucas {root := 2, primeFactors := [2, 101, 37993]},.lucas {root := 10, primeFactors := [2, 3, 1583]},.lucas {root := 5, primeFactors := [2, 7, 113]}])
private theorem part106 (prev : WindowThrough 4294967296 1136973272055809) : WindowThrough 4294967296 1136977567023095 :=
  single_window_step p106 ⟨568486636027899,by decide⟩ (by decide) prev
private def data107 : List (ℕ × ℕ) := [(16942249,3),(16942303,3),(16942365,13),(16942417,3),(16942480,3),(16942537,3),(16942599,5),(16942642,3),(16942702,3),(16942738,3)]
private theorem part107 (prev : WindowThrough 4294967296 1136977567023095) : WindowThrough 4294967296 1137012195196929 :=
  gridWindow_sound (e:=25) data107 1136977567023095 prev (by decide +kernel)
private theorem p108 : Nat.Prime 1137012195196903 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 37, 53, 179209, 539233]},.lucas {root := 17, primeFactors := [2, 3, 19, 131]},.lucas {root := 10, primeFactors := [2, 3, 41, 137]}])
private theorem part108 (prev : WindowThrough 4294967296 1137012195196929) : WindowThrough 4294967296 1137016490164199 :=
  single_window_step p108 ⟨568506097598451,by decide⟩ (by decide) prev
private def data109 : List (ℕ × ℕ) := [(16942843,3),(16942905,11),(16942947,13),(16943002,3),(16943055,7),(16943104,3),(16943164,3),(16943227,3),(16943287,3),(16943340,7),(16943398,3)]
private theorem part109 (prev : WindowThrough 4294967296 1137016490164199) : WindowThrough 4294967296 1137056487047169 :=
  gridWindow_sound (e:=25) data109 1137016490164199 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1133588435173377) : WindowThrough 4294967296 1137056487047169 := part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors035
