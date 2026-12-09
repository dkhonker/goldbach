import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors038
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(17048535,13),(17048583,5)]
private theorem part0 (prev : WindowThrough 4294967296 1144109762871297) : WindowThrough 4294967296 1144115332907009 :=
  gridWindow_sound (e:=25) data0 1144109762871297 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1144115332907003 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 41, 488419, 1680407]},.lucas {root := 3, primeFactors := [2, 3, 7, 29, 401]},.lucas {root := 5, primeFactors := [2, 7, 13, 1319]},.lucas {root := 13, primeFactors := [2, 659]}])
private theorem part1 (prev : WindowThrough 4294967296 1144115332907009) : WindowThrough 4294967296 1144119627874299 :=
  single_window_step p1 ⟨572057666453501,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(17048703,5),(17048745,29),(17048787,11)]
private theorem part2 (prev : WindowThrough 4294967296 1144119627874299) : WindowThrough 4294967296 1144129023115265 :=
  gridWindow_sound (e:=25) data2 1144119627874299 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1144129023115259 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 17, 23, 281, 5206692499]},.lucas {root := 2, primeFactors := [2, 3, 7, 1579, 78511]},.lucas {root := 3, primeFactors := [2, 3, 263]},.lucas {root := 3, primeFactors := [2, 3, 5, 2617]},.lucas {root := 5, primeFactors := [2, 3, 109]}])
private theorem part3 (prev : WindowThrough 4294967296 1144129023115265) : WindowThrough 4294967296 1144133318082555 :=
  single_window_step p3 ⟨572064511557629,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(17048878,3)]
private theorem part4 (prev : WindowThrough 4294967296 1144133318082555) : WindowThrough 4294967296 1144135130021889 :=
  gridWindow_sound (e:=25) data4 1144133318082555 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1144135130021837 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 127, 137, 16439667941]},.lucas {root := 3, primeFactors := [2, 5, 10181, 80737]},.lucas {root := 2, primeFactors := [2, 5, 509]},.lucas {root := 7, primeFactors := [2, 3, 29]}])
private theorem part5 (prev : WindowThrough 4294967296 1144135130021889) : WindowThrough 4294967296 1144139424989133 :=
  single_window_step p5 ⟨572067565010918,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(17049004,3),(17049064,3),(17049118,3),(17049175,3),(17049237,13),(17049288,5),(17049325,3),(17049388,3),(17049447,11),(17049504,5),(17049564,5),(17049622,3),(17049663,5),(17049718,3),(17049778,3),(17049810,7),(17049868,3),(17049904,3),(17049960,7),(17050014,5)]
private theorem part6 (prev : WindowThrough 4294967296 1144139424989133) : WindowThrough 4294967296 1144211365691393 :=
  gridWindow_sound (e:=25) data6 1144139424989133 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1144211365691309 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 937, 305285849971]},.lucas {root := 2, primeFactors := [2, 3, 5, 113, 90054823]},.lucas {root := 5, primeFactors := [2, 3, 11, 13, 104959]},.lucas {root := 3, primeFactors := [2, 3, 7, 17]}])
private theorem part7 (prev : WindowThrough 4294967296 1144211365691393) : WindowThrough 4294967296 1144215660658605 :=
  single_window_step p7 ⟨572105682845654,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(17050134,5),(17050197,7),(17050249,3),(17050264,3),(17050323,5),(17050368,5),(17050407,7),(17050470,7),(17050495,3),(17050558,3),(17050618,3),(17050680,7),(17050714,3),(17050767,11),(17050818,5),(17050867,3),(17050924,3),(17050977,13),(17051035,3),(17051098,3),(17051160,11),(17051215,3),(17051275,3),(17051307,17),(17051350,3),(17051394,5),(17051448,5),(17051467,3)]
private theorem part8 (prev : WindowThrough 4294967296 1144215660658605) : WindowThrough 4294967296 1144308874870785 :=
  gridWindow_sound (e:=25) data8 1144215660658605 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1144308874870781 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 88289, 648047251]},.lucas {root := 3, primeFactors := [2, 31, 89]},.lucas {root := 2, primeFactors := [2, 3, 5, 19, 31, 163]}])
private theorem part9 (prev : WindowThrough 4294967296 1144308874870785) : WindowThrough 4294967296 1144313169838077 :=
  single_window_step p9 ⟨572154437435390,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(17051584,3),(17051643,5),(17051694,5),(17051740,3),(17051785,3),(17051845,3),(17051878,3)]
private theorem part10 (prev : WindowThrough 4294967296 1144313169838077) : WindowThrough 4294967296 1144336456613889 :=
  gridWindow_sound (e:=25) data10 1144313169838077 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1144336456613869 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 7, 3296693, 4132339]},.lucas {root := 2, primeFactors := [2, 7, 281, 419]},.lucas {root := 2, primeFactors := [2, 3, 7, 98389]},.lucas {root := 2, primeFactors := [2, 3, 911]}])
private theorem part11 (prev : WindowThrough 4294967296 1144336456613889) : WindowThrough 4294967296 1144340751581165 :=
  single_window_step p11 ⟨572168228306934,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(17051962,3),(17052018,5),(17052057,7)]
private theorem part12 (prev : WindowThrough 4294967296 1144340751581165) : WindowThrough 4294967296 1144348469100545 :=
  gridWindow_sound (e:=25) data12 1144340751581165 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1144348469100511 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 4831, 7895870207]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 23]},.lucas {root := 5, primeFactors := [2, 7, 563990729]},.lucas {root := 3, primeFactors := [2, 7, 23, 437881]},.lucas {root := 7, primeFactors := [2, 3, 5, 41, 89]}])
private theorem part13 (prev : WindowThrough 4294967296 1144348469100545) : WindowThrough 4294967296 1144352764067807 :=
  single_window_step p13 ⟨572174234550255,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(17052175,3),(17052234,5),(17052295,3),(17052345,11),(17052405,17),(17052430,3),(17052484,3),(17052538,3),(17052594,5),(17052640,3),(17052702,19),(17052759,5),(17052813,5),(17052849,5),(17052912,11),(17052973,3),(17053032,7),(17053092,11),(17053150,3),(17053210,3),(17053219,3)]
private theorem part14 (prev : WindowThrough 4294967296 1144352764067807) : WindowThrough 4294967296 1144426449600513 :=
  gridWindow_sound (e:=25) data14 1144352764067807 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1144426449600491 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 5, 7, 47, 34913, 9963337]},.lucas {root := 3, primeFactors := [2, 1091]},.lucas {root := 2, primeFactors := [2, 5, 109]},.lucas {root := 5, primeFactors := [2, 3, 131, 3169]},.lucas {root := 7, primeFactors := [2, 3, 11]}])
private theorem part15 (prev : WindowThrough 4294967296 1144426449600513) : WindowThrough 4294967296 1144430744567787 :=
  single_window_step p15 ⟨572213224800245,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(17053345,3),(17053407,11),(17053464,5),(17053522,3)]
private theorem part16 (prev : WindowThrough 4294967296 1144430744567787) : WindowThrough 4294967296 1144446783586305 :=
  gridWindow_sound (e:=25) data16 1144430744567787 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1144446783586283 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 11, 271, 191956857361]},.lucas {root := 7, primeFactors := [2, 3, 5, 23, 523, 66491]},.lucas {root := 2, primeFactors := [2, 5, 61, 109]}])
private theorem part17 (prev : WindowThrough 4294967296 1144446783586305) : WindowThrough 4294967296 1144451078553579 :=
  single_window_step p17 ⟨572223391793141,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(17053635,7),(17053695,7),(17053729,3),(17053789,3),(17053807,3)]
private theorem part18 (prev : WindowThrough 4294967296 1144451078553579) : WindowThrough 4294967296 1144465909612545 :=
  gridWindow_sound (e:=25) data18 1144451078553579 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1144465909612541 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 79, 6827, 106100119]},.lucas {root := 2, primeFactors := [2, 3413]},.lucas {root := 2, primeFactors := [2, 853]},.lucas {root := 3, primeFactors := [2, 3, 127, 191]}])
private theorem part19 (prev : WindowThrough 4294967296 1144465909612545) : WindowThrough 4294967296 1144470204579837 :=
  single_window_step p19 ⟨572232954806270,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(17053932,11),(17053989,5),(17054044,3),(17054100,11),(17054160,7),(17054223,5),(17054284,3),(17054344,3),(17054359,3),(17054415,13),(17054470,3),(17054530,3),(17054590,3),(17054653,3),(17054697,13),(17054752,3),(17054814,5),(17054869,3),(17054928,5),(17054968,3),(17055027,7),(17055087,11),(17055147,7),(17055160,3),(17055217,3),(17055270,7),(17055304,3),(17055364,3),(17055423,5),(17055474,5),(17055537,13),(17055552,7),(17055612,11),(17055670,3),(17055733,3),(17055768,5),(17055822,11),(17055879,5),(17055942,7),(17055994,3),(17056054,3),(17056113,5),(17056134,5),(17056192,3),(17056228,3),(17056284,5),(17056347,13),(17056405,3),(17056459,3),(17056522,3),(17056572,7),(17056624,3),(17056684,3),(17056743,5),(17056803,5),(17056857,17),(17056890,7),(17056930,3),(17056983,5),(17057034,5),(17057077,3),(17057137,3),(17057194,3),(17057218,3)]
private theorem part20 (prev : WindowThrough 4294967296 1144470204579837) : WindowThrough 4294967296 1144694817947649 :=
  gridWindow_sound (e:=25) data20 1144470204579837 prev (by decide +kernel)
private def data21 : List (ℕ × ℕ) := [(17057280,17),(17057337,7),(17057400,7),(17057449,3),(17057505,7),(17057559,5),(17057587,3),(17057643,5),(17057677,3),(17057718,5),(17057764,3),(17057809,3),(17057847,13),(17057890,3)]
private theorem part21 (prev : WindowThrough 4294967296 1144694817947649) : WindowThrough 4294967296 1144739915104257 :=
  gridWindow_sound (e:=25) data21 1144694817947649 prev (by decide +kernel)
private theorem p22 : Nat.Prime 1144739915104211 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 114473991510421]},.lucas {root := 6, primeFactors := [2, 3, 5, 1303, 6823, 214603]},.lucas {root := 6, primeFactors := [2, 3, 7, 31]},.lucas {root := 3, primeFactors := [2, 3, 379]},.lucas {root := 2, primeFactors := [2, 3, 47, 761]}])
private theorem part22 (prev : WindowThrough 4294967296 1144739915104257) : WindowThrough 4294967296 1144744210071507 :=
  single_window_step p22 ⟨572369957552105,by decide⟩ (by decide) prev
private def data23 : List (ℕ × ℕ) := [(17057980,3),(17058037,3),(17058082,3),(17058138,5),(17058192,7),(17058247,3),(17058310,3),(17058372,11),(17058423,5),(17058444,5),(17058495,11),(17058514,3)]
private theorem part23 (prev : WindowThrough 4294967296 1144744210071507) : WindowThrough 4294967296 1144781791035393 :=
  gridWindow_sound (e:=25) data23 1144744210071507 prev (by decide +kernel)
private theorem p24 : Nat.Prime 1144781791035367 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 11, 17345178652051]},.lucas {root := 2, primeFactors := [2, 3, 5, 4282760161]},.lucas {root := 17, primeFactors := [2, 3, 5, 7, 83, 5119]},.lucas {root := 3, primeFactors := [2, 3, 853]}])
private theorem part24 (prev : WindowThrough 4294967296 1144781791035393) : WindowThrough 4294967296 1144786086002663 :=
  single_window_step p24 ⟨572390895517683,by decide⟩ (by decide) prev
private def data25 : List (ℕ × ℕ) := [(17058618,5),(17058667,3),(17058712,3),(17058754,3),(17058799,3),(17058843,5)]
private theorem part25 (prev : WindowThrough 4294967296 1144786086002663) : WindowThrough 4294967296 1144803869851649 :=
  gridWindow_sound (e:=25) data25 1144786086002663 prev (by decide +kernel)
private theorem p26 : Nat.Prime 1144803869851591 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 13, 191, 5122852597]},.lucas {root := 5, primeFactors := [2, 3, 142301461]},.lucas {root := 6, primeFactors := [2, 3, 5, 7, 23, 14731]},.lucas {root := 10, primeFactors := [2, 3, 5, 491]}])
private theorem part26 (prev : WindowThrough 4294967296 1144803869851649) : WindowThrough 4294967296 1144808164818887 :=
  single_window_step p26 ⟨572401934925795,by decide⟩ (by decide) prev
private def data27 : List (ℕ × ℕ) := [(17058958,3),(17058988,3),(17059044,5),(17059104,5),(17059167,13),(17059212,11),(17059273,3),(17059324,3),(17059384,3),(17059428,5),(17059489,3),(17059527,11),(17059575,7),(17059599,5),(17059654,3),(17059717,3),(17059738,3),(17059783,3),(17059828,3),(17059888,3),(17059924,3),(17059977,7),(17060040,7),(17060103,5),(17060158,3),(17060217,13),(17060275,3),(17060334,5),(17060395,3),(17060443,3),(17060505,23),(17060562,7),(17060619,5),(17060659,3),(17060700,11),(17060763,5),(17060817,7),(17060880,7),(17060908,3),(17060970,7),(17061024,5),(17061078,5),(17061130,3),(17061183,5),(17061222,7),(17061262,3),(17061310,3),(17061367,3),(17061409,3),(17061465,7),(17061484,3),(17061529,3),(17061577,3),(17061639,5),(17061685,3),(17061718,3),(17061768,5),(17061817,3),(17061877,3),(17061937,3),(17061988,3),(17062045,3),(17062104,5),(17062158,5)]
private theorem part27 (prev : WindowThrough 4294967296 1144808164818887) : WindowThrough 4294967296 1145026335735809 :=
  gridWindow_sound (e:=25) data27 1144808164818887 prev (by decide +kernel)
private def data28 : List (ℕ × ℕ) := [(17062219,3),(17062264,3),(17062317,11),(17062368,5),(17062419,5),(17062474,3),(17062504,3),(17062543,3),(17062605,13),(17062660,3),(17062723,3),(17062765,3),(17062824,5),(17062878,5),(17062930,3),(17062950,11),(17063013,5),(17063053,3),(17063083,3),(17063143,3),(17063197,3),(17063238,5),(17063290,3),(17063350,3),(17063410,3),(17063472,11),(17063523,5),(17063577,11),(17063623,3),(17063677,3),(17063740,3),(17063794,3),(17063832,11),(17063887,3),(17063950,3),(17064012,17),(17064039,5),(17064099,5),(17064139,3)]
private theorem part28 (prev : WindowThrough 4294967296 1145026335735809) : WindowThrough 4294967296 1145159278395393 :=
  gridWindow_sound (e:=25) data28 1145026335735809 prev (by decide +kernel)
private theorem p29 : Nat.Prime 1145159278395367 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 13, 811, 18102995327]},.lucas {root := 5, primeFactors := [2, 13, 17, 40957003]},.lucas {root := 14, primeFactors := [2, 3, 37, 6833]},.lucas {root := 3, primeFactors := [2, 7, 61]}])
private theorem part29 (prev : WindowThrough 4294967296 1145159278395393) : WindowThrough 4294967296 1145163573362663 :=
  single_window_step p29 ⟨572579639197683,by decide⟩ (by decide) prev
private def data30 : List (ℕ × ℕ) := [(17064249,5),(17064303,5),(17064333,5),(17064387,7),(17064450,7),(17064487,3),(17064550,3),(17064600,11),(17064663,5),(17064714,5),(17064769,3),(17064813,5),(17064870,7),(17064898,3),(17064945,13),(17065002,7),(17065009,3),(17065072,3),(17065128,5),(17065149,5),(17065192,3),(17065255,3),(17065317,7),(17065359,5),(17065419,5),(17065465,3),(17065513,3),(17065575,31),(17065632,7),(17065693,3),(17065755,11)]
private theorem part30 (prev : WindowThrough 4294967296 1145163573362663) : WindowThrough 4294967296 1145267726319617 :=
  gridWindow_sound (e:=25) data30 1145163573362663 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1145267726319601 := by primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2, 3, 5, 13, 83, 4651, 14629]},.lucas {root := 3, primeFactors := [2, 3, 5, 31]},.lucas {root := 2, primeFactors := [2, 3, 23, 53]}])
private theorem part31 (prev : WindowThrough 4294967296 1145267726319617) : WindowThrough 4294967296 1145272021286897 :=
  single_window_step p31 ⟨572633863159800,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(17065852,3),(17065908,5),(17065944,5),(17066007,11),(17066029,3),(17066080,3),(17066133,5),(17066170,3),(17066232,7),(17066283,5),(17066337,7),(17066400,7),(17066433,5),(17066482,3),(17066514,5),(17066563,3),(17066617,3),(17066679,5),(17066742,23),(17066794,3),(17066857,3),(17066905,3),(17066952,11),(17066973,5),(17067019,3),(17067063,5),(17067117,7),(17067180,7),(17067228,5),(17067283,3),(17067333,5),(17067393,5),(17067438,5),(17067478,3),(17067523,3),(17067583,3),(17067640,3),(17067682,3),(17067744,5),(17067784,3),(17067819,5),(17067864,5),(17067913,3),(17067957,7),(17068009,3),(17068069,3),(17068129,3),(17068192,3),(17068248,5),(17068285,3),(17068342,3),(17068404,5),(17068450,3),(17068507,3),(17068534,3)]
private theorem part32 (prev : WindowThrough 4294967296 1145272021286897) : WindowThrough 4294967296 1145454221852673 :=
  gridWindow_sound (e:=25) data32 1145272021286897 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1145454221852663 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 8069, 70978697599]},.lucas {root := 2, primeFactors := [2, 2017]},.lucas {root := 5, primeFactors := [2, 3, 7]},.lucas {root := 6, primeFactors := [2, 3, 43, 73, 107, 35221]},.lucas {root := 6, primeFactors := [2, 3, 5, 587]}])
private theorem part33 (prev : WindowThrough 4294967296 1145454221852673) : WindowThrough 4294967296 1145458516819959 :=
  single_window_step p33 ⟨572727110926331,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(17068660,3),(17068723,3),(17068768,3),(17068824,5),(17068867,3),(17068909,3),(17068960,3),(17069020,3),(17069044,3)]
private theorem part34 (prev : WindowThrough 4294967296 1145458516819959) : WindowThrough 4294967296 1145488447373313 :=
  gridWindow_sound (e:=25) data34 1145458516819959 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1145488447373243 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 7, 81820603383803]},.lucas {root := 2, primeFactors := [2, 103, 11149, 35625383]},.lucas {root := 10, primeFactors := [2, 3, 929]},.lucas {root := 5, primeFactors := [2, 13, 1063, 1289]},.lucas {root := 3, primeFactors := [2, 3, 59]},.lucas {root := 6, primeFactors := [2, 7, 23]}])
private theorem part35 (prev : WindowThrough 4294967296 1145488447373313) : WindowThrough 4294967296 1145492742340539 :=
  single_window_step p35 ⟨572744223686621,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(17069170,3),(17069209,3),(17069272,3),(17069335,3),(17069397,41),(17069457,23),(17069493,5),(17069532,7),(17069590,3),(17069647,3),(17069695,3),(17069752,3),(17069803,3),(17069853,5),(17069898,5),(17069937,7),(17070000,7),(17070054,5),(17070102,11),(17070148,3),(17070190,3)]
private theorem part36 (prev : WindowThrough 4294967296 1145492742340539) : WindowThrough 4294967296 1145565354131457 :=
  gridWindow_sound (e:=25) data36 1145492742340539 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1145565354131351 := by primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2, 5, 83, 2957, 3061, 30497]},.lucas {root := 2, primeFactors := [2, 739]},.lucas {root := 6, primeFactors := [2, 3, 5, 17]},.lucas {root := 3, primeFactors := [2, 953]}])
private theorem part37 (prev : WindowThrough 4294967296 1145565354131457) : WindowThrough 4294967296 1145569649098647 :=
  single_window_step p37 ⟨572782677065675,by decide⟩ (by decide) prev
private theorem p38 : Nat.Prime 1145569649098613 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 61, 4694957578273]},.lucas {root := 15, primeFactors := [2, 3, 13, 251, 14987989]},.lucas {root := 2, primeFactors := [2, 3, 416333]},.lucas {root := 2, primeFactors := [2, 7, 14869]},.lucas {root := 2, primeFactors := [2, 3, 7, 59]}])
private theorem part38 (prev : WindowThrough 4294967296 1145569649098647) : WindowThrough 4294967296 1145573944065909 :=
  single_window_step p38 ⟨572784824549306,by decide⟩ (by decide) prev
private def data39 : List (ℕ × ℕ) := [(17070372,7),(17070414,5),(17070468,5),(17070529,3),(17070573,5),(17070613,3),(17070648,5),(17070699,5),(17070762,11),(17070798,5),(17070853,3),(17070915,7),(17070969,5),(17071029,5),(17071092,7),(17071152,17),(17071212,7),(17071222,3),(17071282,3),(17071333,3),(17071372,3),(17071417,3),(17071468,3),(17071497,11),(17071534,3),(17071582,3),(17071639,3),(17071662,11),(17071723,3),(17071779,5),(17071840,3),(17071887,11),(17071938,5),(17071987,3),(17072037,7),(17072092,3),(17072154,5),(17072212,3),(17072268,5),(17072323,3),(17072350,3),(17072392,3),(17072455,3),(17072469,5),(17072527,3),(17072568,5),(17072629,3),(17072685,11),(17072740,3),(17072803,3),(17072854,3),(17072904,5),(17072937,11),(17072988,5),(17073042,11),(17073102,7),(17073162,7),(17073225,7),(17073283,3),(17073339,5),(17073399,5),(17073445,3),(17073492,17),(17073555,13)]
private theorem part39 (prev : WindowThrough 4294967296 1145573944065909) : WindowThrough 4294967296 1145791175458817 :=
  gridWindow_sound (e:=25) data39 1145573944065909 prev (by decide +kernel)
private def data40 : List (ℕ × ℕ) := [(17073598,3)]
private theorem part40 (prev : WindowThrough 4294967296 1145791175458817) : WindowThrough 4294967296 1145794061139969 :=
  gridWindow_sound (e:=25) data40 1145791175458817 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1145794061139941 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 49597, 1155104201]},.lucas {root := 5, primeFactors := [2, 3, 4133]},.lucas {root := 2, primeFactors := [2, 1033]},.lucas {root := 5, primeFactors := [2, 3, 43]},.lucas {root := 3, primeFactors := [2, 5, 5775521]},.lucas {root := 7, primeFactors := [2, 5, 36097]},.lucas {root := 5, primeFactors := [2, 3, 47]}])
private theorem part41 (prev : WindowThrough 4294967296 1145794061139969) : WindowThrough 4294967296 1145798356107237 :=
  single_window_step p41 ⟨572897030569970,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(17073697,3),(17073760,3),(17073808,3),(17073868,3),(17073912,13),(17073952,3),(17073993,5),(17074053,5),(17074108,3),(17074144,3),(17074194,5),(17074213,3)]
private theorem part42 (prev : WindowThrough 4294967296 1145798356107237) : WindowThrough 4294967296 1145835333091329 :=
  gridWindow_sound (e:=25) data42 1145798356107237 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1145835333091291 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 5, 461, 82851434063]},.lucas {root := 5, primeFactors := [2, 499, 83017469]},.lucas {root := 2, primeFactors := [2, 20754367]},.lucas {root := 3, primeFactors := [2, 3, 397, 8713]},.lucas {root := 5, primeFactors := [2, 3, 11]}])
private theorem part43 (prev : WindowThrough 4294967296 1145835333091329) : WindowThrough 4294967296 1145839628058587 :=
  single_window_step p43 ⟨572917666545645,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(17074312,3),(17074357,3),(17074407,17),(17074462,3),(17074509,5),(17074572,7),(17074588,3),(17074639,3),(17074695,7),(17074729,3),(17074779,5),(17074813,3),(17074857,11),(17074900,3),(17074924,3),(17074969,3),(17075023,3),(17075079,5),(17075103,5),(17075160,7),(17075202,7),(17075250,7),(17075299,3),(17075344,3),(17075395,3),(17075445,11)]
private theorem part44 (prev : WindowThrough 4294967296 1145839628058587) : WindowThrough 4294967296 1145918011211777 :=
  gridWindow_sound (e:=25) data44 1145839628058587 prev (by decide +kernel)
private theorem p45 : Nat.Prime 1145918011211741 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 13, 103, 42790067633]},.lucas {root := 3, primeFactors := [2, 13, 1747, 117757]},.lucas {root := 2, primeFactors := [2, 3, 97]},.lucas {root := 5, primeFactors := [2, 3, 3271]},.lucas {root := 3, primeFactors := [2, 3, 5, 109]}])
private theorem part45 (prev : WindowThrough 4294967296 1145918011211777) : WindowThrough 4294967296 1145922306179037 :=
  single_window_step p45 ⟨572959005605870,by decide⟩ (by decide) prev
private def data46 : List (ℕ × ℕ) := [(17075562,13),(17075622,7),(17075664,5),(17075719,3),(17075775,7),(17075835,13),(17075890,3),(17075914,3),(17075964,5),(17076019,3),(17076072,11),(17076118,3),(17076163,3),(17076223,3),(17076265,3),(17076325,3),(17076364,3),(17076415,3),(17076468,5),(17076528,5),(17076565,3),(17076612,11),(17076655,3),(17076717,13),(17076745,3)]
private theorem part46 (prev : WindowThrough 4294967296 1145922306179037) : WindowThrough 4294967296 1146005252734977 :=
  gridWindow_sound (e:=25) data46 1145922306179037 prev (by decide +kernel)
private theorem p47 : Nat.Prime 1146005252734967 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 13, 197, 223741751803]},.lucas {root := 2, primeFactors := [2, 3, 37290291967]},.lucas {root := 5, primeFactors := [2, 3, 23, 2017, 44657]},.lucas {root := 5, primeFactors := [2, 3, 7]},.lucas {root := 3, primeFactors := [2, 2791]},.lucas {root := 6, primeFactors := [2, 3, 5, 31]}])
private theorem part47 (prev : WindowThrough 4294967296 1146005252734977) : WindowThrough 4294967296 1146009547702263 :=
  single_window_step p47 ⟨573002626367483,by decide⟩ (by decide) prev
private def data48 : List (ℕ × ℕ) := [(17076865,3),(17076915,13),(17076970,3),(17077015,3),(17077062,11),(17077122,13),(17077179,5),(17077200,11),(17077249,3),(17077302,7),(17077365,7),(17077428,5),(17077488,5),(17077549,3)]
private theorem part48 (prev : WindowThrough 4294967296 1146009547702263) : WindowThrough 4294967296 1146059208261633 :=
  gridWindow_sound (e:=25) data48 1146009547702263 prev (by decide +kernel)
private theorem p49 : Nat.Prime 1146059208261581 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 97, 590752169207]},.lucas {root := 5, primeFactors := [2, 23, 12842438461]},.lucas {root := 6, primeFactors := [2, 3, 5, 214040641]},.lucas {root := 14, primeFactors := [2, 3, 5, 11, 20269]},.lucas {root := 2, primeFactors := [2, 3, 563]}])
private theorem part49 (prev : WindowThrough 4294967296 1146059208261633) : WindowThrough 4294967296 1146063503228877 :=
  single_window_step p49 ⟨573029604130790,by decide⟩ (by decide) prev
private def data50 : List (ℕ × ℕ) := [(17077672,3),(17077720,3),(17077783,3),(17077839,5),(17077894,3),(17077948,3),(17078002,3),(17078050,3),(17078109,5),(17078127,7),(17078179,3),(17078242,3),(17078280,13),(17078335,3),(17078385,11),(17078433,5),(17078490,17)]
private theorem part50 (prev : WindowThrough 4294967296 1146063503228877) : WindowThrough 4294967296 1146122357702657 :=
  gridWindow_sound (e:=25) data50 1146063503228877 prev (by decide +kernel)
private theorem p51 : Nat.Prime 1146122357702629 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 23, 4152617238053]},.lucas {root := 2, primeFactors := [2, 1038154309513]},.lucas {root := 7, primeFactors := [2, 3, 43256429563]},.lucas {root := 2, primeFactors := [2, 3, 7209404927]},.lucas {root := 5, primeFactors := [2, 61, 1667, 35449]},.lucas {root := 2, primeFactors := [2, 7, 17]},.lucas {root := 13, primeFactors := [2, 3, 7, 211]}])
private theorem part51 (prev : WindowThrough 4294967296 1146122357702657) : WindowThrough 4294967296 1146126652669925 :=
  single_window_step p51 ⟨573061178851314,by decide⟩ (by decide) prev
private def data52 : List (ℕ × ℕ) := [(17078599,3),(17078652,7),(17078709,5),(17078769,5),(17078832,7),(17078887,3),(17078923,3)]
private theorem part52 (prev : WindowThrough 4294967296 1146126652669925) : WindowThrough 4294967296 1146151415840769 :=
  gridWindow_sound (e:=25) data52 1146126652669925 prev (by decide +kernel)
private theorem p53 : Nat.Prime 1146151415840693 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 47, 6096550084259]},.lucas {root := 2, primeFactors := [2, 15919, 191486591]},.lucas {root := 6, primeFactors := [2, 3, 7, 379]},.lucas {root := 7, primeFactors := [2, 5, 4243, 4513]},.lucas {root := 2, primeFactors := [2, 3, 7, 101]},.lucas {root := 7, primeFactors := [2, 3, 47]}])
private theorem part53 (prev : WindowThrough 4294967296 1146151415840769) : WindowThrough 4294967296 1146155710807989 :=
  single_window_step p53 ⟨573075707920346,by decide⟩ (by decide) prev
private def data54 : List (ℕ × ℕ) := [(17079010,3),(17079073,3),(17079115,3)]
private theorem part54 (prev : WindowThrough 4294967296 1146155710807989) : WindowThrough 4294967296 1146164300742657 :=
  gridWindow_sound (e:=25) data54 1146155710807989 prev (by decide +kernel)
private theorem p55 : Nat.Prime 1146164300742649 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 11, 19, 2111, 299843]},.lucas {root := 7, primeFactors := [2, 5, 211]},.lucas {root := 2, primeFactors := [2, 149921]},.lucas {root := 6, primeFactors := [2, 5, 937]}])
private theorem part55 (prev : WindowThrough 4294967296 1146164300742657) : WindowThrough 4294967296 1146168595709945 :=
  single_window_step p55 ⟨573082150371324,by decide⟩ (by decide) prev
private def data56 : List (ℕ × ℕ) := [(17079240,7),(17079294,5),(17079342,11),(17079402,7),(17079450,7),(17079504,5),(17079562,3),(17079612,7),(17079667,3),(17079724,3),(17079769,3),(17079820,3),(17079864,5),(17079895,3)]
private theorem part56 (prev : WindowThrough 4294967296 1146168595709945) : WindowThrough 4294967296 1146216645656577 :=
  gridWindow_sound (e:=25) data56 1146168595709945 prev (by decide +kernel)
private theorem p57 : Nat.Prime 1146216645656549 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 52567, 5451217711]},.lucas {root := 3, primeFactors := [2, 3, 8761]},.lucas {root := 23, primeFactors := [2, 3, 5, 73]},.lucas {root := 6, primeFactors := [2, 3, 5, 181707257]},.lucas {root := 3, primeFactors := [2, 59, 384973]},.lucas {root := 6, primeFactors := [2, 3, 7, 4583]},.lucas {root := 5, primeFactors := [2, 29, 79]}])
private theorem part57 (prev : WindowThrough 4294967296 1146216645656577) : WindowThrough 4294967296 1146220940623845 :=
  single_window_step p57 ⟨573108322828274,by decide⟩ (by decide) prev
private def data58 : List (ℕ × ℕ) := [(17080020,11),(17080062,17),(17080098,5),(17080153,3),(17080203,5)]
private theorem part58 (prev : WindowThrough 4294967296 1146220940623845) : WindowThrough 4294967296 1146237315186689 :=
  gridWindow_sound (e:=25) data58 1146220940623845 prev (by decide +kernel)
private theorem p59 : Nat.Prime 1146237315186653 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 67493, 326597207]},.lucas {root := 2, primeFactors := [2, 47, 359]},.lucas {root := 5, primeFactors := [2, 13, 12561431]},.lucas {root := 7, primeFactors := [2, 5, 7, 139, 1291]},.lucas {root := 2, primeFactors := [2, 3, 5, 43]}])
private theorem part59 (prev : WindowThrough 4294967296 1146237315186689) : WindowThrough 4294967296 1146241610153949 :=
  single_window_step p59 ⟨573118657593326,by decide⟩ (by decide) prev
private def data60 : List (ℕ × ℕ) := [(17080305,7)]
private theorem part60 (prev : WindowThrough 4294967296 1146241610153949) : WindowThrough 4294967296 1146244160290817 :=
  gridWindow_sound (e:=25) data60 1146241610153949 prev (by decide +kernel)
private theorem p61 : Nat.Prime 1146244160290811 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 7, 17, 287813, 3346723]},.lucas {root := 2, primeFactors := [2, 7, 19, 541]},.lucas {root := 3, primeFactors := [2, 3, 17, 10937]},.lucas {root := 3, primeFactors := [2, 1367]},.lucas {root := 5, primeFactors := [2, 683]}])
private theorem part61 (prev : WindowThrough 4294967296 1146244160290817) : WindowThrough 4294967296 1146248455258107 :=
  single_window_step p61 ⟨573122080145405,by decide⟩ (by decide) prev
private def data62 : List (ℕ × ℕ) := [(17080428,5),(17080483,3),(17080539,5),(17080557,7)]
private theorem part62 (prev : WindowThrough 4294967296 1146248455258107) : WindowThrough 4294967296 1146261071724545 :=
  gridWindow_sound (e:=25) data62 1146248455258107 prev (by decide +kernel)
private theorem p63 : Nat.Prime 1146261071724521 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 271, 647, 4001, 40849]},.lucas {root := 3, primeFactors := [2, 5]},.lucas {root := 11, primeFactors := [2, 3, 23, 37]}])
private theorem part63 (prev : WindowThrough 4294967296 1146261071724545) : WindowThrough 4294967296 1146265366691817 :=
  single_window_step p63 ⟨573130535862260,by decide⟩ (by decide) prev
private def data64 : List (ℕ × ℕ) := [(17080683,5),(17080738,3),(17080785,7),(17080834,3),(17080882,3),(17080918,3),(17080948,3),(17081008,3),(17081065,3),(17081127,11),(17081140,3),(17081200,3),(17081260,3),(17081322,11),(17081365,3),(17081425,3),(17081479,3),(17081497,3)]
private theorem part64 (prev : WindowThrough 4294967296 1146265366691817) : WindowThrough 4294967296 1146324154056705 :=
  gridWindow_sound (e:=25) data64 1146265366691817 prev (by decide +kernel)
private theorem p65 : Nat.Prime 1146324154056647 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 317, 359, 5036440841]},.lucas {root := 6, primeFactors := [2, 5, 181, 695641]},.lucas {root := 13, primeFactors := [2, 3, 5, 11, 17, 31]}])
private theorem part65 (prev : WindowThrough 4294967296 1146324154056705) : WindowThrough 4294967296 1146328449023943 :=
  single_window_step p65 ⟨573162077028323,by decide⟩ (by decide) prev
private def data66 : List (ℕ × ℕ) := [(17081614,3),(17081670,7),(17081718,5),(17081772,7),(17081835,7),(17081898,5),(17081947,3),(17081988,5),(17082039,5),(17082102,13),(17082157,3),(17082207,19),(17082268,3),(17082327,7),(17082373,3),(17082430,3),(17082492,13),(17082507,7)]
private theorem part66 (prev : WindowThrough 4294967296 1146328449023943) : WindowThrough 4294967296 1146391934009345 :=
  gridWindow_sound (e:=25) data66 1146328449023943 prev (by decide +kernel)
private theorem p67 : Nat.Prime 1146391934009323 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 11, 13, 19, 149, 233, 289369]},.lucas {root := 7, primeFactors := [2, 3, 4019]},.lucas {root := 2, primeFactors := [2, 7, 41]}])
private theorem part67 (prev : WindowThrough 4294967296 1146391934009345) : WindowThrough 4294967296 1146396228976619 :=
  single_window_step p67 ⟨573195967004661,by decide⟩ (by decide) prev
private def data68 : List (ℕ × ℕ) := [(17082633,5),(17082682,3),(17082738,5)]
private theorem part68 (prev : WindowThrough 4294967296 1146396228976619) : WindowThrough 4294967296 1146407436156929 :=
  gridWindow_sound (e:=25) data68 1146396228976619 prev (by decide +kernel)
private theorem p69 : Nat.Prime 1146407436156919 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 13, 14697531232781]},.lucas {root := 2, primeFactors := [2, 5, 11, 29, 359, 6416959]},.lucas {root := 6, primeFactors := [2, 3, 59, 18127]},.lucas {root := 3, primeFactors := [2, 3, 19, 53]}])
private theorem part69 (prev : WindowThrough 4294967296 1146407436156929) : WindowThrough 4294967296 1146411731124215 :=
  single_window_step p69 ⟨573203718078459,by decide⟩ (by decide) prev
private def data70 : List (ℕ × ℕ) := [(17082843,5),(17082904,3),(17082957,7),(17082979,3),(17083042,3),(17083090,3),(17083150,3),(17083194,5),(17083243,3),(17083305,7),(17083357,3),(17083410,7),(17083443,5),(17083503,5),(17083555,3),(17083590,17),(17083629,5),(17083684,3),(17083735,3),(17083794,5),(17083857,13),(17083902,7),(17083923,5)]
private theorem part70 (prev : WindowThrough 4294967296 1146411731124215) : WindowThrough 4294967296 1146486960160769 :=
  gridWindow_sound (e:=25) data70 1146411731124215 prev (by decide +kernel)
private theorem p71 : Nat.Prime 1146486960160741 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 11, 17, 409, 569, 146359]},.lucas {root := 3, primeFactors := [2, 3, 47, 173]}])
private theorem part71 (prev : WindowThrough 4294967296 1146486960160769) : WindowThrough 4294967296 1146491255128037 :=
  single_window_step p71 ⟨573243480080370,by decide⟩ (by decide) prev
private def data72 : List (ℕ × ℕ) := [(17084049,5),(17084112,7),(17084130,11),(17084185,3),(17084245,3),(17084305,3),(17084323,3),(17084379,5),(17084442,7),(17084497,3),(17084554,3),(17084599,3)]
private theorem part72 (prev : WindowThrough 4294967296 1146491255128037) : WindowThrough 4294967296 1146532325752833 :=
  gridWindow_sound (e:=25) data72 1146491255128037 prev (by decide +kernel)
private theorem p73 : Nat.Prime 1146532325752819 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 63696240319601]},.lucas {root := 3, primeFactors := [2, 5, 7, 29423, 773159]},.lucas {root := 5, primeFactors := [2, 47, 313]},.lucas {root := 7, primeFactors := [2, 193, 2003]},.lucas {root := 5, primeFactors := [2, 7, 11, 13]}])
private theorem part73 (prev : WindowThrough 4294967296 1146532325752833) : WindowThrough 4294967296 1146536620720115 :=
  single_window_step p73 ⟨573266162876409,by decide⟩ (by decide) prev
private def data74 : List (ℕ × ℕ) := [(17084718,5),(17084754,5),(17084812,3),(17084827,3)]
private theorem part74 (prev : WindowThrough 4294967296 1146536620720115) : WindowThrough 4294967296 1146547626573825 :=
  gridWindow_sound (e:=25) data74 1146536620720115 prev (by decide +kernel)
private theorem p75 : Nat.Prime 1146547626573641 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 349, 449, 701, 260941]},.lucas {root := 6, primeFactors := [2, 3, 5, 4349]},.lucas {root := 2, primeFactors := [2, 1087]},.lucas {root := 3, primeFactors := [2, 3, 181]}])
private theorem part75 (prev : WindowThrough 4294967296 1146547626573825) : WindowThrough 4294967296 1146551921540937 :=
  single_window_step p75 ⟨573273813286820,by decide⟩ (by decide) prev
private def data76 : List (ℕ × ℕ) := [(17084934,5),(17084955,11),(17085012,13),(17085037,3),(17085088,3),(17085145,3),(17085207,13),(17085232,3),(17085295,3),(17085348,5),(17085397,3),(17085447,7),(17085498,5),(17085559,3),(17085615,7),(17085655,3)]
private theorem part76 (prev : WindowThrough 4294967296 1146551921540937) : WindowThrough 4294967296 1146603192713217 :=
  gridWindow_sound (e:=25) data76 1146551921540937 prev (by decide +kernel)
private theorem p77 : Nat.Prime 1146603192713197 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 17, 61, 79, 647, 1802693]},.lucas {root := 2, primeFactors := [2, 271, 1663]},.lucas {root := 3, primeFactors := [2, 3, 277]}])
private theorem part77 (prev : WindowThrough 4294967296 1146603192713217) : WindowThrough 4294967296 1146607487680493 :=
  single_window_step p77 ⟨573301596356598,by decide⟩ (by decide) prev
private def data78 : List (ℕ × ℕ) := [(17085775,3),(17085834,5),(17085894,5),(17085957,13),(17086017,7),(17086080,7),(17086140,7),(17086188,5),(17086210,3),(17086264,3),(17086320,17)]
private theorem part78 (prev : WindowThrough 4294967296 1146607487680493) : WindowThrough 4294967296 1146647820107777 :=
  gridWindow_sound (e:=25) data78 1146607487680493 prev (by decide +kernel)
private theorem p79 : Nat.Prime 1146647820107761 := by primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2, 3, 5, 257, 829, 1151, 19483]},.lucas {root := 17, primeFactors := [2, 5, 23]},.lucas {root := 2, primeFactors := [2, 3, 17, 191]}])
private theorem part79 (prev : WindowThrough 4294967296 1146647820107777) : WindowThrough 4294967296 1146652115075057 :=
  single_window_step p79 ⟨573323910053880,by decide⟩ (by decide) prev
private def data80 : List (ℕ × ℕ) := [(17086428,5),(17086489,3),(17086552,3),(17086584,5),(17086639,3),(17086678,3),(17086714,3),(17086773,5),(17086833,5),(17086887,19),(17086932,11),(17086953,5)]
private theorem part80 (prev : WindowThrough 4294967296 1146652115075057) : WindowThrough 4294967296 1146690300018689 :=
  gridWindow_sound (e:=25) data80 1146652115075057 prev (by decide +kernel)
private theorem p81 : Nat.Prime 1146690300018677 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 7, 23, 79, 3219846293]},.lucas {root := 2, primeFactors := [2, 13, 79, 783799]},.lucas {root := 3, primeFactors := [2, 3, 130633]},.lucas {root := 10, primeFactors := [2, 3, 5443]},.lucas {root := 2, primeFactors := [2, 3, 907]}])
private theorem part81 (prev : WindowThrough 4294967296 1146690300018689) : WindowThrough 4294967296 1146694594985973 :=
  single_window_step p81 ⟨573345150009338,by decide⟩ (by decide) prev
private def data82 : List (ℕ × ℕ) := [(17087074,3),(17087128,3),(17087154,5),(17087209,3),(17087245,3),(17087304,5),(17087328,5),(17087368,3)]
private theorem part82 (prev : WindowThrough 4294967296 1146694594985973) : WindowThrough 4294967296 1146718150197249 :=
  gridWindow_sound (e:=25) data82 1146694594985973 prev (by decide +kernel)
private theorem p83 : Nat.Prime 1146718150197173 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 71, 227, 2969, 855863]},.lucas {root := 3, primeFactors := [2, 7, 53]},.lucas {root := 5, primeFactors := [2, 7, 113, 541]}])
private theorem part83 (prev : WindowThrough 4294967296 1146718150197249) : WindowThrough 4294967296 1146722445164469 :=
  single_window_step p83 ⟨573359075098586,by decide⟩ (by decide) prev
private def data84 : List (ℕ × ℕ) := [(17087490,11),(17087548,3),(17087602,3),(17087664,5),(17087700,11),(17087730,13),(17087793,5),(17087848,3),(17087904,5),(17087953,3),(17088010,3),(17088063,5),(17088124,3),(17088177,7),(17088232,3),(17088292,3),(17088318,5),(17088379,3),(17088430,3),(17088474,5),(17088525,11),(17088582,11),(17088618,5),(17088658,3),(17088718,3),(17088774,5),(17088835,3),(17088892,3),(17088952,3),(17089008,5),(17089068,5),(17089113,5),(17089173,5),(17089234,3),(17089285,3),(17089345,3),(17089404,5),(17089450,3),(17089510,3),(17089534,3)]
private theorem part84 (prev : WindowThrough 4294967296 1146722445164469) : WindowThrough 4294967296 1146863507996673 :=
  gridWindow_sound (e:=25) data84 1146722445164469 prev (by decide +kernel)
private theorem p85 : Nat.Prime 1146863507996629 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 593, 53722292861]},.lucas {root := 2, primeFactors := [2, 5, 73, 127, 289733]},.lucas {root := 2, primeFactors := [2, 113, 641]}])
private theorem part85 (prev : WindowThrough 4294967296 1146863507996673) : WindowThrough 4294967296 1146867802963925 :=
  single_window_step p85 ⟨573431753998314,by decide⟩ (by decide) prev
private def data86 : List (ℕ × ℕ) := [(17089659,5),(17089717,3),(17089779,5),(17089839,5),(17089893,5),(17089927,3),(17089990,3),(17090049,5),(17090110,3),(17090152,3)]
private theorem part86 (prev : WindowThrough 4294967296 1146867802963925) : WindowThrough 4294967296 1146904981274625 :=
  gridWindow_sound (e:=25) data86 1146867802963925 prev (by decide +kernel)
private theorem p87 : Nat.Prime 1146904981274597 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 274453, 54985207]},.lucas {root := 2, primeFactors := [2, 3, 22871]},.lucas {root := 7, primeFactors := [2, 5, 2287]},.lucas {root := 19, primeFactors := [2, 3, 127]},.lucas {root := 5, primeFactors := [2, 3, 47, 73, 2671]},.lucas {root := 7, primeFactors := [2, 3, 5, 89]}])
private theorem part87 (prev : WindowThrough 4294967296 1146904981274625) : WindowThrough 4294967296 1146909276241893 :=
  single_window_step p87 ⟨573452490637298,by decide⟩ (by decide) prev
private def data88 : List (ℕ × ℕ) := [(17090278,3),(17090335,3),(17090383,3),(17090443,3),(17090472,11),(17090509,3),(17090560,3),(17090613,5),(17090670,11),(17090725,3),(17090770,3),(17090832,7),(17090887,3),(17090944,3),(17090955,11)]
private theorem part88 (prev : WindowThrough 4294967296 1146909276241893) : WindowThrough 4294967296 1146958869692417 :=
  gridWindow_sound (e:=25) data88 1146909276241893 prev (by decide +kernel)
private theorem p89 : Nat.Prime 1146958869692401 := by primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2, 3, 5, 19, 577, 7841, 11119]},.lucas {root := 12, primeFactors := [2, 5, 7]},.lucas {root := 3, primeFactors := [2, 3, 17, 109]}])
private theorem part89 (prev : WindowThrough 4294967296 1146958869692417) : WindowThrough 4294967296 1146963164659697 :=
  single_window_step p89 ⟨573479434846200,by decide⟩ (by decide) prev
private def data90 : List (ℕ × ℕ) := [(17091049,3),(17091109,3),(17091159,5),(17091222,7),(17091273,5),(17091334,3),(17091390,7),(17091445,3),(17091508,3),(17091568,3),(17091622,3),(17091672,7),(17091735,7),(17091798,5),(17091859,3),(17091897,7),(17091955,3),(17092018,3),(17092035,17)]
private theorem part90 (prev : WindowThrough 4294967296 1146963164659697) : WindowThrough 4294967296 1147031347265537 :=
  gridWindow_sound (e:=25) data90 1146963164659697 prev (by decide +kernel)
private theorem p91 : Nat.Prime 1147031347265459 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 127, 4515871445927]},.lucas {root := 5, primeFactors := [2, 2257935722963]},.lucas {root := 2, primeFactors := [2, 1128967861481]},.lucas {root := 3, primeFactors := [2, 5, 28224196537]},.lucas {root := 10, primeFactors := [2, 3, 127, 571, 16217]},.lucas {root := 3, primeFactors := [2, 2027]},.lucas {root := 2, primeFactors := [2, 1013]}])
private theorem part91 (prev : WindowThrough 4294967296 1147031347265537) : WindowThrough 4294967296 1147035642232755 :=
  single_window_step p91 ⟨573515673632729,by decide⟩ (by decide) prev
private def data92 : List (ℕ × ℕ) := [(17092135,3),(17092177,3),(17092210,3),(17092252,3),(17092302,7),(17092363,3),(17092407,7),(17092452,11)]
private theorem part92 (prev : WindowThrough 4294967296 1147035642232755) : WindowThrough 4294967296 1147059331661825 :=
  gridWindow_sound (e:=25) data92 1147035642232755 prev (by decide +kernel)
private theorem p93 : Nat.Prime 1147059331661809 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 7965689803207]},.lucas {root := 3, primeFactors := [2, 3, 257, 1931, 2675203]},.lucas {root := 2, primeFactors := [2, 5, 193]},.lucas {root := 2, primeFactors := [2, 3, 43, 10369]},.lucas {root := 13, primeFactors := [2, 3]}])
private theorem part93 (prev : WindowThrough 4294967296 1147059331661825) : WindowThrough 4294967296 1147063626629105 :=
  single_window_step p93 ⟨573529665830904,by decide⟩ (by decide) prev
private def data94 : List (ℕ × ℕ) := [(17092557,13),(17092614,5)]
private theorem part94 (prev : WindowThrough 4294967296 1147063626629105) : WindowThrough 4294967296 1147070203297793 :=
  gridWindow_sound (e:=25) data94 1147063626629105 prev (by decide +kernel)
private theorem p95 : Nat.Prime 1147070203297789 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 11, 1241417968937]},.lucas {root := 3, primeFactors := [2, 17, 38327, 238163]},.lucas {root := 5, primeFactors := [2, 19163]},.lucas {root := 2, primeFactors := [2, 11, 13, 67]},.lucas {root := 2, primeFactors := [2, 193, 617]}])
private theorem part95 (prev : WindowThrough 4294967296 1147070203297793) : WindowThrough 4294967296 1147074498265085 :=
  single_window_step p95 ⟨573535101648894,by decide⟩ (by decide) prev
private def data96 : List (ℕ × ℕ) := [(17092723,3),(17092783,3),(17092827,7)]
private theorem part96 (prev : WindowThrough 4294967296 1147074498265085) : WindowThrough 4294967296 1147084497485825 :=
  gridWindow_sound (e:=25) data96 1147074498265085 prev (by decide +kernel)
private theorem p97 : Nat.Prime 1147084497485807 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 11, 23, 679699, 3335249]},.lucas {root := 3, primeFactors := [2, 3, 41, 307]},.lucas {root := 3, primeFactors := [2, 7, 97, 307]}])
private theorem part97 (prev : WindowThrough 4294967296 1147084497485825) : WindowThrough 4294967296 1147088792453103 :=
  single_window_step p97 ⟨573542248742903,by decide⟩ (by decide) prev
private def data98 : List (ℕ × ℕ) := [(17092947,7),(17093007,7),(17093068,3),(17093128,3),(17093188,3),(17093239,3),(17093299,3),(17093344,3),(17093407,3),(17093460,17),(17093517,11),(17093575,3),(17093608,3),(17093658,5),(17093689,3)]
private theorem part98 (prev : WindowThrough 4294967296 1147088792453103) : WindowThrough 4294967296 1147142345326593 :=
  gridWindow_sound (e:=25) data98 1147088792453103 prev (by decide +kernel)
private theorem p99 : Nat.Prime 1147142345326531 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 7, 41, 197, 4643, 20809]},.lucas {root := 5, primeFactors := [2, 11, 211]},.lucas {root := 7, primeFactors := [2, 3, 17]}])
private theorem part99 (prev : WindowThrough 4294967296 1147142345326593) : WindowThrough 4294967296 1147146640293827 :=
  single_window_step p99 ⟨573571172663265,by decide⟩ (by decide) prev
private def data100 : List (ℕ × ℕ) := [(17093778,5)]
private theorem part100 (prev : WindowThrough 4294967296 1147146640293827) : WindowThrough 4294967296 1147148318015489 :=
  gridWindow_sound (e:=25) data100 1147146640293827 prev (by decide +kernel)
private theorem p101 : Nat.Prime 1147148318015477 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 197, 2309, 90068179]},.lucas {root := 2, primeFactors := [2, 577]},.lucas {root := 2, primeFactors := [2, 3, 89, 151, 1117]},.lucas {root := 2, primeFactors := [2, 3, 31]}])
private theorem part101 (prev : WindowThrough 4294967296 1147148318015489) : WindowThrough 4294967296 1147152612982773 :=
  single_window_step p101 ⟨573574159007738,by decide⟩ (by decide) prev
private def data102 : List (ℕ × ℕ) := [(17093904,5),(17093944,3),(17094003,5),(17094063,5),(17094118,3),(17094172,3),(17094198,5),(17094238,3),(17094298,3),(17094349,3),(17094403,3),(17094465,7),(17094520,3),(17094573,5),(17094634,3),(17094669,5),(17094718,3),(17094774,5),(17094837,7),(17094892,3),(17094954,5),(17094997,3),(17095057,3),(17095110,7),(17095168,3),(17095228,3),(17095288,3),(17095350,11),(17095413,5),(17095462,3),(17095504,3),(17095564,3),(17095605,17),(17095642,3),(17095702,3),(17095759,3),(17095800,7),(17095842,7),(17095890,17),(17095948,3),(17096005,3),(17096067,13),(17096124,5),(17096187,7),(17096229,5),(17096268,5),(17096310,13),(17096344,3)]
private theorem part102 (prev : WindowThrough 4294967296 1147152612982773) : WindowThrough 4294967296 1147320519360513 :=
  gridWindow_sound (e:=25) data102 1147152612982773 prev (by decide +kernel)
private theorem p103 : Nat.Prime 1147320519360487 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 720091, 265549891]},.lucas {root := 2, primeFactors := [2, 3, 5, 7, 127]},.lucas {root := 3, primeFactors := [2, 3, 5, 19, 373, 1249]},.lucas {root := 7, primeFactors := [2, 3, 13]}])
private theorem part103 (prev : WindowThrough 4294967296 1147320519360513) : WindowThrough 4294967296 1147324814327783 :=
  single_window_step p103 ⟨573660259680243,by decide⟩ (by decide) prev
private def data104 : List (ℕ × ℕ) := [(17096440,3),(17096478,5),(17096527,3),(17096568,5),(17096629,3),(17096664,5),(17096725,3),(17096779,3),(17096827,3),(17096884,3),(17096929,3)]
private theorem part104 (prev : WindowThrough 4294967296 1147324814327783) : WindowThrough 4294967296 1147359778045953 :=
  gridWindow_sound (e:=25) data104 1147324814327783 prev (by decide +kernel)
private theorem p105 : Nat.Prime 1147359778045939 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 73, 83, 21991, 159463]},.lucas {root := 3, primeFactors := [2, 3, 5, 733]},.lucas {root := 3, primeFactors := [2, 3, 2953]},.lucas {root := 13, primeFactors := [2, 3, 41]}])
private theorem part105 (prev : WindowThrough 4294967296 1147359778045953) : WindowThrough 4294967296 1147364073013235 :=
  single_window_step p105 ⟨573679889022969,by decide⟩ (by decide) prev
private def data106 : List (ℕ × ℕ) := [(17097052,3),(17097100,3),(17097154,3),(17097214,3),(17097270,7),(17097327,11),(17097378,5),(17097423,5),(17097480,7),(17097528,5),(17097565,3),(17097598,3)]
private theorem part106 (prev : WindowThrough 4294967296 1147364073013235) : WindowThrough 4294967296 1147404673875969 :=
  gridWindow_sound (e:=25) data106 1147364073013235 prev (by decide +kernel)
private theorem p107 : Nat.Prime 1147404673875949 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 73, 701, 1868505973]},.lucas {root := 2, primeFactors := [2, 3, 17, 619, 14797]},.lucas {root := 2, primeFactors := [2, 3, 137]}])
private theorem part107 (prev : WindowThrough 4294967296 1147404673875969) : WindowThrough 4294967296 1147408968843245 :=
  single_window_step p107 ⟨573702336937974,by decide⟩ (by decide) prev
private def data108 : List (ℕ × ℕ) := [(17097718,3),(17097780,13),(17097843,5),(17097895,3),(17097949,3),(17098005,7),(17098062,11),(17098125,13),(17098182,7),(17098239,5),(17098299,5),(17098354,3),(17098372,3),(17098432,3),(17098467,7),(17098518,5),(17098572,7),(17098614,5),(17098644,5),(17098684,3),(17098732,3),(17098792,3),(17098855,3),(17098894,3),(17098935,13),(17098990,3),(17099047,3),(17099074,3),(17099125,3),(17099173,3),(17099200,3),(17099263,3),(17099302,3),(17099365,3),(17099425,3),(17099478,5),(17099523,5),(17099580,7),(17099610,7),(17099665,3),(17099697,17),(17099757,7),(17099802,11),(17099854,3),(17099872,3),(17099923,3),(17099973,5),(17100028,3),(17100082,3),(17100120,13),(17100169,3),(17100222,13),(17100282,7),(17100324,5),(17100387,7),(17100448,3),(17100490,3),(17100547,3),(17100589,3),(17100652,3)]
private theorem part108 (prev : WindowThrough 4294967296 1147408968843245) : WindowThrough 4294967296 1147609624346625 :=
  gridWindow_sound (e:=25) data108 1147408968843245 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1144109762871297) : WindowThrough 4294967296 1147609624346625 := part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors038
