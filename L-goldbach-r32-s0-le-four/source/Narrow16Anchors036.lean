import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors036
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(16943452,3),(16943509,3),(16943562,29),(16943595,7),(16943655,7),(16943704,3),(16943745,11),(16943808,5),(16943863,3),(16943919,5),(16943958,5),(16944019,3),(16944078,5),(16944090,19),(16944144,5),(16944204,5),(16944265,3),(16944304,3),(16944355,3),(16944405,11),(16944438,5),(16944477,7),(16944523,3),(16944579,5),(16944633,5),(16944678,5),(16944735,7),(16944795,13),(16944858,5),(16944913,3),(16944955,3),(16944990,13),(16945039,3),(16945090,3),(16945138,3),(16945195,3),(16945258,3),(16945314,5),(16945377,7),(16945414,3),(16945443,5),(16945504,3),(16945557,11),(16945615,3),(16945632,7),(16945690,3),(16945719,5),(16945764,5),(16945819,3),(16945872,13),(16945933,3),(16945989,5),(16946050,3),(16946113,3),(16946163,5),(16946215,3),(16946248,3),(16946299,3),(16946343,5),(16946394,5),(16946448,5),(16946497,3),(16946533,3),(16946575,3)]
private theorem part0 (prev : WindowThrough 4294967296 1137056487047169) : WindowThrough 4294967296 1137269691908097 :=
  gridWindow_sound (e:=25) data0 1137056487047169 prev (by decide +kernel)
private def data1 : List (ℕ × ℕ) := [(16946638,3),(16946659,3),(16946703,5),(16946763,5),(16946817,11),(16946850,7),(16946908,3),(16946965,3),(16946982,7)]
private theorem part1 (prev : WindowThrough 4294967296 1137269691908097) : WindowThrough 4294967296 1137297005215745 :=
  gridWindow_sound (e:=25) data1 1137269691908097 prev (by decide +kernel)
private theorem p2 : Nat.Prime 1137297005215729 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 7, 83, 40780873681]},.lucas {root := 13, primeFactors := [2, 3, 5, 5009, 33923]},.lucas {root := 3, primeFactors := [2, 313]},.lucas {root := 2, primeFactors := [2, 7, 2423]},.lucas {root := 5, primeFactors := [2, 7, 173]}])
private theorem part2 (prev : WindowThrough 4294967296 1137297005215745) : WindowThrough 4294967296 1137301300183025 :=
  single_window_step p2 ⟨568648502607864,by decide⟩ (by decide) prev
private def data3 : List (ℕ × ℕ) := [(16947105,17),(16947148,3),(16947195,11),(16947217,3),(16947265,3),(16947282,13)]
private theorem part3 (prev : WindowThrough 4294967296 1137301300183025) : WindowThrough 4294967296 1137317137874945 :=
  gridWindow_sound (e:=25) data3 1137301300183025 prev (by decide +kernel)
private theorem p4 : Nat.Prime 1137317137874927 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 631, 901202169473]},.lucas {root := 3, primeFactors := [2, 11, 2939, 217781]},.lucas {root := 2, primeFactors := [2, 13, 113]},.lucas {root := 2, primeFactors := [2, 5, 10889]},.lucas {root := 3, primeFactors := [2, 1361]},.lucas {root := 3, primeFactors := [2, 5, 17]}])
private theorem part4 (prev : WindowThrough 4294967296 1137317137874945) : WindowThrough 4294967296 1137321432842223 :=
  single_window_step p4 ⟨568658568937463,by decide⟩ (by decide) prev
private def data5 : List (ℕ × ℕ) := [(16947379,3),(16947435,7),(16947484,3)]
private theorem part5 (prev : WindowThrough 4294967296 1137321432842223) : WindowThrough 4294967296 1137330693865473 :=
  gridWindow_sound (e:=25) data5 1137321432842223 prev (by decide +kernel)
private theorem p6 : Nat.Prime 1137330693865451 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 5, 7, 464216609741]},.lucas {root := 3, primeFactors := [2, 5, 13, 1785448499]},.lucas {root := 2, primeFactors := [2, 12451, 71699]},.lucas {root := 3, primeFactors := [2, 3, 5, 83]},.lucas {root := 2, primeFactors := [2, 11, 3259]},.lucas {root := 3, primeFactors := [2, 3, 181]}])
private theorem part6 (prev : WindowThrough 4294967296 1137330693865473) : WindowThrough 4294967296 1137334988832747 :=
  single_window_step p6 ⟨568665346932725,by decide⟩ (by decide) prev
private def data7 : List (ℕ × ℕ) := [(16947597,19),(16947658,3),(16947718,3),(16947769,3),(16947823,3),(16947877,3),(16947939,5),(16948000,3),(16948054,3),(16948114,3)]
private theorem part7 (prev : WindowThrough 4294967296 1137334988832747) : WindowThrough 4294967296 1137372972449793 :=
  gridWindow_sound (e:=25) data7 1137334988832747 prev (by decide +kernel)
private theorem p8 : Nat.Prime 1137372972449773 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 23, 41, 100510160167]},.lucas {root := 3, primeFactors := [2, 3, 13, 829, 518131]},.lucas {root := 2, primeFactors := [2, 3, 5, 19, 101]}])
private theorem part8 (prev : WindowThrough 4294967296 1137372972449793) : WindowThrough 4294967296 1137377267417069 :=
  single_window_step p8 ⟨568686486224886,by decide⟩ (by decide) prev
private def data9 : List (ℕ × ℕ) := [(16948240,3),(16948303,3),(16948362,7),(16948423,3),(16948474,3),(16948507,3),(16948567,3),(16948620,7),(16948665,11),(16948693,3),(16948737,7),(16948789,3),(16948840,3),(16948903,3)]
private theorem part9 (prev : WindowThrough 4294967296 1137377267417069) : WindowThrough 4294967296 1137425921343489 :=
  gridWindow_sound (e:=25) data9 1137377267417069 prev (by decide +kernel)
private theorem p10 : Nat.Prime 1137425921343463 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 47, 3037, 6563, 202361]},.lucas {root := 2, primeFactors := [2, 3, 11, 23]},.lucas {root := 5, primeFactors := [2, 17, 193]},.lucas {root := 3, primeFactors := [2, 5, 5059]},.lucas {root := 2, primeFactors := [2, 3, 281]}])
private theorem part10 (prev : WindowThrough 4294967296 1137425921343489) : WindowThrough 4294967296 1137430216310759 :=
  single_window_step p10 ⟨568712960671731,by decide⟩ (by decide) prev
private def data11 : List (ℕ × ℕ) := [(16949025,11),(16949073,5)]
private theorem part11 (prev : WindowThrough 4294967296 1137430216310759) : WindowThrough 4294967296 1137437329850369 :=
  gridWindow_sound (e:=25) data11 1137430216310759 prev (by decide +kernel)
private theorem p12 : Nat.Prime 1137437329850257 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 157, 150933828271]},.lucas {root := 3, primeFactors := [2, 3, 5, 31, 162294439]},.lucas {root := 3, primeFactors := [2, 3, 27049073]},.lucas {root := 3, primeFactors := [2, 37, 45691]},.lucas {root := 7, primeFactors := [2, 3, 5, 1523]},.lucas {root := 2, primeFactors := [2, 761]}])
private theorem part12 (prev : WindowThrough 4294967296 1137437329850369) : WindowThrough 4294967296 1137441624817553 :=
  single_window_step p12 ⟨568718664925128,by decide⟩ (by decide) prev
private def data13 : List (ℕ × ℕ) := [(16949200,3),(16949254,3)]
private theorem part13 (prev : WindowThrough 4294967296 1137441624817553) : WindowThrough 4294967296 1137449476554753 :=
  gridWindow_sound (e:=25) data13 1137441624817553 prev (by decide +kernel)
private theorem p14 : Nat.Prime 1137449476554739 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 17, 47, 237265222477]},.lucas {root := 5, primeFactors := [2, 3, 19772101873]},.lucas {root := 5, primeFactors := [2, 3, 17, 89, 151, 601]}])
private theorem part14 (prev : WindowThrough 4294967296 1137449476554753) : WindowThrough 4294967296 1137453771522035 :=
  single_window_step p14 ⟨568724738277369,by decide⟩ (by decide) prev
private def data15 : List (ℕ × ℕ) := [(16949328,5),(16949383,3),(16949443,3),(16949467,3),(16949529,5),(16949578,3),(16949640,7),(16949694,5),(16949755,3),(16949817,7),(16949877,13),(16949937,7),(16949979,5),(16950042,7),(16950063,5),(16950108,5),(16950150,11),(16950198,5),(16950238,3),(16950294,5),(16950345,11),(16950399,5),(16950447,7),(16950468,5)]
private theorem part15 (prev : WindowThrough 4294967296 1137453771522035) : WindowThrough 4294967296 1137530946715649 :=
  gridWindow_sound (e:=25) data15 1137453771522035 prev (by decide +kernel)
private theorem p16 : Nat.Prime 1137530946715633 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 7, 83, 35279, 385397]},.lucas {root := 29, primeFactors := [2, 31, 569]},.lucas {root := 2, primeFactors := [2, 11, 19, 461]}])
private theorem part16 (prev : WindowThrough 4294967296 1137530946715649) : WindowThrough 4294967296 1137535241682929 :=
  single_window_step p16 ⟨568765473357816,by decide⟩ (by decide) prev
private def data17 : List (ℕ × ℕ) := [(16950549,5)]
private theorem part17 (prev : WindowThrough 4294967296 1137535241682929) : WindowThrough 4294967296 1137536382533633 :=
  gridWindow_sound (e:=25) data17 1137535241682929 prev (by decide +kernel)
private theorem p18 : Nat.Prime 1137536382533587 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 67751, 399760883]},.lucas {root := 13, primeFactors := [2, 5, 271]},.lucas {root := 2, primeFactors := [2, 17, 29, 405437]},.lucas {root := 2, primeFactors := [2, 101359]},.lucas {root := 3, primeFactors := [2, 3, 1877]},.lucas {root := 2, primeFactors := [2, 7, 67]}])
private theorem part18 (prev : WindowThrough 4294967296 1137536382533633) : WindowThrough 4294967296 1137540677500883 :=
  single_window_step p18 ⟨568768191266793,by decide⟩ (by decide) prev
private def data19 : List (ℕ × ℕ) := [(16950657,7),(16950717,11),(16950774,5),(16950802,3),(16950853,3),(16950912,19),(16950958,3),(16951020,13),(16951075,3),(16951122,11),(16951147,3),(16951207,3),(16951260,7),(16951320,7),(16951368,5)]
private theorem part19 (prev : WindowThrough 4294967296 1137540677500883) : WindowThrough 4294967296 1137591344693249 :=
  gridWindow_sound (e:=25) data19 1137540677500883 prev (by decide +kernel)
private theorem p20 : Nat.Prime 1137591344693201 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 5, 354881, 8013893]},.lucas {root := 3, primeFactors := [2, 5, 1109]},.lucas {root := 2, primeFactors := [2, 277]},.lucas {root := 2, primeFactors := [2, 383, 5231]},.lucas {root := 7, primeFactors := [2, 5, 523]}])
private theorem part20 (prev : WindowThrough 4294967296 1137591344693249) : WindowThrough 4294967296 1137595639660497 :=
  single_window_step p20 ⟨568795672346600,by decide⟩ (by decide) prev
private def data21 : List (ℕ × ℕ) := [(16951458,5),(16951510,3),(16951570,3),(16951629,5),(16951668,5),(16951713,5),(16951774,3),(16951810,3)]
private theorem part21 (prev : WindowThrough 4294967296 1137595639660497) : WindowThrough 4294967296 1137621006811137 :=
  gridWindow_sound (e:=25) data21 1137595639660497 prev (by decide +kernel)
private theorem p22 : Nat.Prime 1137621006811123 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 317, 1013, 590442547]},.lucas {root := 2, primeFactors := [2, 3, 43, 61, 37517]},.lucas {root := 2, primeFactors := [2, 83, 113]}])
private theorem part22 (prev : WindowThrough 4294967296 1137621006811137) : WindowThrough 4294967296 1137625301778419 :=
  single_window_step p22 ⟨568810503405561,by decide⟩ (by decide) prev
private def data23 : List (ℕ × ℕ) := [(16951915,3),(16951965,11),(16952025,11),(16952085,7),(16952145,11),(16952203,3),(16952259,5),(16952322,11),(16952385,13),(16952434,3),(16952457,7),(16952517,7),(16952572,3),(16952628,5),(16952677,3),(16952739,5),(16952779,3),(16952833,3),(16952890,3),(16952949,5),(16953012,13),(16953064,3),(16953112,3),(16953174,5)]
private theorem part23 (prev : WindowThrough 4294967296 1137625301778419) : WindowThrough 4294967296 1137712543301633 :=
  gridWindow_sound (e:=25) data23 1137625301778419 prev (by decide +kernel)
private theorem p24 : Nat.Prime 1137712543301597 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 43, 1181, 29501, 189853]},.lucas {root := 7, primeFactors := [2, 5, 59]},.lucas {root := 2, primeFactors := [2, 5, 59]},.lucas {root := 2, primeFactors := [2, 3, 13, 1217]},.lucas {root := 3, primeFactors := [2, 19]}])
private theorem part24 (prev : WindowThrough 4294967296 1137712543301633) : WindowThrough 4294967296 1137716838268893 :=
  single_window_step p24 ⟨568856271650798,by decide⟩ (by decide) prev
private def data25 : List (ℕ × ℕ) := [(16953300,11),(16953343,3),(16953405,13),(16953468,5),(16953495,17),(16953553,3),(16953610,3),(16953672,7),(16953709,3)]
private theorem part25 (prev : WindowThrough 4294967296 1137716838268893) : WindowThrough 4294967296 1137748446543873 :=
  gridWindow_sound (e:=25) data25 1137716838268893 prev (by decide +kernel)
private theorem p26 : Nat.Prime 1137748446543859 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 60631, 3127521253]},.lucas {root := 6, primeFactors := [2, 3, 5, 43, 47]},.lucas {root := 5, primeFactors := [2, 3, 103, 2530357]},.lucas {root := 5, primeFactors := [2, 3, 37, 41, 139]}])
private theorem part26 (prev : WindowThrough 4294967296 1137748446543873) : WindowThrough 4294967296 1137752741511155 :=
  single_window_step p26 ⟨568874223271929,by decide⟩ (by decide) prev
private def data27 : List (ℕ × ℕ) := [(16953805,3),(16953847,3),(16953897,17),(16953958,3),(16954015,3),(16954032,7),(16954080,7),(16954140,11),(16954197,7),(16954228,3),(16954279,3),(16954338,5),(16954347,7)]
private theorem part27 (prev : WindowThrough 4294967296 1137752741511155) : WindowThrough 4294967296 1137791261999105 :=
  gridWindow_sound (e:=25) data27 1137752741511155 prev (by decide +kernel)
private theorem p28 : Nat.Prime 1137791261999087 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 568895630999543]},.lucas {root := 7, primeFactors := [2, 7, 11, 17, 23, 2221, 35747]},.lucas {root := 2, primeFactors := [2, 3, 5, 37]},.lucas {root := 2, primeFactors := [2, 61, 293]}])
private theorem part28 (prev : WindowThrough 4294967296 1137791261999105) : WindowThrough 4294967296 1137795556966383 :=
  single_window_step p28 ⟨568895630999543,by decide⟩ (by decide) prev
private def data29 : List (ℕ × ℕ) := [(16954465,3),(16954507,3),(16954549,3),(16954587,11),(16954645,3),(16954678,3),(16954737,11),(16954794,5),(16954854,5),(16954917,11),(16954960,3),(16954987,3),(16955044,3),(16955082,7),(16955130,7),(16955182,3),(16955245,3),(16955247,7)]
private theorem part29 (prev : WindowThrough 4294967296 1137795556966383) : WindowThrough 4294967296 1137851659976705 :=
  gridWindow_sound (e:=25) data29 1137795556966383 prev (by decide +kernel)
private theorem p30 : Nat.Prime 1137851659976687 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 47, 15733, 769389493]},.lucas {root := 6, primeFactors := [2, 3, 19, 23]},.lucas {root := 6, primeFactors := [2, 3, 107, 599213]},.lucas {root := 2, primeFactors := [2, 149803]},.lucas {root := 2, primeFactors := [2, 3, 24967]},.lucas {root := 3, primeFactors := [2, 3, 19, 73]}])
private theorem part30 (prev : WindowThrough 4294967296 1137851659976705) : WindowThrough 4294967296 1137855954943983 :=
  single_window_step p30 ⟨568925829988343,by decide⟩ (by decide) prev
private def data31 : List (ℕ × ℕ) := [(16955365,3),(16955415,7),(16955470,3),(16955523,5),(16955574,5),(16955625,7),(16955680,3),(16955728,3),(16955767,3),(16955815,3),(16955878,3),(16955913,5),(16955950,3)]
private theorem part31 (prev : WindowThrough 4294967296 1137855954943983) : WindowThrough 4294967296 1137898837508097 :=
  gridWindow_sound (e:=25) data31 1137855954943983 prev (by decide +kernel)
private theorem p32 : Nat.Prime 1137898837508077 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 7, 16673, 30091709]},.lucas {root := 3, primeFactors := [2, 521]},.lucas {root := 2, primeFactors := [2, 7522927]},.lucas {root := 3, primeFactors := [2, 3, 41, 53, 577]}])
private theorem part32 (prev : WindowThrough 4294967296 1137898837508097) : WindowThrough 4294967296 1137903132475373 :=
  single_window_step p32 ⟨568949418754038,by decide⟩ (by decide) prev
private def data33 : List (ℕ × ℕ) := [(16956048,5),(16956109,3),(16956117,7),(16956177,23),(16956213,5),(16956258,5),(16956303,5),(16956355,3),(16956414,5),(16956453,5),(16956502,3),(16956564,5),(16956624,5),(16956687,19),(16956750,11),(16956810,7),(16956870,13),(16956885,7),(16956942,11),(16956972,7),(16957018,3)]
private theorem part33 (prev : WindowThrough 4294967296 1137903132475373) : WindowThrough 4294967296 1137970509774849 :=
  gridWindow_sound (e:=25) data33 1137903132475373 prev (by decide +kernel)
private theorem p34 : Nat.Prime 1137970509774821 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 17, 179, 18698168087]},.lucas {root := 5, primeFactors := [2, 13, 719160311]},.lucas {root := 7, primeFactors := [2, 5, 11, 6537821]},.lucas {root := 3, primeFactors := [2, 5, 109, 2999]},.lucas {root := 17, primeFactors := [2, 1499]},.lucas {root := 2, primeFactors := [2, 7, 107]}])
private theorem part34 (prev : WindowThrough 4294967296 1137970509774849) : WindowThrough 4294967296 1137974804742117 :=
  single_window_step p34 ⟨568985254887410,by decide⟩ (by decide) prev
private def data35 : List (ℕ × ℕ) := [(16957135,3),(16957182,7),(16957234,3),(16957278,5),(16957338,5),(16957395,17),(16957444,3),(16957495,3),(16957539,5),(16957590,11),(16957642,3),(16957699,3),(16957758,5),(16957789,3),(16957849,3),(16957900,3),(16957924,3)]
private theorem part35 (prev : WindowThrough 4294967296 1137974804742117) : WindowThrough 4294967296 1138031310405633 :=
  gridWindow_sound (e:=25) data35 1137974804742117 prev (by decide +kernel)
private theorem p36 : Nat.Prime 1138031310405617 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 11, 29, 61, 3655221589]},.lucas {root := 6, primeFactors := [2, 3, 101533933]},.lucas {root := 5, primeFactors := [2, 3, 857, 1097]},.lucas {root := 3, primeFactors := [2, 137]}])
private theorem part36 (prev : WindowThrough 4294967296 1138031310405633) : WindowThrough 4294967296 1138035605372913 :=
  single_window_step p36 ⟨569015655202808,by decide⟩ (by decide) prev
private def data37 : List (ℕ × ℕ) := [(16958050,3),(16958104,3),(16958155,3),(16958202,11),(16958257,3),(16958304,5),(16958350,3),(16958400,7),(16958458,3),(16958493,5),(16958550,13),(16958610,7),(16958665,3),(16958727,11),(16958785,3),(16958823,5),(16958878,3),(16958929,3),(16958955,11),(16959012,13),(16959072,7),(16959118,3),(16959172,3),(16959232,3),(16959280,3),(16959337,3),(16959384,5),(16959438,5),(16959492,7),(16959537,11),(16959574,3),(16959607,3),(16959670,3),(16959715,3),(16959742,3)]
private theorem part37 (prev : WindowThrough 4294967296 1138035605372913) : WindowThrough 4294967296 1138153314320385 :=
  gridWindow_sound (e:=25) data37 1138035605372913 prev (by decide +kernel)
private theorem p38 : Nat.Prime 1138153314320377 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 47423054763349]},.lucas {root := 2, primeFactors := [2, 3, 11, 31, 61, 137, 1386767]},.lucas {root := 5, primeFactors := [2, 67, 79, 131]}])
private theorem part38 (prev : WindowThrough 4294967296 1138153314320385) : WindowThrough 4294967296 1138157609287673 :=
  single_window_step p38 ⟨569076657160188,by decide⟩ (by decide) prev
private def data39 : List (ℕ × ℕ) := [(16959847,3),(16959909,5),(16959964,3),(16960017,7),(16960045,3),(16960104,5),(16960149,5),(16960174,3),(16960237,3),(16960299,5),(16960359,5),(16960420,3),(16960470,23),(16960533,5),(16960594,3),(16960623,5),(16960665,7),(16960714,3),(16960777,3),(16960825,3),(16960845,13),(16960899,5),(16960948,3),(16960990,3),(16961050,3),(16961113,3),(16961163,5),(16961218,3),(16961275,3),(16961325,7),(16961349,5),(16961394,5),(16961455,3),(16961517,11),(16961557,3),(16961619,5),(16961673,5),(16961718,5),(16961763,5),(16961812,3),(16961827,3),(16961884,3),(16961947,3),(16961970,7),(16962025,3),(16962084,5),(16962135,7),(16962168,5),(16962222,7),(16962282,7),(16962343,3),(16962397,3),(16962445,3),(16962505,3),(16962543,5),(16962603,5),(16962645,13),(16962687,11),(16962745,3)]
private theorem part39 (prev : WindowThrough 4294967296 1138157609287673) : WindowThrough 4294967296 1138354842238977 :=
  gridWindow_sound (e:=25) data39 1138157609287673 prev (by decide +kernel)
private theorem p40 : Nat.Prime 1138354842238969 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 101, 71551, 6563407]},.lucas {root := 6, primeFactors := [2, 3, 5, 53]},.lucas {root := 5, primeFactors := [2, 3, 1093901]},.lucas {root := 2, primeFactors := [2, 5, 10939]},.lucas {root := 3, primeFactors := [2, 3, 1823]},.lucas {root := 5, primeFactors := [2, 911]}])
private theorem part40 (prev : WindowThrough 4294967296 1138354842238977) : WindowThrough 4294967296 1138359137206265 :=
  single_window_step p40 ⟨569177421119484,by decide⟩ (by decide) prev
private def data41 : List (ℕ × ℕ) := [(16962865,3),(16962918,5),(16962945,23),(16963003,3),(16963059,5),(16963113,5),(16963174,3),(16963237,3),(16963279,3),(16963317,11),(16963368,5),(16963395,7),(16963444,3),(16963507,3),(16963555,3),(16963617,13),(16963674,5),(16963732,3),(16963795,3),(16963842,11),(16963869,5),(16963914,5),(16963977,11),(16964034,5),(16964077,3),(16964122,3),(16964178,5),(16964229,5),(16964292,17),(16964334,5),(16964388,5),(16964443,3),(16964490,7),(16964544,5),(16964592,7),(16964653,3),(16964713,3),(16964775,11),(16964838,5),(16964857,3)]
private theorem part41 (prev : WindowThrough 4294967296 1138359137206265) : WindowThrough 4294967296 1138496576159745 :=
  gridWindow_sound (e:=25) data41 1138359137206265 prev (by decide +kernel)
private theorem p42 : Nat.Prime 1138496576159699 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 3449, 23578191943]},.lucas {root := 3, primeFactors := [2, 431]},.lucas {root := 5, primeFactors := [2, 3, 311, 12635687]},.lucas {root := 5, primeFactors := [2, 7, 89, 10141]},.lucas {root := 2, primeFactors := [2, 3, 5, 13]}])
private theorem part42 (prev : WindowThrough 4294967296 1138496576159745) : WindowThrough 4294967296 1138500871126995 :=
  single_window_step p42 ⟨569248288079849,by decide⟩ (by decide) prev
private def data43 : List (ℕ × ℕ) := [(16964968,3),(16965015,7),(16965070,3),(16965127,3),(16965175,3),(16965238,3),(16965300,13),(16965348,5),(16965382,3),(16965442,3),(16965483,5)]
private theorem part43 (prev : WindowThrough 4294967296 1138500871126995) : WindowThrough 4294967296 1138538586308609 :=
  gridWindow_sound (e:=25) data43 1138500871126995 prev (by decide +kernel)
private theorem p44 : Nat.Prime 1138538586308597 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 5903, 4383512953]},.lucas {root := 5, primeFactors := [2, 13, 227]},.lucas {root := 10, primeFactors := [2, 3, 7, 13, 19, 15091]},.lucas {root := 2, primeFactors := [2, 3, 5, 503]}])
private theorem part44 (prev : WindowThrough 4294967296 1138538586308609) : WindowThrough 4294967296 1138542881275893 :=
  single_window_step p44 ⟨569269293154298,by decide⟩ (by decide) prev
private def data45 : List (ℕ × ℕ) := [(16965610,3),(16965670,3),(16965712,3),(16965774,5),(16965825,11),(16965888,5),(16965949,3),(16966012,3),(16966050,7),(16966102,3),(16966158,5),(16966198,3),(16966228,3),(16966273,3),(16966335,7),(16966393,3),(16966455,37),(16966518,5),(16966575,7),(16966632,7),(16966674,5),(16966728,5),(16966789,3),(16966845,11),(16966887,11),(16966932,7),(16966993,3),(16967043,5),(16967089,3),(16967140,3),(16967185,3),(16967233,3),(16967272,3),(16967329,3),(16967380,3),(16967433,5),(16967457,7),(16967514,5),(16967575,3),(16967625,7),(16967659,3),(16967709,5),(16967764,3),(16967827,3)]
private theorem part45 (prev : WindowThrough 4294967296 1138542881275893) : WindowThrough 4294967296 1138695889485825 :=
  gridWindow_sound (e:=25) data45 1138542881275893 prev (by decide +kernel)
private theorem p46 : Nat.Prime 1138695889485821 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 2003, 28424760097]},.lucas {root := 5, primeFactors := [2, 7, 11, 13]},.lucas {root := 5, primeFactors := [2, 3, 349, 848399]},.lucas {root := 13, primeFactors := [2, 424199]},.lucas {root := 19, primeFactors := [2, 212099]},.lucas {root := 2, primeFactors := [2, 173, 613]}])
private theorem part46 (prev : WindowThrough 4294967296 1138695889485825) : WindowThrough 4294967296 1138700184453117 :=
  single_window_step p46 ⟨569347944742910,by decide⟩ (by decide) prev
private def data47 : List (ℕ × ℕ) := [(16967944,3),(16968000,11),(16968060,7),(16968105,13),(16968165,7),(16968223,3),(16968259,3),(16968315,11),(16968378,5),(16968394,3)]
private theorem part47 (prev : WindowThrough 4294967296 1138700184453117) : WindowThrough 4294967296 1138733940211713 :=
  gridWindow_sound (e:=25) data47 1138700184453117 prev (by decide +kernel)
private theorem p48 : Nat.Prime 1138733940211663 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 19, 2777, 18401, 195479]},.lucas {root := 3, primeFactors := [2, 347]},.lucas {root := 3, primeFactors := [2, 5, 23]},.lucas {root := 7, primeFactors := [2, 43, 2273]},.lucas {root := 3, primeFactors := [2, 71]}])
private theorem part48 (prev : WindowThrough 4294967296 1138733940211713) : WindowThrough 4294967296 1138738235178959 :=
  single_window_step p48 ⟨569366970105831,by decide⟩ (by decide) prev
private def data49 : List (ℕ × ℕ) := [(16968514,3),(16968553,3)]
private theorem part49 (prev : WindowThrough 4294967296 1138738235178959) : WindowThrough 4294967296 1138744610521089 :=
  gridWindow_sound (e:=25) data49 1138738235178959 prev (by decide +kernel)
private theorem p50 : Nat.Prime 1138744610521057 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 11, 3851, 13334281]},.lucas {root := 2, primeFactors := [2, 5, 7, 11]},.lucas {root := 31, primeFactors := [2, 3, 5, 111119]},.lucas {root := 7, primeFactors := [2, 7, 7937]},.lucas {root := 3, primeFactors := [2, 31]}])
private theorem part50 (prev : WindowThrough 4294967296 1138744610521089) : WindowThrough 4294967296 1138748905488353 :=
  single_window_step p50 ⟨569372305260528,by decide⟩ (by decide) prev
private def data51 : List (ℕ × ℕ) := [(16968678,5),(16968739,3),(16968777,11),(16968832,3),(16968868,3),(16968924,5),(16968967,3),(16969029,5),(16969089,5),(16969147,3),(16969210,3),(16969252,3),(16969308,5)]
private theorem part51 (prev : WindowThrough 4294967296 1138748905488353) : WindowThrough 4294967296 1138795277713409 :=
  gridWindow_sound (e:=25) data51 1138748905488353 prev (by decide +kernel)
private theorem p52 : Nat.Prime 1138795277713391 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 11, 10352684342849]},.lucas {root := 3, primeFactors := [2, 61, 7079, 374603]},.lucas {root := 7, primeFactors := [2, 3539]},.lucas {root := 2, primeFactors := [2, 29, 61]},.lucas {root := 2, primeFactors := [2, 157, 1193]},.lucas {root := 3, primeFactors := [2, 149]}])
private theorem part52 (prev : WindowThrough 4294967296 1138795277713409) : WindowThrough 4294967296 1138799572680687 :=
  single_window_step p52 ⟨569397638856695,by decide⟩ (by decide) prev
private def data53 : List (ℕ × ℕ) := [(16969408,3),(16969459,3),(16969522,3),(16969572,7),(16969635,7),(16969675,3),(16969707,13),(16969770,19),(16969822,3),(16969855,3),(16969905,7),(16969954,3),(16970010,7),(16970068,3),(16970127,13),(16970170,3),(16970197,3),(16970257,3),(16970313,5),(16970370,7),(16970428,3),(16970484,5),(16970545,3),(16970592,11),(16970649,5),(16970670,7)]
private theorem part53 (prev : WindowThrough 4294967296 1138799572680687) : WindowThrough 4294967296 1138886679986177 :=
  gridWindow_sound (e:=25) data53 1138799572680687 prev (by decide +kernel)
private theorem p54 : Nat.Prime 1138886679986117 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 197, 11069, 130570753]},.lucas {root := 2, primeFactors := [2, 2767]},.lucas {root := 3, primeFactors := [2, 3, 461]},.lucas {root := 5, primeFactors := [2, 3, 13, 503]}])
private theorem part54 (prev : WindowThrough 4294967296 1138886679986177) : WindowThrough 4294967296 1138890974953413 :=
  single_window_step p54 ⟨569443339993058,by decide⟩ (by decide) prev
private def data55 : List (ℕ × ℕ) := [(16970797,3),(16970829,5),(16970869,3),(16970925,13),(16970988,5),(16971018,5),(16971075,17),(16971124,3),(16971168,5),(16971219,5),(16971265,3),(16971297,11),(16971355,3),(16971415,3),(16971432,11),(16971489,5),(16971534,5),(16971577,3),(16971628,3),(16971688,3),(16971745,3),(16971804,5),(16971859,3),(16971913,3),(16971964,3),(16972000,3),(16972059,5),(16972120,3)]
private theorem part55 (prev : WindowThrough 4294967296 1138890974953413) : WindowThrough 4294967296 1138983987838977 :=
  gridWindow_sound (e:=25) data55 1138890974953413 prev (by decide +kernel)
private theorem p56 : Nat.Prime 1138983987838951 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 11, 230097775321]},.lucas {root := 17, primeFactors := [2, 3, 5, 7, 1193, 76537]},.lucas {root := 3, primeFactors := [2, 149]},.lucas {root := 5, primeFactors := [2, 3, 1063]},.lucas {root := 3, primeFactors := [2, 3, 59]}])
private theorem part56 (prev : WindowThrough 4294967296 1138983987838977) : WindowThrough 4294967296 1138988282806247 :=
  single_window_step p56 ⟨569491993919475,by decide⟩ (by decide) prev
private def data57 : List (ℕ × ℕ) := [(16972242,11),(16972299,5),(16972314,5),(16972369,3),(16972428,5),(16972488,5),(16972537,3),(16972593,5),(16972642,3),(16972693,3),(16972750,3),(16972813,3),(16972864,3),(16972917,7),(16972977,13),(16973034,5),(16973097,7),(16973152,3),(16973209,3),(16973265,7),(16973322,11),(16973370,7),(16973415,7)]
private theorem part57 (prev : WindowThrough 4294967296 1138988282806247) : WindowThrough 4294967296 1139070893817857 :=
  gridWindow_sound (e:=25) data57 1138988282806247 prev (by decide +kernel)
private theorem p58 : Nat.Prime 1139070893817839 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 43721, 13026587839]},.lucas {root := 3, primeFactors := [2, 5, 1093]},.lucas {root := 5, primeFactors := [2, 3, 7, 13]},.lucas {root := 3, primeFactors := [2, 3, 11, 197372543]},.lucas {root := 5, primeFactors := [2, 98686271]},.lucas {root := 13, primeFactors := [2, 5, 461, 21407]},.lucas {root := 5, primeFactors := [2, 7, 11, 139]}])
private theorem part58 (prev : WindowThrough 4294967296 1139070893817857) : WindowThrough 4294967296 1139075188785135 :=
  single_window_step p58 ⟨569535446908919,by decide⟩ (by decide) prev
private def data59 : List (ℕ × ℕ) := [(16973533,3),(16973575,3)]
private theorem part59 (prev : WindowThrough 4294967296 1139075188785135) : WindowThrough 4294967296 1139081631236097 :=
  gridWindow_sound (e:=25) data59 1139075188785135 prev (by decide +kernel)
private theorem p60 : Nat.Prime 1139081631236083 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 116341, 543938189]},.lucas {root := 14, primeFactors := [2, 3, 5, 7, 277]},.lucas {root := 2, primeFactors := [2, 17, 239, 33469]},.lucas {root := 2, primeFactors := [2, 3, 2789]},.lucas {root := 2, primeFactors := [2, 17, 41]}])
private theorem part60 (prev : WindowThrough 4294967296 1139081631236097) : WindowThrough 4294967296 1139085926203379 :=
  single_window_step p60 ⟨569540815618041,by decide⟩ (by decide) prev
private def data61 : List (ℕ × ℕ) := [(16973698,3),(16973760,11),(16973805,11),(16973865,17),(16973925,7),(16973970,11),(16973989,3),(16974049,3),(16974085,3),(16974115,3),(16974174,5),(16974229,3),(16974264,5),(16974327,17),(16974388,3),(16974432,11),(16974477,11),(16974528,5)]
private theorem part61 (prev : WindowThrough 4294967296 1139085926203379) : WindowThrough 4294967296 1139145585983489 :=
  gridWindow_sound (e:=25) data61 1139085926203379 prev (by decide +kernel)
private theorem p62 : Nat.Prime 1139145585983473 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 64577, 367502357]},.lucas {root := 3, primeFactors := [2, 1009]},.lucas {root := 2, primeFactors := [2, 13, 1297, 5449]},.lucas {root := 10, primeFactors := [2, 3]},.lucas {root := 7, primeFactors := [2, 3, 227]}])
private theorem part62 (prev : WindowThrough 4294967296 1139145585983489) : WindowThrough 4294967296 1139149880950769 :=
  single_window_step p62 ⟨569572792991736,by decide⟩ (by decide) prev
private def data63 : List (ℕ × ℕ) := [(16974652,3),(16974699,5),(16974757,3),(16974814,3),(16974864,5),(16974903,5),(16974960,11),(16975018,3),(16975069,3),(16975113,5),(16975158,5),(16975179,5),(16975225,3),(16975263,5),(16975293,5),(16975332,7),(16975374,5),(16975435,3),(16975483,3),(16975539,5),(16975599,5),(16975648,3),(16975699,3),(16975737,19),(16975792,3),(16975854,5),(16975914,5),(16975977,7),(16976037,7),(16976094,5),(16976128,3),(16976182,3),(16976245,3),(16976299,3),(16976362,3),(16976418,5),(16976472,19),(16976520,7),(16976575,3),(16976613,5),(16976674,3),(16976737,3),(16976785,3),(16976847,11)]
private theorem part63 (prev : WindowThrough 4294967296 1139149880950769) : WindowThrough 4294967296 1139301211439105 :=
  gridWindow_sound (e:=25) data63 1139149880950769 prev (by decide +kernel)
private theorem p64 : Nat.Prime 1139301211439023 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 41, 4631305737557]},.lucas {root := 3, primeFactors := [2, 17, 31, 47, 46744981]},.lucas {root := 2, primeFactors := [2, 3, 5, 71, 10973]},.lucas {root := 2, primeFactors := [2, 13, 211]}])
private theorem part64 (prev : WindowThrough 4294967296 1139301211439105) : WindowThrough 4294967296 1139305506406319 :=
  single_window_step p64 ⟨569650605719511,by decide⟩ (by decide) prev
private def data65 : List (ℕ × ℕ) := [(16976947,3),(16976983,3),(16977027,7),(16977090,7),(16977123,5)]
private theorem part65 (prev : WindowThrough 4294967296 1139305506406319) : WindowThrough 4294967296 1139319733485569 :=
  gridWindow_sound (e:=25) data65 1139305506406319 prev (by decide +kernel)
private theorem p66 : Nat.Prime 1139319733485529 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 7, 2260555026757]},.lucas {root := 5, primeFactors := [2, 3, 13, 83, 139, 1256023]},.lucas {root := 3, primeFactors := [2, 3, 69779]},.lucas {root := 2, primeFactors := [2, 139, 251]}])
private theorem part66 (prev : WindowThrough 4294967296 1139319733485569) : WindowThrough 4294967296 1139324028452825 :=
  single_window_step p66 ⟨569659866742764,by decide⟩ (by decide) prev
private def data67 : List (ℕ × ℕ) := [(16977235,3),(16977298,3),(16977355,3),(16977415,3),(16977478,3),(16977517,3),(16977580,3),(16977625,3),(16977687,11),(16977748,3),(16977810,7),(16977859,3),(16977888,5),(16977942,11),(16977999,5),(16978059,5),(16978114,3),(16978170,13),(16978213,3),(16978257,13),(16978314,5)]
private theorem part67 (prev : WindowThrough 4294967296 1139324028452825) : WindowThrough 4294967296 1139399660142593 :=
  gridWindow_sound (e:=25) data67 1139324028452825 prev (by decide +kernel)
private theorem p68 : Nat.Prime 1139399660142589 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 13, 331, 38183, 577901]},.lucas {root := 5, primeFactors := [2, 17, 1123]},.lucas {root := 2, primeFactors := [2, 3, 11, 17]},.lucas {root := 2, primeFactors := [2, 5, 5779]},.lucas {root := 2, primeFactors := [2, 3, 107]}])
private theorem part68 (prev : WindowThrough 4294967296 1139399660142593) : WindowThrough 4294967296 1139403955109885 :=
  single_window_step p68 ⟨569699830071294,by decide⟩ (by decide) prev
private def data69 : List (ℕ × ℕ) := [(16978425,11)]
private theorem part69 (prev : WindowThrough 4294967296 1139403955109885) : WindowThrough 4294967296 1139407109226497 :=
  gridWindow_sound (e:=25) data69 1139403955109885 prev (by decide +kernel)
private theorem p70 : Nat.Prime 1139407109226467 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 29, 509, 38595186953]},.lucas {root := 3, primeFactors := [2, 7, 7879, 87473]},.lucas {root := 3, primeFactors := [2, 3, 13, 101]},.lucas {root := 5, primeFactors := [2, 7, 11, 71]}])
private theorem part70 (prev : WindowThrough 4294967296 1139407109226497) : WindowThrough 4294967296 1139411404193763 :=
  single_window_step p70 ⟨569703554613233,by decide⟩ (by decide) prev
private def data71 : List (ℕ × ℕ) := [(16978545,7),(16978600,3),(16978654,3),(16978699,3),(16978755,7),(16978807,3),(16978852,3),(16978914,5),(16978948,3),(16978993,3),(16979052,11),(16979113,3),(16979175,7),(16979218,3),(16979278,3),(16979337,7),(16979389,3),(16979448,5),(16979479,3),(16979517,11),(16979560,3),(16979605,3),(16979649,5),(16979704,3),(16979763,5),(16979824,3),(16979883,5),(16979928,5),(16979985,7),(16980028,3),(16980078,5),(16980124,3),(16980184,3),(16980238,3)]
private theorem part71 (prev : WindowThrough 4294967296 1139411404193763) : WindowThrough 4294967296 1139528777596929 :=
  gridWindow_sound (e:=25) data71 1139411404193763 prev (by decide +kernel)
private theorem p72 : Nat.Prime 1139528777596921 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 43, 47, 193, 677, 11987]},.lucas {root := 2, primeFactors := [2, 13, 461]}])
private theorem part72 (prev : WindowThrough 4294967296 1139528777596929) : WindowThrough 4294967296 1139533072564217 :=
  single_window_step p72 ⟨569764388798460,by decide⟩ (by decide) prev
private def data73 : List (ℕ × ℕ) := [(16980315,13),(16980373,3),(16980432,13),(16980495,17),(16980547,3),(16980604,3),(16980667,3),(16980723,5),(16980763,3),(16980817,3),(16980877,3),(16980900,11)]
private theorem part73 (prev : WindowThrough 4294967296 1139533072564217) : WindowThrough 4294967296 1139573203664897 :=
  gridWindow_sound (e:=25) data73 1139533072564217 prev (by decide +kernel)
private theorem p74 : Nat.Prime 1139573203664893 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 94964433638741]},.lucas {root := 2, primeFactors := [2, 5, 17, 347, 10163, 79201]},.lucas {root := 2, primeFactors := [2, 5081]},.lucas {root := 3, primeFactors := [2, 5, 127]},.lucas {root := 13, primeFactors := [2, 3, 5, 11]}])
private theorem part74 (prev : WindowThrough 4294967296 1139573203664897) : WindowThrough 4294967296 1139577498632189 :=
  single_window_step p74 ⟨569786601832446,by decide⟩ (by decide) prev
private def data75 : List (ℕ × ℕ) := [(16981008,5),(16981050,13),(16981105,3),(16981128,5),(16981170,7),(16981224,5),(16981275,7),(16981332,7),(16981387,3),(16981450,3),(16981510,3),(16981540,3)]
private theorem part75 (prev : WindowThrough 4294967296 1139577498632189) : WindowThrough 4294967296 1139616153337857 :=
  gridWindow_sound (e:=25) data75 1139577498632189 prev (by decide +kernel)
private theorem p76 : Nat.Prime 1139616153337853 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 29, 61, 161053724327]},.lucas {root := 5, primeFactors := [2, 11, 4261, 1718053]},.lucas {root := 2, primeFactors := [2, 3, 5, 71]},.lucas {root := 5, primeFactors := [2, 3, 7, 113, 181]}])
private theorem part76 (prev : WindowThrough 4294967296 1139616153337857) : WindowThrough 4294967296 1139620448305149 :=
  single_window_step p76 ⟨569808076668926,by decide⟩ (by decide) prev
private def data77 : List (ℕ × ℕ) := [(16981654,3),(16981710,7),(16981743,5),(16981800,7),(16981854,5),(16981887,17)]
private theorem part77 (prev : WindowThrough 4294967296 1139620448305149) : WindowThrough 4294967296 1139639440113665 :=
  gridWindow_sound (e:=25) data77 1139620448305149 prev (by decide +kernel)
private theorem p78 : Nat.Prime 1139639440113649 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 3319, 2384502193]},.lucas {root := 6, primeFactors := [2, 3, 7, 79]},.lucas {root := 7, primeFactors := [2, 3, 1129, 4889]},.lucas {root := 11, primeFactors := [2, 3, 47]},.lucas {root := 3, primeFactors := [2, 13, 47]}])
private theorem part78 (prev : WindowThrough 4294967296 1139639440113665) : WindowThrough 4294967296 1139643735080945 :=
  single_window_step p78 ⟨569819720056824,by decide⟩ (by decide) prev
private def data79 : List (ℕ × ℕ) := [(16981995,11),(16982058,5),(16982079,5),(16982139,5),(16982190,7),(16982238,5),(16982277,7),(16982317,3),(16982344,3),(16982403,5),(16982463,5),(16982490,11),(16982548,3),(16982610,7),(16982655,7),(16982710,3),(16982770,3),(16982815,3),(16982850,7),(16982899,3),(16982959,3),(16983007,3),(16983052,3)]
private theorem part79 (prev : WindowThrough 4294967296 1139643735080945) : WindowThrough 4294967296 1139717621940225 :=
  gridWindow_sound (e:=25) data79 1139643735080945 prev (by decide +kernel)
private theorem p80 : Nat.Prime 1139717621940221 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 163, 193, 463, 677, 5779]},.lucas {root := 2, primeFactors := [2, 3, 107]}])
private theorem part80 (prev : WindowThrough 4294967296 1139717621940225) : WindowThrough 4294967296 1139721916907517 :=
  single_window_step p80 ⟨569858810970110,by decide⟩ (by decide) prev
private def data81 : List (ℕ × ℕ) := [(16983175,3),(16983219,5),(16983273,5),(16983322,3),(16983373,3),(16983402,17),(16983462,11),(16983525,17),(16983583,3),(16983634,3),(16983688,3)]
private theorem part81 (prev : WindowThrough 4294967296 1139721916907517) : WindowThrough 4294967296 1139760303177729 :=
  gridWindow_sound (e:=25) data81 1139721916907517 prev (by decide +kernel)
private theorem p82 : Nat.Prime 1139760303177647 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 197, 1061, 6961, 391679]},.lucas {root := 2, primeFactors := [2, 5, 53]},.lucas {root := 13, primeFactors := [2, 3, 5, 29]},.lucas {root := 7, primeFactors := [2, 7, 101, 277]}])
private theorem part82 (prev : WindowThrough 4294967296 1139760303177729) : WindowThrough 4294967296 1139764598144943 :=
  single_window_step p82 ⟨569880151588823,by decide⟩ (by decide) prev
private def data83 : List (ℕ × ℕ) := [(16983810,7),(16983873,5),(16983919,3),(16983982,3),(16984030,3),(16984068,5),(16984129,3),(16984173,5),(16984207,3),(16984257,7),(16984317,31),(16984375,3),(16984428,5),(16984489,3),(16984537,3),(16984599,5),(16984657,3),(16984719,5),(16984780,3),(16984834,3),(16984888,3),(16984939,3),(16985002,3),(16985058,5),(16985083,3)]
private theorem part83 (prev : WindowThrough 4294967296 1139764598144943) : WindowThrough 4294967296 1139853920043009 :=
  gridWindow_sound (e:=25) data83 1139764598144943 prev (by decide +kernel)
private theorem p84 : Nat.Prime 1139853920042987 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 4219, 135085792847]},.lucas {root := 2, primeFactors := [2, 3, 19, 37]},.lucas {root := 5, primeFactors := [2, 1471, 45916313]},.lucas {root := 6, primeFactors := [2, 3, 5, 7]},.lucas {root := 5, primeFactors := [2, 13, 19, 1223]},.lucas {root := 5, primeFactors := [2, 13, 47]}])
private theorem part84 (prev : WindowThrough 4294967296 1139853920043009) : WindowThrough 4294967296 1139858215010283 :=
  single_window_step p84 ⟨569926960021493,by decide⟩ (by decide) prev
private def data85 : List (ℕ × ℕ) := [(16985178,5),(16985233,3),(16985292,11),(16985338,3)]
private theorem part85 (prev : WindowThrough 4294967296 1139858215010283) : WindowThrough 4294967296 1139871032803329 :=
  gridWindow_sound (e:=25) data85 1139858215010283 prev (by decide +kernel)
private theorem p86 : Nat.Prime 1139871032803313 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 2531, 68777, 409261]},.lucas {root := 2, primeFactors := [2, 5, 11, 23]},.lucas {root := 3, primeFactors := [2, 8597]},.lucas {root := 2, primeFactors := [2, 7, 307]},.lucas {root := 2, primeFactors := [2, 3, 5, 19, 359]}])
private theorem part86 (prev : WindowThrough 4294967296 1139871032803329) : WindowThrough 4294967296 1139875327770609 :=
  single_window_step p86 ⟨569935516401656,by decide⟩ (by decide) prev
private def data87 : List (ℕ × ℕ) := [(16985409,5),(16985467,3),(16985529,5),(16985574,5),(16985629,3),(16985688,5),(16985745,13),(16985800,3),(16985844,5),(16985892,13),(16985955,11),(16986018,5),(16986075,7),(16986087,11)]
private theorem part87 (prev : WindowThrough 4294967296 1139875327770609) : WindowThrough 4294967296 1139921297342465 :=
  gridWindow_sound (e:=25) data87 1139875327770609 prev (by decide +kernel)
private theorem p88 : Nat.Prime 1139921297342437 := by primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2, 3, 7, 257, 7543352771]},.lucas {root := 2, primeFactors := [2, 5, 754335277]},.lucas {root := 2, primeFactors := [2, 3, 31, 2027783]},.lucas {root := 5, primeFactors := [2, 1013891]},.lucas {root := 2, primeFactors := [2, 5, 53, 1913]},.lucas {root := 3, primeFactors := [2, 239]}])
private theorem part88 (prev : WindowThrough 4294967296 1139921297342465) : WindowThrough 4294967296 1139925592309733 :=
  single_window_step p88 ⟨569960648671218,by decide⟩ (by decide) prev
private def data89 : List (ℕ × ℕ) := [(16986210,7),(16986270,19),(16986328,3),(16986390,7),(16986447,11),(16986484,3)]
private theorem part89 (prev : WindowThrough 4294967296 1139925592309733) : WindowThrough 4294967296 1139947939561473 :=
  gridWindow_sound (e:=25) data89 1139925592309733 prev (by decide +kernel)
private theorem p90 : Nat.Prime 1139947939561439 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 7, 1291, 63071148587]},.lucas {root := 2, primeFactors := [2, 3, 5, 43]},.lucas {root := 2, primeFactors := [2, 112261, 280913]},.lucas {root := 6, primeFactors := [2, 3, 5, 1871]},.lucas {root := 14, primeFactors := [2, 5, 11, 17]},.lucas {root := 3, primeFactors := [2, 97, 181]}])
private theorem part90 (prev : WindowThrough 4294967296 1139947939561473) : WindowThrough 4294967296 1139952234528735 :=
  single_window_step p90 ⟨569973969780719,by decide⟩ (by decide) prev
private def data91 : List (ℕ × ℕ) := [(16986594,5),(16986652,3),(16986699,5),(16986760,3),(16986820,3),(16986874,3),(16986909,5),(16986939,5)]
private theorem part91 (prev : WindowThrough 4294967296 1139952234528735) : WindowThrough 4294967296 1139978474094593 :=
  gridWindow_sound (e:=25) data91 1139952234528735 prev (by decide +kernel)
private theorem p92 : Nat.Prime 1139978474094587 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 1187, 68599017577]},.lucas {root := 2, primeFactors := [2, 593]},.lucas {root := 5, primeFactors := [2, 3, 17, 113, 495973]},.lucas {root := 2, primeFactors := [2, 3, 23, 599]}])
private theorem part92 (prev : WindowThrough 4294967296 1139978474094593) : WindowThrough 4294967296 1139982769061883 :=
  single_window_step p92 ⟨569989237047293,by decide⟩ (by decide) prev
private def data93 : List (ℕ × ℕ) := [(16987057,3),(16987093,3),(16987149,5),(16987179,5),(16987215,11),(16987270,3),(16987293,5)]
private theorem part93 (prev : WindowThrough 4294967296 1139982769061883) : WindowThrough 4294967296 1140002230632449 :=
  gridWindow_sound (e:=25) data93 1139982769061883 prev (by decide +kernel)
private theorem p94 : Nat.Prime 1140002230632439 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 37, 353, 1721, 8452733]},.lucas {root := 3, primeFactors := [2, 5, 43]},.lucas {root := 2, primeFactors := [2, 109, 19387]},.lucas {root := 2, primeFactors := [2, 3, 359]}])
private theorem part94 (prev : WindowThrough 4294967296 1140002230632449) : WindowThrough 4294967296 1140006525599735 :=
  single_window_step p94 ⟨570001115316219,by decide⟩ (by decide) prev
private def data95 : List (ℕ × ℕ) := [(16987410,13),(16987459,3),(16987474,3),(16987525,3),(16987582,3),(16987624,3),(16987678,3),(16987728,5),(16987774,3),(16987827,7),(16987858,3),(16987908,5),(16987938,5)]
private theorem part95 (prev : WindowThrough 4294967296 1140006525599735) : WindowThrough 4294967296 1140045515849729 :=
  gridWindow_sound (e:=25) data95 1140006525599735 prev (by decide +kernel)
private theorem p96 : Nat.Prime 1140045515849717 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 7, 23, 1770257012189]},.lucas {root := 2, primeFactors := [2, 7, 197, 320931293]},.lucas {root := 2, primeFactors := [2, 11, 1109, 6577]},.lucas {root := 2, primeFactors := [2, 277]},.lucas {root := 5, primeFactors := [2, 3, 137]}])
private theorem part96 (prev : WindowThrough 4294967296 1140045515849729) : WindowThrough 4294967296 1140049810817013 :=
  single_window_step p96 ⟨570022757924858,by decide⟩ (by decide) prev
private def data97 : List (ℕ × ℕ) := [(16988062,3),(16988125,3),(16988188,3),(16988227,3),(16988290,3),(16988353,3),(16988413,3),(16988470,3),(16988517,17),(16988575,3),(16988619,5),(16988680,3),(16988743,3),(16988803,3),(16988860,3),(16988917,3),(16988968,3),(16988997,7),(16989057,7),(16989108,5),(16989169,3),(16989219,5),(16989280,3),(16989342,17),(16989393,5),(16989454,3),(16989505,3),(16989568,3),(16989618,5),(16989652,3)]
private theorem part97 (prev : WindowThrough 4294967296 1140049810817013) : WindowThrough 4294967296 1140160540442625 :=
  gridWindow_sound (e:=25) data97 1140049810817013 prev (by decide +kernel)
private theorem p98 : Nat.Prime 1140160540442617 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 7, 11, 205656663139]},.lucas {root := 7, primeFactors := [2, 3, 19, 1804005817]},.lucas {root := 5, primeFactors := [2, 3, 31, 2424739]},.lucas {root := 2, primeFactors := [2, 3, 404123]},.lucas {root := 2, primeFactors := [2, 202061]},.lucas {root := 2, primeFactors := [2, 5, 10103]},.lucas {root := 5, primeFactors := [2, 5051]},.lucas {root := 2, primeFactors := [2, 5, 101]}])
private theorem part98 (prev : WindowThrough 4294967296 1140160540442625) : WindowThrough 4294967296 1140164835409913 :=
  single_window_step p98 ⟨570080270221308,by decide⟩ (by decide) prev
private def data99 : List (ℕ × ℕ) := [(16989778,3),(16989823,3),(16989882,11),(16989933,5),(16989970,3),(16990029,5),(16990077,11),(16990137,7),(16990192,3),(16990245,11),(16990290,13),(16990344,5),(16990404,5),(16990462,3),(16990519,3),(16990575,11),(16990618,3),(16990653,5),(16990707,11),(16990753,3),(16990813,3),(16990863,5),(16990890,23),(16990939,3),(16990978,3),(16991025,17),(16991085,11),(16991118,5),(16991173,3),(16991223,5),(16991269,3),(16991290,3),(16991353,3),(16991388,5),(16991449,3),(16991503,3),(16991565,7),(16991617,3),(16991680,3),(16991737,3),(16991775,7),(16991820,13)]
private theorem part99 (prev : WindowThrough 4294967296 1140164835409913) : WindowThrough 4294967296 1140306032459777 :=
  gridWindow_sound (e:=25) data99 1140164835409913 prev (by decide +kernel)
private theorem p100 : Nat.Prime 1140306032459771 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 11, 17, 159403, 3825457]},.lucas {root := 5, primeFactors := [2, 3, 31, 857]},.lucas {root := 5, primeFactors := [2, 3, 79697]},.lucas {root := 3, primeFactors := [2, 17, 293]}])
private theorem part100 (prev : WindowThrough 4294967296 1140306032459777) : WindowThrough 4294967296 1140310327427067 :=
  single_window_step p100 ⟨570153016229885,by decide⟩ (by decide) prev
private def data101 : List (ℕ × ℕ) := [(16991947,3),(16992007,3),(16992070,3),(16992112,3),(16992163,3),(16992210,7),(16992243,5),(16992304,3),(16992360,13),(16992418,3),(16992460,3),(16992522,7),(16992544,3)]
private theorem part101 (prev : WindowThrough 4294967296 1140310327427067) : WindowThrough 4294967296 1140354619277313 :=
  gridWindow_sound (e:=25) data101 1140310327427067 prev (by decide +kernel)
private theorem p102 : Nat.Prime 1140354619277297 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 23, 509, 10273, 592621]},.lucas {root := 10, primeFactors := [2, 3, 107]},.lucas {root := 6, primeFactors := [2, 3, 5, 7, 17, 83]}])
private theorem part102 (prev : WindowThrough 4294967296 1140354619277313) : WindowThrough 4294967296 1140358914244593 :=
  single_window_step p102 ⟨570177309638648,by decide⟩ (by decide) prev
private def data103 : List (ℕ × ℕ) := [(16992648,5),(16992705,17),(16992765,13),(16992825,7),(16992877,3),(16992934,3),(16992964,3)]
private theorem part103 (prev : WindowThrough 4294967296 1140358914244593) : WindowThrough 4294967296 1140382805000193 :=
  gridWindow_sound (e:=25) data103 1140358914244593 prev (by decide +kernel)
private theorem p104 : Nat.Prime 1140382805000177 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 83, 878719, 977243]},.lucas {root := 12, primeFactors := [2, 3, 137, 1069]},.lucas {root := 6, primeFactors := [2, 3, 89]},.lucas {root := 5, primeFactors := [2, 7, 29, 83]}])
private theorem part104 (prev : WindowThrough 4294967296 1140382805000193) : WindowThrough 4294967296 1140387099967473 :=
  single_window_step p104 ⟨570191402500088,by decide⟩ (by decide) prev
private def data105 : List (ℕ × ℕ) := [(16993063,3),(16993098,5),(16993159,3),(16993197,7),(16993249,3),(16993308,5),(16993344,5),(16993390,3),(16993437,17),(16993489,3),(16993504,3),(16993563,5),(16993605,11),(16993662,13),(16993689,5),(16993749,5),(16993803,5),(16993857,11),(16993920,13),(16993957,3)]
private theorem part105 (prev : WindowThrough 4294967296 1140387099967473) : WindowThrough 4294967296 1140449444102145 :=
  gridWindow_sound (e:=25) data105 1140387099967473 prev (by decide +kernel)
private theorem p106 : Nat.Prime 1140449444102131 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 31, 823, 1490023967]},.lucas {root := 5, primeFactors := [2, 19, 37, 383, 2767]},.lucas {root := 3, primeFactors := [2, 3, 461]}])
private theorem part106 (prev : WindowThrough 4294967296 1140449444102145) : WindowThrough 4294967296 1140453739069427 :=
  single_window_step p106 ⟨570224722051065,by decide⟩ (by decide) prev
private def data107 : List (ℕ × ℕ) := [(16994050,3),(16994098,3),(16994154,5),(16994208,5),(16994245,3),(16994298,5),(16994350,3),(16994385,11)]
private theorem part107 (prev : WindowThrough 4294967296 1140453739069427) : WindowThrough 4294967296 1140478166695937 :=
  gridWindow_sound (e:=25) data107 1140453739069427 prev (by decide +kernel)
private theorem p108 : Nat.Prime 1140478166695909 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 95039847224659]},.lucas {root := 2, primeFactors := [2, 3, 7, 197, 1571, 30089]},.lucas {root := 2, primeFactors := [2, 5, 157]},.lucas {root := 3, primeFactors := [2, 3761]},.lucas {root := 3, primeFactors := [2, 5, 47]}])
private theorem part108 (prev : WindowThrough 4294967296 1140478166695937) : WindowThrough 4294967296 1140482461663205 :=
  single_window_step p108 ⟨570239083347954,by decide⟩ (by decide) prev
private def data109 : List (ℕ × ℕ) := [(16994512,3),(16994550,11),(16994613,5),(16994674,3),(16994725,3),(16994754,5),(16994817,13),(16994880,11),(16994923,3),(16994985,19),(16995048,5),(16995082,3),(16995132,13),(16995195,11),(16995258,5),(16995318,5),(16995342,11),(16995387,7),(16995433,3),(16995453,5)]
private theorem part109 (prev : WindowThrough 4294967296 1140482461663205) : WindowThrough 4294967296 1140549838962689 :=
  gridWindow_sound (e:=25) data109 1140482461663205 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1137056487047169) : WindowThrough 4294967296 1140549838962689 := part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors036
