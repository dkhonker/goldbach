import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors046
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(17465595,17),(17465655,7),(17465715,7),(17465742,11),(17465800,3),(17465860,3),(17465917,3),(17465970,7),(17466028,3),(17466043,3),(17466105,11),(17466168,5),(17466193,3),(17466243,5),(17466274,3),(17466318,5),(17466364,3),(17466397,3),(17466453,5),(17466507,11),(17466570,23),(17466627,7)]
private theorem part0 (prev : WindowThrough 4294967296 1172097984364545) : WindowThrough 4294967296 1172169790849025 :=
  gridWindow_sound (e:=25) data0 1172097984364545 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1172169790848989 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 23, 499, 25533018011]},.lucas {root := 2, primeFactors := [2, 5, 73, 34976737]},.lucas {root := 5, primeFactors := [2, 3, 121447]},.lucas {root := 5, primeFactors := [2, 3, 13, 173]}])
private theorem part1 (prev : WindowThrough 4294967296 1172169790849025) : WindowThrough 4294967296 1172174085816285 :=
  single_window_step p1 ⟨586084895424494,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(17466742,3),(17466802,3),(17466859,3),(17466919,3),(17466978,5),(17467033,3),(17467080,7),(17467138,3),(17467149,5),(17467212,13),(17467257,7),(17467285,3)]
private theorem part2 (prev : WindowThrough 4294967296 1172174085816285) : WindowThrough 4294967296 1172213948481537 :=
  gridWindow_sound (e:=25) data2 1172174085816285 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1172213948481533 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 11351, 213367073]},.lucas {root := 7, primeFactors := [2, 5, 227]},.lucas {root := 3, primeFactors := [2, 6667721]},.lucas {root := 3, primeFactors := [2, 5, 166693]},.lucas {root := 5, primeFactors := [2, 3, 29, 479]}])
private theorem part3 (prev : WindowThrough 4294967296 1172213948481537) : WindowThrough 4294967296 1172218243448829 :=
  single_window_step p3 ⟨586106974240766,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(17467389,5),(17467444,3),(17467485,11)]
private theorem part4 (prev : WindowThrough 4294967296 1172218243448829) : WindowThrough 4294967296 1172227370254337 :=
  gridWindow_sound (e:=25) data4 1172218243448829 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1172227370254313 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 127, 661, 27733, 62939]},.lucas {root := 2, primeFactors := [2, 3, 2311]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 11]},.lucas {root := 2, primeFactors := [2, 31469]},.lucas {root := 2, primeFactors := [2, 7867]},.lucas {root := 3, primeFactors := [2, 3, 19, 23]}])
private theorem part5 (prev : WindowThrough 4294967296 1172227370254337) : WindowThrough 4294967296 1172231665221609 :=
  single_window_step p5 ⟨586113685127156,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(17467608,5)]
private theorem part6 (prev : WindowThrough 4294967296 1172231665221609) : WindowThrough 4294967296 1172235624644609 :=
  gridWindow_sound (e:=25) data6 1172231665221609 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1172235624644573 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 47, 20161, 309275129]},.lucas {root := 13, primeFactors := [2, 3, 5, 7]},.lucas {root := 3, primeFactors := [2, 149, 259459]},.lucas {root := 7, primeFactors := [2, 3, 83, 521]}])
private theorem part7 (prev : WindowThrough 4294967296 1172235624644609) : WindowThrough 4294967296 1172239919611869 :=
  single_window_step p7 ⟨586117812322286,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(17467734,5),(17467795,3),(17467858,3),(17467905,17)]
private theorem part8 (prev : WindowThrough 4294967296 1172239919611869) : WindowThrough 4294967296 1172255555977217 :=
  gridWindow_sound (e:=25) data8 1172239919611869 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1172255555977211 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 17, 1609, 4285656257]},.lucas {root := 7, primeFactors := [2, 3, 67]},.lucas {root := 3, primeFactors := [2, 7, 31, 308587]},.lucas {root := 2, primeFactors := [2, 3, 51431]},.lucas {root := 7, primeFactors := [2, 5, 37, 139]}])
private theorem part9 (prev : WindowThrough 4294967296 1172255555977217) : WindowThrough 4294967296 1172259850944507 :=
  single_window_step p9 ⟨586127777988605,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(17468023,3),(17468068,3),(17468125,3),(17468185,3),(17468229,5),(17468287,3),(17468340,7),(17468364,5),(17468427,7),(17468485,3),(17468538,5),(17468598,5),(17468653,3),(17468685,7),(17468742,7),(17468749,3)]
private theorem part10 (prev : WindowThrough 4294967296 1172259850944507) : WindowThrough 4294967296 1172312195858433 :=
  gridWindow_sound (e:=25) data10 1172259850944507 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1172312195858417 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 17, 743, 761, 7622561]},.lucas {root := 13, primeFactors := [2, 5, 11, 61, 71]}])
private theorem part11 (prev : WindowThrough 4294967296 1172312195858433) : WindowThrough 4294967296 1172316490825713 :=
  single_window_step p11 ⟨586156097929208,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(17468839,3),(17468895,7),(17468950,3),(17468998,3),(17469055,3),(17469112,3),(17469160,3),(17469222,7),(17469274,3),(17469334,3),(17469382,3),(17469405,11),(17469465,11),(17469528,5),(17469588,5),(17469642,7),(17469669,5),(17469717,11),(17469763,3),(17469825,13),(17469888,5),(17469927,11),(17469990,13),(17470042,3),(17470093,3),(17470132,3),(17470182,19),(17470219,3),(17470279,3),(17470335,7),(17470392,11),(17470455,11),(17470518,5),(17470554,5),(17470593,5),(17470645,3),(17470708,3),(17470753,3),(17470812,13),(17470875,17),(17470905,7),(17470957,3),(17471014,3),(17471077,3),(17471122,3),(17471170,3),(17471202,11),(17471248,3),(17471308,3),(17471344,3),(17471388,5),(17471443,3),(17471484,5),(17471545,3),(17471602,3)]
private theorem part12 (prev : WindowThrough 4294967296 1172316490825713) : WindowThrough 4294967296 1172503657447425 :=
  gridWindow_sound (e:=25) data12 1172316490825713 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1172503657447411 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 163, 40507, 5919367]},.lucas {root := 2, primeFactors := [2, 3, 43, 157]},.lucas {root := 3, primeFactors := [2, 3, 17, 131, 443]}])
private theorem part13 (prev : WindowThrough 4294967296 1172503657447425) : WindowThrough 4294967296 1172507952414707 :=
  single_window_step p13 ⟨586251828723705,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(17471722,3),(17471784,5),(17471827,3),(17471884,3),(17471947,3),(17471997,7),(17472058,3),(17472108,5),(17472165,7),(17472210,11),(17472262,3),(17472325,3),(17472343,3)]
private theorem part14 (prev : WindowThrough 4294967296 1172507952414707) : WindowThrough 4294967296 1172553385115649 :=
  gridWindow_sound (e:=25) data14 1172507952414707 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1172553385115633 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 13, 109, 73243, 706117]},.lucas {root := 3, primeFactors := [2, 3, 13, 313]},.lucas {root := 2, primeFactors := [2, 3, 19, 163]}])
private theorem part15 (prev : WindowThrough 4294967296 1172553385115649) : WindowThrough 4294967296 1172557680082929 :=
  single_window_step p15 ⟨586276692557816,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(17472457,3),(17472498,5),(17472534,5),(17472594,5),(17472652,3),(17472693,5),(17472732,7),(17472777,11),(17472814,3),(17472867,11),(17472925,3),(17472987,19),(17473038,5),(17473098,5),(17473138,3),(17473194,5),(17473255,3),(17473288,3),(17473348,3),(17473408,3),(17473467,7),(17473492,3)]
private theorem part16 (prev : WindowThrough 4294967296 1172557680082929) : WindowThrough 4294967296 1172630493200385 :=
  gridWindow_sound (e:=25) data16 1172557680082929 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1172630493200363 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 337, 248543979059]},.lucas {root := 2, primeFactors := [2, 4327, 28720127]},.lucas {root := 3, primeFactors := [2, 3, 7, 103]},.lucas {root := 5, primeFactors := [2, 263, 54601]},.lucas {root := 22, primeFactors := [2, 3, 5, 7, 13]}])
private theorem part17 (prev : WindowThrough 4294967296 1172630493200385) : WindowThrough 4294967296 1172634788167659 :=
  single_window_step p17 ⟨586315246600181,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(17473612,3),(17473663,3),(17473690,3),(17473753,3),(17473815,13),(17473857,11),(17473897,3),(17473959,5),(17474013,5),(17474040,7)]
private theorem part18 (prev : WindowThrough 4294967296 1172634788167659) : WindowThrough 4294967296 1172667268857857 :=
  gridWindow_sound (e:=25) data18 1172634788167659 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1172667268857817 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 5429015133601]},.lucas {root := 13, primeFactors := [2, 3, 5, 29, 78003091]},.lucas {root := 19, primeFactors := [2, 3, 5, 11, 78791]},.lucas {root := 11, primeFactors := [2, 5, 7879]},.lucas {root := 3, primeFactors := [2, 3, 13, 101]}])
private theorem part19 (prev : WindowThrough 4294967296 1172667268857857) : WindowThrough 4294967296 1172671563825113 :=
  single_window_step p19 ⟨586333634428908,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(17474160,7),(17474223,5),(17474284,3),(17474299,3),(17474358,5),(17474418,5),(17474470,3),(17474487,11),(17474548,3),(17474589,5),(17474632,3),(17474677,3),(17474730,19),(17474769,5),(17474818,3),(17474878,3),(17474919,5),(17474974,3),(17475037,3),(17475093,5),(17475105,7)]
private theorem part20 (prev : WindowThrough 4294967296 1172671563825113) : WindowThrough 4294967296 1172738739798017 :=
  gridWindow_sound (e:=25) data20 1172671563825113 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1172738739797981 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 58636936989899]},.lucas {root := 2, primeFactors := [2, 463, 727, 2677, 32537]},.lucas {root := 2, primeFactors := [2, 3, 223]},.lucas {root := 3, primeFactors := [2, 7, 83]}])
private theorem part21 (prev : WindowThrough 4294967296 1172738739798017) : WindowThrough 4294967296 1172743034765277 :=
  single_window_step p21 ⟨586369369898990,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(17475192,31),(17475247,3),(17475303,5),(17475363,5),(17475415,3),(17475478,3),(17475523,3)]
private theorem part22 (prev : WindowThrough 4294967296 1172743034765277) : WindowThrough 4294967296 1172766791303169 :=
  gridWindow_sound (e:=25) data22 1172743034765277 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1172766791303087 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 7, 17, 107, 359, 128279269]},.lucas {root := 2, primeFactors := [2, 3, 13, 91367]},.lucas {root := 11, primeFactors := [2, 11, 4153]},.lucas {root := 5, primeFactors := [2, 3, 173]}])
private theorem part23 (prev : WindowThrough 4294967296 1172766791303169) : WindowThrough 4294967296 1172771086270383 :=
  single_window_step p23 ⟨586383395651543,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(17475637,3),(17475697,3),(17475753,5),(17475814,3),(17475843,5),(17475895,3),(17475943,3),(17475999,5),(17476057,3),(17476104,5),(17476159,3),(17476210,3),(17476270,3),(17476323,5),(17476360,3)]
private theorem part24 (prev : WindowThrough 4294967296 1172771086270383) : WindowThrough 4294967296 1172822961422337 :=
  gridWindow_sound (e:=25) data24 1172771086270383 prev (by decide +kernel)
private theorem p25 : Nat.Prime 1172822961422303 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 643, 911992971557]},.lucas {root := 2, primeFactors := [2, 227998242889]},.lucas {root := 11, primeFactors := [2, 3, 13, 3583, 203953]},.lucas {root := 3, primeFactors := [2, 3, 199]},.lucas {root := 10, primeFactors := [2, 3, 7, 607]}])
private theorem part25 (prev : WindowThrough 4294967296 1172822961422337) : WindowThrough 4294967296 1172827256389599 :=
  single_window_step p25 ⟨586411480711151,by decide⟩ (by decide) prev
private def data26 : List (ℕ × ℕ) := [(17476467,7),(17476530,7),(17476578,5),(17476617,7),(17476669,3),(17476725,11),(17476785,7),(17476845,7),(17476903,3),(17476965,19),(17476998,5),(17477055,7),(17477104,3),(17477155,3)]
private theorem part26 (prev : WindowThrough 4294967296 1172827256389599) : WindowThrough 4294967296 1172876312969217 :=
  gridWindow_sound (e:=25) data26 1172827256389599 prev (by decide +kernel)
private theorem p27 : Nat.Prime 1172876312969191 := by primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2, 3, 5, 1211863, 10753657]},.lucas {root := 5, primeFactors := [2, 3, 17, 109]},.lucas {root := 5, primeFactors := [2, 3, 17, 26357]},.lucas {root := 2, primeFactors := [2, 11, 599]}])
private theorem part27 (prev : WindowThrough 4294967296 1172876312969217) : WindowThrough 4294967296 1172880607936487 :=
  single_window_step p27 ⟨586438156484595,by decide⟩ (by decide) prev
private def data28 : List (ℕ × ℕ) := [(17477259,5),(17477317,3),(17477362,3)]
private theorem part28 (prev : WindowThrough 4294967296 1172880607936487) : WindowThrough 4294967296 1172890204504065 :=
  gridWindow_sound (e:=25) data28 1172880607936487 prev (by decide +kernel)
private theorem p29 : Nat.Prime 1172890204504013 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 15432765848737]},.lucas {root := 7, primeFactors := [2, 3, 17, 19, 157, 1489, 2129]},.lucas {root := 14, primeFactors := [2, 3, 31]},.lucas {root := 3, primeFactors := [2, 7, 19]}])
private theorem part29 (prev : WindowThrough 4294967296 1172890204504065) : WindowThrough 4294967296 1172894499471309 :=
  single_window_step p29 ⟨586445102252006,by decide⟩ (by decide) prev
private def data30 : List (ℕ × ℕ) := [(17477485,3),(17477548,3),(17477590,3),(17477644,3),(17477698,3),(17477754,5),(17477805,29),(17477859,5),(17477914,3),(17477953,3),(17478015,11),(17478073,3),(17478135,7),(17478174,5),(17478237,13),(17478283,3),(17478337,3),(17478397,3),(17478457,3),(17478510,11),(17478570,7),(17478624,5),(17478678,5),(17478735,7),(17478793,3),(17478850,3),(17478913,3),(17478969,5),(17479003,3)]
private theorem part30 (prev : WindowThrough 4294967296 1172894499471309) : WindowThrough 4294967296 1173000330149889 :=
  gridWindow_sound (e:=25) data30 1172894499471309 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1173000330149861 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 17, 7499, 460061471]},.lucas {root := 2, primeFactors := [2, 23, 163]},.lucas {root := 11, primeFactors := [2, 5, 11, 89, 46993]},.lucas {root := 5, primeFactors := [2, 3, 11, 89]}])
private theorem part31 (prev : WindowThrough 4294967296 1173000330149889) : WindowThrough 4294967296 1173004625117157 :=
  single_window_step p31 ⟨586500165074930,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(17479102,3),(17479164,5),(17479225,3),(17479284,5),(17479342,3),(17479405,3),(17479447,3),(17479500,7),(17479542,7),(17479597,3),(17479648,3),(17479707,11),(17479767,7),(17479827,7),(17479890,7),(17479953,5),(17480014,3),(17480074,3),(17480112,11),(17480175,13),(17480229,5),(17480280,19),(17480319,5),(17480379,5),(17480383,3),(17480445,7),(17480490,11),(17480547,19),(17480598,5),(17480658,5),(17480719,3),(17480772,7),(17480827,3),(17480889,5),(17480949,5),(17481010,3),(17481067,3),(17481093,5),(17481153,5),(17481198,5),(17481255,7),(17481310,3),(17481369,5),(17481414,5),(17481475,3),(17481520,3),(17481583,3),(17481622,3)]
private theorem part32 (prev : WindowThrough 4294967296 1173004625117157) : WindowThrough 4294967296 1173176088264705 :=
  gridWindow_sound (e:=25) data32 1173004625117157 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1173176088264701 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 13, 211, 5087, 840767]},.lucas {root := 5, primeFactors := [2, 2543]},.lucas {root := 5, primeFactors := [2, 31, 41]},.lucas {root := 5, primeFactors := [2, 420383]},.lucas {root := 5, primeFactors := [2, 210191]},.lucas {root := 7, primeFactors := [2, 5, 21019]},.lucas {root := 2, primeFactors := [2, 3, 31, 113]}])
private theorem part33 (prev : WindowThrough 4294967296 1173176088264705) : WindowThrough 4294967296 1173180383231997 :=
  single_window_step p33 ⟨586588044132350,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(17481687,11)]
private theorem part34 (prev : WindowThrough 4294967296 1173180383231997) : WindowThrough 4294967296 1173180450340865 :=
  gridWindow_sound (e:=25) data34 1173180383231997 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1173180450340853 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 293295112585213]},.lucas {root := 2, primeFactors := [2, 3, 307, 117541, 677323]},.lucas {root := 10, primeFactors := [2, 3, 5, 653]},.lucas {root := 2, primeFactors := [2, 3, 37, 113]}])
private theorem part35 (prev : WindowThrough 4294967296 1173180450340865) : WindowThrough 4294967296 1173184745308149 :=
  single_window_step p35 ⟨586590225170426,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(17481757,3),(17481820,3),(17481849,5),(17481900,17),(17481955,3),(17482017,11),(17482069,3),(17482098,5),(17482159,3),(17482212,17),(17482272,7),(17482314,5),(17482360,3),(17482423,3),(17482483,3),(17482545,7),(17482597,3),(17482648,3),(17482710,11),(17482755,7),(17482774,3)]
private theorem part36 (prev : WindowThrough 4294967296 1173184745308149) : WindowThrough 4294967296 1173253397676033 :=
  gridWindow_sound (e:=25) data36 1173184745308149 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1173253397675987 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 53329699894363]},.lucas {root := 22, primeFactors := [2, 3, 127, 69986482801]},.lucas {root := 57, primeFactors := [2, 3, 5, 13, 433, 797]}])
private theorem part37 (prev : WindowThrough 4294967296 1173253397676033) : WindowThrough 4294967296 1173257692643283 :=
  single_window_step p37 ⟨586626698837993,by decide⟩ (by decide) prev
private def data38 : List (ℕ × ℕ) := [(17482894,3),(17482950,11),(17482998,5),(17483049,5),(17483089,3),(17483145,7),(17483199,5),(17483245,3),(17483298,5),(17483358,5),(17483418,5),(17483445,11),(17483500,3),(17483563,3),(17483623,3),(17483683,3),(17483718,5),(17483749,3),(17483797,3),(17483854,3),(17483908,3),(17483970,13),(17484027,7),(17484078,5),(17484133,3),(17484172,3),(17484205,3),(17484267,7),(17484322,3),(17484375,17),(17484433,3),(17484490,3),(17484523,3),(17484585,11),(17484625,3),(17484688,3),(17484718,3),(17484774,5),(17484837,17),(17484882,11),(17484940,3),(17484993,5),(17485009,3),(17485063,3)]
private theorem part38 (prev : WindowThrough 4294967296 1173257692643283) : WindowThrough 4294967296 1173407009865729 :=
  gridWindow_sound (e:=25) data38 1173257692643283 prev (by decide +kernel)
private theorem p39 : Nat.Prime 1173407009865721 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 5, 7, 1396913106983]},.lucas {root := 5, primeFactors := [2, 929, 751836979]},.lucas {root := 2, primeFactors := [2, 3, 4640969]},.lucas {root := 3, primeFactors := [2, 47, 12343]},.lucas {root := 7, primeFactors := [2, 3, 11, 17]}])
private theorem part39 (prev : WindowThrough 4294967296 1173407009865729) : WindowThrough 4294967296 1173411304833017 :=
  single_window_step p39 ⟨586703504932860,by decide⟩ (by decide) prev
private def data40 : List (ℕ × ℕ) := [(17485152,11),(17485212,7),(17485272,11),(17485330,3),(17485374,5),(17485402,3),(17485464,5),(17485525,3),(17485579,3),(17485632,7),(17485695,7),(17485743,5),(17485803,5),(17485863,5),(17485917,7),(17485954,3),(17486014,3),(17486067,7),(17486115,7),(17486169,5),(17486230,3),(17486284,3),(17486319,5),(17486380,3),(17486410,3),(17486463,5),(17486494,3),(17486553,5),(17486569,3),(17486632,3),(17486689,3),(17486722,3),(17486760,7),(17486800,3)]
private theorem part40 (prev : WindowThrough 4294967296 1173411304833017) : WindowThrough 4294967296 1173523577962497 :=
  gridWindow_sound (e:=25) data40 1173411304833017 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1173523577962471 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 7, 19, 317, 927811309]},.lucas {root := 2, primeFactors := [2, 3, 509, 151901]},.lucas {root := 12, primeFactors := [2, 5, 7, 31]}])
private theorem part41 (prev : WindowThrough 4294967296 1173523577962497) : WindowThrough 4294967296 1173527872929767 :=
  single_window_step p41 ⟨586761788981235,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(17486923,3),(17486983,3),(17487040,3),(17487078,5),(17487138,5),(17487189,5),(17487249,5),(17487283,3),(17487334,3),(17487358,3),(17487403,3),(17487444,5),(17487504,5),(17487550,3),(17487610,3),(17487672,17),(17487712,3),(17487757,3),(17487813,5),(17487864,5),(17487913,3),(17487975,7),(17488030,3),(17488090,3),(17488122,7)]
private theorem part42 (prev : WindowThrough 4294967296 1173527872929767) : WindowThrough 4294967296 1173612295880705 :=
  gridWindow_sound (e:=25) data42 1173527872929767 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1173612295880659 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 277, 78460509151]},.lucas {root := 3, primeFactors := [2, 3, 5, 174356687]},.lucas {root := 5, primeFactors := [2, 7, 12454049]},.lucas {root := 3, primeFactors := [2, 389189]},.lucas {root := 2, primeFactors := [2, 149, 653]}])
private theorem part43 (prev : WindowThrough 4294967296 1173612295880705) : WindowThrough 4294967296 1173616590847955 :=
  single_window_step p43 ⟨586806147940329,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(17488233,5),(17488270,3),(17488327,3),(17488339,3)]
private theorem part44 (prev : WindowThrough 4294967296 1173616590847955) : WindowThrough 4294967296 1173626858504193 :=
  gridWindow_sound (e:=25) data44 1173616590847955 prev (by decide +kernel)
private theorem p45 : Nat.Prime 1173626858504173 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 197, 496458061973]},.lucas {root := 2, primeFactors := [2, 347, 1567, 228257]},.lucas {root := 3, primeFactors := [2, 3, 29]},.lucas {root := 3, primeFactors := [2, 7, 1019]}])
private theorem part45 (prev : WindowThrough 4294967296 1173626858504193) : WindowThrough 4294967296 1173631153471469 :=
  single_window_step p45 ⟨586813429252086,by decide⟩ (by decide) prev
private def data46 : List (ℕ × ℕ) := [(17488450,3),(17488503,5),(17488540,3),(17488582,3),(17488624,3),(17488674,5),(17488722,19),(17488738,3),(17488795,3),(17488857,7),(17488915,3),(17488978,3),(17489032,3),(17489088,5),(17489149,3),(17489208,5),(17489242,3),(17489299,3),(17489353,3),(17489389,3),(17489425,3),(17489482,3),(17489545,3),(17489598,5),(17489649,5),(17489700,7),(17489758,3),(17489818,3),(17489868,5),(17489908,3),(17489959,3),(17490022,3),(17490049,3),(17490103,3),(17490133,3),(17490172,3),(17490234,5),(17490253,3),(17490313,3),(17490364,3),(17490427,3),(17490484,3),(17490543,5),(17490598,3),(17490640,3),(17490687,7),(17490750,7),(17490808,3),(17490865,3),(17490925,3),(17490960,7),(17491002,7)]
private theorem part46 (prev : WindowThrough 4294967296 1173631153471469) : WindowThrough 4294967296 1173805569409025 :=
  gridWindow_sound (e:=25) data46 1173631153471469 prev (by decide +kernel)
private theorem p47 : Nat.Prime 1173805569408937 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 4007863, 12203153]},.lucas {root := 6, primeFactors := [2, 3, 222659]},.lucas {root := 2, primeFactors := [2, 163, 683]},.lucas {root := 3, primeFactors := [2, 13, 4513]},.lucas {root := 7, primeFactors := [2, 3, 47]}])
private theorem part47 (prev : WindowThrough 4294967296 1173805569409025) : WindowThrough 4294967296 1173809864376233 :=
  single_window_step p47 ⟨586902784704468,by decide⟩ (by decide) prev
private def data48 : List (ℕ × ℕ) := [(17491125,7),(17491180,3),(17491233,5),(17491294,3),(17491342,3),(17491363,3),(17491419,5),(17491468,3),(17491527,7),(17491585,3),(17491629,5),(17491692,7),(17491728,5),(17491767,29),(17491825,3),(17491879,3),(17491939,3),(17491995,7),(17492047,3),(17492082,11),(17492119,3),(17492182,3),(17492232,17),(17492293,3),(17492350,3),(17492383,3),(17492434,3),(17492463,5)]
private theorem part48 (prev : WindowThrough 4294967296 1173809864376233) : WindowThrough 4294967296 1173903615459329 :=
  gridWindow_sound (e:=25) data48 1173809864376233 prev (by decide +kernel)
private theorem p49 : Nat.Prime 1173903615459277 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 13, 331, 1297, 1348331]},.lucas {root := 10, primeFactors := [2, 3]},.lucas {root := 2, primeFactors := [2, 5, 109, 1237]},.lucas {root := 2, primeFactors := [2, 3, 103]}])
private theorem part49 (prev : WindowThrough 4294967296 1173903615459329) : WindowThrough 4294967296 1173907910426573 :=
  single_window_step p49 ⟨586951807729638,by decide⟩ (by decide) prev
private def data50 : List (ℕ × ℕ) := [(17492538,5)]
private theorem part50 (prev : WindowThrough 4294967296 1173907910426573) : WindowThrough 4294967296 1173908648624129 :=
  gridWindow_sound (e:=25) data50 1173907910426573 prev (by decide +kernel)
private theorem p51 : Nat.Prime 1173908648624111 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 7, 67, 149, 859, 1955609]},.lucas {root := 3, primeFactors := [2, 244451]},.lucas {root := 2, primeFactors := [2, 5, 4889]},.lucas {root := 3, primeFactors := [2, 13, 47]}])
private theorem part51 (prev : WindowThrough 4294967296 1173908648624129) : WindowThrough 4294967296 1173912943591407 :=
  single_window_step p51 ⟨586954324312055,by decide⟩ (by decide) prev
private def data52 : List (ℕ × ℕ) := [(17492659,3),(17492688,5),(17492727,13),(17492785,3),(17492839,3),(17492889,5),(17492944,3),(17492989,3),(17493034,3),(17493087,7),(17493148,3),(17493210,19),(17493270,7),(17493282,13)]
private theorem part52 (prev : WindowThrough 4294967296 1173912943591407) : WindowThrough 4294967296 1173958577618945 :=
  gridWindow_sound (e:=25) data52 1173912943591407 prev (by decide +kernel)
private theorem p53 : Nat.Prime 1173958577618921 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 17, 2011, 20113, 42683]},.lucas {root := 3, primeFactors := [2, 3, 5, 67]},.lucas {root := 10, primeFactors := [2, 3, 419]},.lucas {root := 2, primeFactors := [2, 21341]},.lucas {root := 2, primeFactors := [2, 5, 11, 97]}])
private theorem part53 (prev : WindowThrough 4294967296 1173958577618945) : WindowThrough 4294967296 1173962872586217 :=
  single_window_step p53 ⟨586979288809460,by decide⟩ (by decide) prev
private def data54 : List (ℕ × ℕ) := [(17493403,3),(17493448,3),(17493490,3),(17493528,5),(17493589,3),(17493630,13),(17493690,7),(17493714,5)]
private theorem part54 (prev : WindowThrough 4294967296 1173962872586217) : WindowThrough 4294967296 1173987568648193 :=
  gridWindow_sound (e:=25) data54 1173962872586217 prev (by decide +kernel)
private theorem p55 : Nat.Prime 1173987568648159 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 11, 2293, 2903, 242927]},.lucas {root := 2, primeFactors := [2, 3, 191]},.lucas {root := 5, primeFactors := [2, 1451]},.lucas {root := 2, primeFactors := [2, 5, 29]},.lucas {root := 5, primeFactors := [2, 23, 5281]},.lucas {root := 7, primeFactors := [2, 3, 5, 11]}])
private theorem part55 (prev : WindowThrough 4294967296 1173987568648193) : WindowThrough 4294967296 1173991863615455 :=
  single_window_step p55 ⟨586993784324079,by decide⟩ (by decide) prev
private def data56 : List (ℕ × ℕ) := [(17493795,7)]
private theorem part56 (prev : WindowThrough 4294967296 1173991863615455) : WindowThrough 4294967296 1173993004466177 :=
  gridWindow_sound (e:=25) data56 1173991863615455 prev (by decide +kernel)
private theorem p57 : Nat.Prime 1173993004466173 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 11, 349, 509, 1193, 4663]},.lucas {root := 3, primeFactors := [2, 149]},.lucas {root := 3, primeFactors := [2, 3, 7, 37]}])
private theorem part57 (prev : WindowThrough 4294967296 1173993004466177) : WindowThrough 4294967296 1173997299433469 :=
  single_window_step p57 ⟨586996502233086,by decide⟩ (by decide) prev
private def data58 : List (ℕ × ℕ) := [(17493909,5),(17493954,5),(17494015,3),(17494074,5),(17494117,3),(17494162,3),(17494212,7),(17494260,11),(17494299,5),(17494360,3),(17494410,7),(17494465,3),(17494515,7),(17494540,3),(17494590,7),(17494635,7),(17494695,7),(17494750,3),(17494812,11),(17494873,3),(17494932,17),(17494990,3),(17495053,3),(17495100,17),(17495158,3),(17495212,3),(17495254,3),(17495310,11),(17495362,3),(17495409,5),(17495472,7),(17495529,5),(17495589,5),(17495652,13),(17495703,5),(17495757,23),(17495817,7),(17495842,3),(17495904,5),(17495955,7),(17496007,3),(17496025,3),(17496088,3),(17496150,11),(17496205,3),(17496264,5),(17496324,5),(17496367,3),(17496427,3),(17496483,5),(17496544,3),(17496558,5),(17496619,3),(17496622,3)]
private theorem part58 (prev : WindowThrough 4294967296 1173997299433469) : WindowThrough 4294967296 1174182721224705 :=
  gridWindow_sound (e:=25) data58 1173997299433469 prev (by decide +kernel)
private theorem p59 : Nat.Prime 1174182721224683 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 17, 157, 16920522253]},.lucas {root := 2, primeFactors := [2, 3, 131, 419, 8563]},.lucas {root := 2, primeFactors := [2, 3, 1427]},.lucas {root := 2, primeFactors := [2, 23, 31]}])
private theorem part59 (prev : WindowThrough 4294967296 1174182721224705) : WindowThrough 4294967296 1174187016191979 :=
  single_window_step p59 ⟨587091360612341,by decide⟩ (by decide) prev
private def data60 : List (ℕ × ℕ) := [(17496735,7),(17496789,5),(17496850,3),(17496895,3),(17496955,3),(17497018,3),(17497069,3),(17497108,3)]
private theorem part60 (prev : WindowThrough 4294967296 1174187016191979) : WindowThrough 4294967296 1174215336132609 :=
  gridWindow_sound (e:=25) data60 1174187016191979 prev (by decide +kernel)
private theorem p61 : Nat.Prime 1174215336132479 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 17, 6947, 52183, 95267]},.lucas {root := 2, primeFactors := [2, 23, 151]},.lucas {root := 3, primeFactors := [2, 3, 13, 223]},.lucas {root := 2, primeFactors := [2, 19, 23, 109]}])
private theorem part61 (prev : WindowThrough 4294967296 1174215336132609) : WindowThrough 4294967296 1174219631099775 :=
  single_window_step p61 ⟨587107668066239,by decide⟩ (by decide) prev
private def data62 : List (ℕ × ℕ) := [(17497207,3),(17497264,3),(17497323,5),(17497377,13),(17497440,19),(17497488,5),(17497549,3),(17497578,5)]
private theorem part62 (prev : WindowThrough 4294967296 1174219631099775) : WindowThrough 4294967296 1174246877298689 :=
  gridWindow_sound (e:=25) data62 1174219631099775 prev (by decide +kernel)
private theorem p63 : Nat.Prime 1174246877298659 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 239, 2456583425311]},.lucas {root := 11, primeFactors := [2, 3, 5, 7, 19, 37, 41, 405857]},.lucas {root := 5, primeFactors := [2, 11, 1153]},.lucas {root := 5, primeFactors := [2, 3]}])
private theorem part63 (prev : WindowThrough 4294967296 1174246877298689) : WindowThrough 4294967296 1174251172265955 :=
  single_window_step p63 ⟨587123438649329,by decide⟩ (by decide) prev
private def data64 : List (ℕ × ℕ) := [(17497705,3),(17497768,3),(17497819,3),(17497855,3),(17497890,7),(17497939,3),(17497963,3)]
private theorem part64 (prev : WindowThrough 4294967296 1174251172265955) : WindowThrough 4294967296 1174272714211329 :=
  gridWindow_sound (e:=25) data64 1174251172265955 prev (by decide +kernel)
private theorem p65 : Nat.Prime 1174272714211309 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 43, 281, 2053, 3944791]},.lucas {root := 2, primeFactors := [2, 3, 19]},.lucas {root := 3, primeFactors := [2, 3, 5, 53, 827]}])
private theorem part65 (prev : WindowThrough 4294967296 1174272714211329) : WindowThrough 4294967296 1174277009178605 :=
  single_window_step p65 ⟨587136357105654,by decide⟩ (by decide) prev
private def data66 : List (ℕ × ℕ) := [(17498083,3),(17498137,3),(17498187,11),(17498238,5),(17498298,5),(17498358,5),(17498418,5),(17498473,3),(17498499,5),(17498557,3),(17498613,5),(17498664,5),(17498725,3),(17498772,7),(17498823,5),(17498868,5),(17498925,7),(17498979,5),(17499033,5),(17499094,3),(17499157,3),(17499220,3),(17499280,3),(17499318,5)]
private theorem part66 (prev : WindowThrough 4294967296 1174277009178605) : WindowThrough 4294967296 1174363646722049 :=
  gridWindow_sound (e:=25) data66 1174277009178605 prev (by decide +kernel)
private theorem p67 : Nat.Prime 1174363646721959 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 7, 11, 43, 1481, 2443781]},.lucas {root := 3, primeFactors := [2, 5, 37]},.lucas {root := 2, primeFactors := [2, 5, 19, 59, 109]}])
private theorem part67 (prev : WindowThrough 4294967296 1174363646722049) : WindowThrough 4294967296 1174367941689255 :=
  single_window_step p67 ⟨587181823360979,by decide⟩ (by decide) prev
private def data68 : List (ℕ × ℕ) := [(17499442,3),(17499502,3),(17499559,3),(17499573,5)]
private theorem part68 (prev : WindowThrough 4294967296 1174367941689255) : WindowThrough 4294967296 1174380759482369 :=
  gridWindow_sound (e:=25) data68 1174367941689255 prev (by decide +kernel)
private theorem p69 : Nat.Prime 1174380759482353 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 3697, 6617870117]},.lucas {root := 5, primeFactors := [2, 3, 7, 11]},.lucas {root := 2, primeFactors := [2, 11, 13, 11569703]},.lucas {root := 5, primeFactors := [2, 83, 69697]},.lucas {root := 5, primeFactors := [2, 3, 11]}])
private theorem part69 (prev : WindowThrough 4294967296 1174380759482369) : WindowThrough 4294967296 1174385054449649 :=
  single_window_step p69 ⟨587190379741176,by decide⟩ (by decide) prev
private def data70 : List (ℕ × ℕ) := [(17499678,5),(17499733,3),(17499789,5),(17499820,3),(17499874,3),(17499903,5),(17499960,11),(17499969,5)]
private theorem part70 (prev : WindowThrough 4294967296 1174385054449649) : WindowThrough 4294967296 1174407334592513 :=
  gridWindow_sound (e:=25) data70 1174385054449649 prev (by decide +kernel)
private theorem p71 : Nat.Prime 1174407334592501 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 31, 347, 43670441]},.lucas {root := 6, primeFactors := [2, 5, 11, 99251]},.lucas {root := 10, primeFactors := [2, 5, 397]}])
private theorem part71 (prev : WindowThrough 4294967296 1174407334592513) : WindowThrough 4294967296 1174411629559797 :=
  single_window_step p71 ⟨587203667296250,by decide⟩ (by decide) prev
private def data72 : List (ℕ × ℕ) := [(17500092,7),(17500150,3),(17500188,5),(17500248,5),(17500305,7),(17500354,3),(17500410,7),(17500459,3),(17500483,3),(17500545,13)]
private theorem part72 (prev : WindowThrough 4294967296 1174411629559797) : WindowThrough 4294967296 1174445989298177 :=
  gridWindow_sound (e:=25) data72 1174411629559797 prev (by decide +kernel)
private theorem p73 : Nat.Prime 1174445989298171 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 17, 327673, 21083537]},.lucas {root := 5, primeFactors := [2, 3, 37, 41]},.lucas {root := 3, primeFactors := [2, 17, 77513]},.lucas {root := 3, primeFactors := [2, 9689]},.lucas {root := 3, primeFactors := [2, 7, 173]}])
private theorem part73 (prev : WindowThrough 4294967296 1174445989298177) : WindowThrough 4294967296 1174450284265467 :=
  single_window_step p73 ⟨587222994649085,by decide⟩ (by decide) prev
private def data74 : List (ℕ × ℕ) := [(17500660,3),(17500708,3),(17500770,11),(17500818,5),(17500849,3),(17500912,3),(17500965,13),(17501023,3),(17501074,3),(17501137,3),(17501200,3),(17501229,5),(17501284,3),(17501319,5),(17501350,3),(17501410,3),(17501443,3),(17501494,3),(17501547,11),(17501599,3),(17501635,3),(17501697,7),(17501749,3),(17501788,3),(17501848,3),(17501907,7),(17501970,7),(17502030,29),(17502037,3),(17502097,3),(17502142,3),(17502198,5),(17502234,5)]
private theorem part74 (prev : WindowThrough 4294967296 1174450284265467) : WindowThrough 4294967296 1174559336169473 :=
  gridWindow_sound (e:=25) data74 1174450284265467 prev (by decide +kernel)
private theorem p75 : Nat.Prime 1174559336169451 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 7, 11, 2713, 4447, 8429]},.lucas {root := 5, primeFactors := [2, 3, 113]},.lucas {root := 3, primeFactors := [2, 3, 13, 19]},.lucas {root := 2, primeFactors := [2, 7, 43]}])
private theorem part75 (prev : WindowThrough 4294967296 1174559336169473) : WindowThrough 4294967296 1174563631136747 :=
  single_window_step p75 ⟨587279668084725,by decide⟩ (by decide) prev
private def data76 : List (ℕ × ℕ) := [(17502355,3),(17502387,11),(17502450,17),(17502495,7),(17502552,7),(17502589,3),(17502652,3),(17502705,7),(17502754,3),(17502795,11),(17502855,19),(17502913,3),(17502967,3),(17503020,7),(17503045,3),(17503104,5),(17503165,3),(17503227,11),(17503273,3),(17503312,3),(17503375,3),(17503419,5),(17503465,3)]
private theorem part76 (prev : WindowThrough 4294967296 1174563631136747) : WindowThrough 4294967296 1174641947181057 :=
  gridWindow_sound (e:=25) data76 1174563631136747 prev (by decide +kernel)
private theorem p77 : Nat.Prime 1174641947181047 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 601, 977239556723]},.lucas {root := 2, primeFactors := [2, 11, 13, 61, 56015107]},.lucas {root := 2, primeFactors := [2, 3, 7, 313, 4261]},.lucas {root := 2, primeFactors := [2, 3, 5, 71]}])
private theorem part77 (prev : WindowThrough 4294967296 1174641947181057) : WindowThrough 4294967296 1174646242148343 :=
  single_window_step p77 ⟨587320973590523,by decide⟩ (by decide) prev
private def data78 : List (ℕ × ℕ) := [(17503557,7),(17503620,7),(17503660,3),(17503717,3),(17503768,3),(17503812,7),(17503873,3),(17503914,5)]
private theorem part78 (prev : WindowThrough 4294967296 1174646242148343) : WindowThrough 4294967296 1174672079060993 :=
  gridWindow_sound (e:=25) data78 1174646242148343 prev (by decide +kernel)
private theorem p79 : Nat.Prime 1174672079060981 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 131, 811, 3779, 146291]},.lucas {root := 2, primeFactors := [2, 1889]},.lucas {root := 3, primeFactors := [2, 59]},.lucas {root := 2, primeFactors := [2, 5, 14629]},.lucas {root := 2, primeFactors := [2, 3, 23, 53]}])
private theorem part79 (prev : WindowThrough 4294967296 1174672079060993) : WindowThrough 4294967296 1174676374028277 :=
  single_window_step p79 ⟨587336039530490,by decide⟩ (by decide) prev
private def data80 : List (ℕ × ℕ) := [(17504034,5),(17504082,7)]
private theorem part80 (prev : WindowThrough 4294967296 1174676374028277) : WindowThrough 4294967296 1174683353350145 :=
  gridWindow_sound (e:=25) data80 1174676374028277 prev (by decide +kernel)
private theorem p81 : Nat.Prime 1174683353349959 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 61, 2406199, 4001561]},.lucas {root := 15, primeFactors := [2, 3, 19, 21107]},.lucas {root := 2, primeFactors := [2, 61, 173]},.lucas {root := 3, primeFactors := [2, 5, 71, 1409]},.lucas {root := 3, primeFactors := [2, 11]}])
private theorem part81 (prev : WindowThrough 4294967296 1174683353350145) : WindowThrough 4294967296 1174687648317255 :=
  single_window_step p81 ⟨587341676674979,by decide⟩ (by decide) prev
private def data82 : List (ℕ × ℕ) := [(17504209,3),(17504260,3),(17504314,3),(17504365,3),(17504418,5),(17504469,5),(17504532,7),(17504584,3),(17504605,3),(17504665,3),(17504727,17),(17504775,7),(17504833,3),(17504839,3)]
private theorem part82 (prev : WindowThrough 4294967296 1174687648317255) : WindowThrough 4294967296 1174734154760193 :=
  gridWindow_sound (e:=25) data82 1174687648317255 prev (by decide +kernel)
private theorem p83 : Nat.Prime 1174734154760137 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 2316371, 21131009]},.lucas {root := 2, primeFactors := [2, 5, 7, 33091]},.lucas {root := 3, primeFactors := [2, 3, 5, 1103]},.lucas {root := 5, primeFactors := [2, 19, 29]},.lucas {root := 3, primeFactors := [2, 197, 419]}])
private theorem part83 (prev : WindowThrough 4294967296 1174734154760193) : WindowThrough 4294967296 1174738449727433 :=
  single_window_step p83 ⟨587367077380068,by decide⟩ (by decide) prev
private def data84 : List (ℕ × ℕ) := [(17504959,3),(17505019,3),(17505069,5),(17505132,7),(17505162,7),(17505225,7),(17505288,5),(17505345,7),(17505358,3)]
private theorem part84 (prev : WindowThrough 4294967296 1174738449727433) : WindowThrough 4294967296 1174768984260609 :=
  gridWindow_sound (e:=25) data84 1174738449727433 prev (by decide +kernel)
private theorem p85 : Nat.Prime 1174768984260581 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 1014641, 57890869]},.lucas {root := 3, primeFactors := [2, 5, 11, 1153]},.lucas {root := 5, primeFactors := [2, 3]},.lucas {root := 10, primeFactors := [2, 3, 7, 421, 1637]},.lucas {root := 2, primeFactors := [2, 409]}])
private theorem part85 (prev : WindowThrough 4294967296 1174768984260609) : WindowThrough 4294967296 1174773279227877 :=
  single_window_step p85 ⟨587384492130290,by decide⟩ (by decide) prev
private def data86 : List (ℕ × ℕ) := [(17505463,3),(17505523,3),(17505579,5),(17505630,17),(17505685,3),(17505733,3),(17505778,3),(17505828,5),(17505844,3),(17505903,5),(17505949,3),(17505999,5),(17506038,5),(17506072,3),(17506122,7),(17506159,3),(17506215,11),(17506248,5)]
private theorem part86 (prev : WindowThrough 4294967296 1174773279227877) : WindowThrough 4294967296 1174828711149569 :=
  gridWindow_sound (e:=25) data86 1174773279227877 prev (by decide +kernel)
private theorem p87 : Nat.Prime 1174828711149563 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 109, 769874646887]},.lucas {root := 5, primeFactors := [2, 7321, 52579883]},.lucas {root := 7, primeFactors := [2, 3, 5, 61]},.lucas {root := 2, primeFactors := [2, 677, 38833]},.lucas {root := 5, primeFactors := [2, 3, 809]}])
private theorem part87 (prev : WindowThrough 4294967296 1174828711149569) : WindowThrough 4294967296 1174833006116859 :=
  single_window_step p87 ⟨587414355574781,by decide⟩ (by decide) prev
private def data88 : List (ℕ × ℕ) := [(17506353,5),(17506395,7),(17506449,5),(17506470,11),(17506533,5),(17506569,5),(17506632,7),(17506657,3),(17506698,5),(17506750,3),(17506813,3),(17506875,7),(17506885,3)]
private theorem part88 (prev : WindowThrough 4294967296 1174833006116859) : WindowThrough 4294967296 1174871459495937 :=
  gridWindow_sound (e:=25) data88 1174833006116859 prev (by decide +kernel)
private theorem p89 : Nat.Prime 1174871459495927 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 47, 151, 5827, 14204977]},.lucas {root := 2, primeFactors := [2, 3, 971]},.lucas {root := 7, primeFactors := [2, 3, 295937]},.lucas {root := 3, primeFactors := [2, 17]}])
private theorem part89 (prev : WindowThrough 4294967296 1174871459495937) : WindowThrough 4294967296 1174875754463223 :=
  single_window_step p89 ⟨587435729747963,by decide⟩ (by decide) prev
private def data90 : List (ℕ × ℕ) := [(17507010,7),(17507065,3),(17507112,29),(17507175,13),(17507230,3),(17507263,3),(17507322,11),(17507368,3),(17507410,3),(17507458,3),(17507512,3),(17507560,3),(17507622,19),(17507667,11),(17507728,3),(17507784,5),(17507839,3),(17507893,3),(17507938,3),(17507997,7),(17508060,7),(17508109,3),(17508154,3),(17508210,11),(17508250,3),(17508309,5),(17508360,11),(17508417,7),(17508459,5),(17508493,3),(17508549,5),(17508603,5),(17508649,3),(17508703,3),(17508765,7),(17508802,3),(17508859,3),(17508879,5),(17508927,17)]
private theorem part90 (prev : WindowThrough 4294967296 1174875754463223) : WindowThrough 4294967296 1175008495796225 :=
  gridWindow_sound (e:=25) data90 1174875754463223 prev (by decide +kernel)
private theorem p91 : Nat.Prime 1175008495796189 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 53, 67, 82723774697]},.lucas {root := 3, primeFactors := [2, 10340471837]},.lucas {root := 2, primeFactors := [2, 23, 191, 588463]},.lucas {root := 3, primeFactors := [2, 3, 7, 14011]},.lucas {root := 2, primeFactors := [2, 3, 5, 467]}])
private theorem part91 (prev : WindowThrough 4294967296 1175008495796225) : WindowThrough 4294967296 1175012790763485 :=
  single_window_step p91 ⟨587504247898094,by decide⟩ (by decide) prev
private def data92 : List (ℕ × ℕ) := [(17509030,3),(17509087,3),(17509132,3),(17509195,3),(17509258,3),(17509299,5)]
private theorem part92 (prev : WindowThrough 4294967296 1175012790763485) : WindowThrough 4294967296 1175033460293633 :=
  gridWindow_sound (e:=25) data92 1175012790763485 prev (by decide +kernel)
private theorem p93 : Nat.Prime 1175033460293593 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 37, 97, 368692081]},.lucas {root := 23, primeFactors := [2, 3, 5, 29, 52973]},.lucas {root := 2, primeFactors := [2, 17, 19, 41]}])
private theorem part93 (prev : WindowThrough 4294967296 1175033460293633) : WindowThrough 4294967296 1175037755260889 :=
  single_window_step p93 ⟨587516730146796,by decide⟩ (by decide) prev
private def data94 : List (ℕ × ℕ) := [(17509419,5),(17509464,5),(17509527,11),(17509549,3)]
private theorem part94 (prev : WindowThrough 4294967296 1175037755260889) : WindowThrough 4294967296 1175050237509633 :=
  gridWindow_sound (e:=25) data94 1175037755260889 prev (by decide +kernel)
private theorem p95 : Nat.Prime 1175050237509613 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 29, 1125527047423]},.lucas {root := 3, primeFactors := [2, 3, 187587841237]},.lucas {root := 5, primeFactors := [2, 3, 571, 587, 46639]},.lucas {root := 6, primeFactors := [2, 3, 2591]},.lucas {root := 7, primeFactors := [2, 5, 7, 37]}])
private theorem part95 (prev : WindowThrough 4294967296 1175050237509633) : WindowThrough 4294967296 1175054532476909 :=
  single_window_step p95 ⟨587525118754806,by decide⟩ (by decide) prev
private def data96 : List (ℕ × ℕ) := [(17509654,3),(17509708,3),(17509759,3),(17509789,3),(17509827,11),(17509888,3),(17509914,5)]
private theorem part96 (prev : WindowThrough 4294967296 1175054532476909) : WindowThrough 4294967296 1175074732244993 :=
  gridWindow_sound (e:=25) data96 1175054532476909 prev (by decide +kernel)
private theorem p97 : Nat.Prime 1175074732244969 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 41, 3582544915381]},.lucas {root := 6, primeFactors := [2, 3, 5, 59709081923]},.lucas {root := 2, primeFactors := [2, 7, 5477, 778699]},.lucas {root := 2, primeFactors := [2, 37]},.lucas {root := 3, primeFactors := [2, 3, 43261]},.lucas {root := 2, primeFactors := [2, 3, 5, 7, 103]}])
private theorem part97 (prev : WindowThrough 4294967296 1175074732244993) : WindowThrough 4294967296 1175079027212265 :=
  single_window_step p97 ⟨587537366122484,by decide⟩ (by decide) prev
private def data98 : List (ℕ × ℕ) := [(17510023,3),(17510083,3),(17510139,5),(17510178,5),(17510229,5)]
private theorem part98 (prev : WindowThrough 4294967296 1175079027212265) : WindowThrough 4294967296 1175095871537153 :=
  gridWindow_sound (e:=25) data98 1175079027212265 prev (by decide +kernel)
private theorem p99 : Nat.Prime 1175095871537141 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 7, 41, 43, 283, 16823119]},.lucas {root := 3, primeFactors := [2, 3, 13, 215681]},.lucas {root := 6, primeFactors := [2, 5, 337]}])
private theorem part99 (prev : WindowThrough 4294967296 1175095871537153) : WindowThrough 4294967296 1175100166504437 :=
  single_window_step p99 ⟨587547935768570,by decide⟩ (by decide) prev
private def data100 : List (ℕ × ℕ) := [(17510335,3),(17510394,5),(17510452,3),(17510503,3),(17510539,3)]
private theorem part100 (prev : WindowThrough 4294967296 1175100166504437) : WindowThrough 4294967296 1175116675284993 :=
  gridWindow_sound (e:=25) data100 1175100166504437 prev (by decide +kernel)
private theorem p101 : Nat.Prime 1175116675284949 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 11, 1423, 6256078043]},.lucas {root := 3, primeFactors := [2, 3, 79]},.lucas {root := 2, primeFactors := [2, 44267, 70663]},.lucas {root := 2, primeFactors := [2, 22133]},.lucas {root := 2, primeFactors := [2, 11, 503]},.lucas {root := 3, primeFactors := [2, 3, 11777]},.lucas {root := 3, primeFactors := [2, 23]}])
private theorem part101 (prev : WindowThrough 4294967296 1175116675284993) : WindowThrough 4294967296 1175120970252245 :=
  single_window_step p101 ⟨587558337642474,by decide⟩ (by decide) prev
private def data102 : List (ℕ × ℕ) := [(17510655,7),(17510709,5),(17510754,5),(17510790,7),(17510844,5),(17510907,7),(17510959,3),(17511018,5),(17511033,5)]
private theorem part102 (prev : WindowThrough 4294967296 1175120970252245) : WindowThrough 4294967296 1175149827063809 :=
  gridWindow_sound (e:=25) data102 1175120970252245 prev (by decide +kernel)
private theorem p103 : Nat.Prime 1175149827063781 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 19585830451063]},.lucas {root := 3, primeFactors := [2, 3, 97, 33652629641]},.lucas {root := 6, primeFactors := [2, 5, 7, 17169709]},.lucas {root := 2, primeFactors := [2, 3, 59, 24251]},.lucas {root := 6, primeFactors := [2, 5, 97]}])
private theorem part103 (prev : WindowThrough 4294967296 1175149827063809) : WindowThrough 4294967296 1175154122031077 :=
  single_window_step p103 ⟨587574913531890,by decide⟩ (by decide) prev
private def data104 : List (ℕ × ℕ) := [(17511147,7),(17511210,7),(17511265,3),(17511325,3),(17511378,5),(17511438,5),(17511475,3),(17511538,3),(17511595,3),(17511648,5),(17511708,5),(17511759,5),(17511805,3),(17511862,3),(17511892,3),(17511949,3),(17512002,7),(17512054,3),(17512117,3),(17512179,5),(17512240,3),(17512300,3),(17512338,5),(17512399,3),(17512438,3),(17512488,5),(17512540,3),(17512564,3)]
private theorem part104 (prev : WindowThrough 4294967296 1175154122031077) : WindowThrough 4294967296 1175252570734593 :=
  gridWindow_sound (e:=25) data104 1175154122031077 prev (by decide +kernel)
private theorem p105 : Nat.Prime 1175252570734577 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 109, 1571, 9883, 43403]},.lucas {root := 2, primeFactors := [2, 5, 157]},.lucas {root := 2, primeFactors := [2, 3, 61]},.lucas {root := 2, primeFactors := [2, 21701]},.lucas {root := 2, primeFactors := [2, 5, 7, 31]}])
private theorem part105 (prev : WindowThrough 4294967296 1175252570734593) : WindowThrough 4294967296 1175256865701873 :=
  single_window_step p105 ⟨587626285367288,by decide⟩ (by decide) prev
private def data106 : List (ℕ × ℕ) := [(17512684,3),(17512708,3),(17512767,11),(17512812,13),(17512873,3),(17512932,7),(17512984,3),(17513014,3),(17513077,3),(17513133,5),(17513175,7)]
private theorem part106 (prev : WindowThrough 4294967296 1175256865701873) : WindowThrough 4294967296 1175293574250497 :=
  gridWindow_sound (e:=25) data106 1175256865701873 prev (by decide +kernel)
private theorem p107 : Nat.Prime 1175293574250473 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 19423, 7563800483]},.lucas {root := 3, primeFactors := [2, 3, 13, 83]},.lucas {root := 2, primeFactors := [2, 7, 540271463]},.lucas {root := 5, primeFactors := [2, 103, 107, 127, 193]}])
private theorem part107 (prev : WindowThrough 4294967296 1175293574250497) : WindowThrough 4294967296 1175297869217769 :=
  single_window_step p107 ⟨587646787125236,by decide⟩ (by decide) prev
private def data108 : List (ℕ × ℕ) := [(17513287,3),(17513349,5),(17513409,5),(17513464,3),(17513503,3),(17513562,7),(17513622,11),(17513685,11),(17513742,7),(17513800,3),(17513857,3),(17513890,3),(17513950,3),(17514007,3),(17514064,3),(17514105,13),(17514160,3),(17514210,17),(17514252,11),(17514300,11),(17514363,5),(17514420,13),(17514469,3),(17514528,5),(17514570,7),(17514595,3),(17514654,5),(17514703,3)]
private theorem part108 (prev : WindowThrough 4294967296 1175297869217769) : WindowThrough 4294967296 1175396116594689 :=
  gridWindow_sound (e:=25) data108 1175297869217769 prev (by decide +kernel)
private theorem p109 : Nat.Prime 1175396116594673 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 7, 67, 449, 2213, 157639]},.lucas {root := 2, primeFactors := [2, 7, 79]},.lucas {root := 3, primeFactors := [2, 3, 13, 43, 47]}])
private theorem part109 (prev : WindowThrough 4294967296 1175396116594689) : WindowThrough 4294967296 1175400411561969 :=
  single_window_step p109 ⟨587698058297336,by decide⟩ (by decide) prev
private def data110 : List (ℕ × ℕ) := [(17514802,3),(17514862,3),(17514918,5),(17514972,11),(17515029,5),(17515092,11),(17515144,3),(17515198,3),(17515260,13),(17515320,7),(17515375,3),(17515420,3),(17515464,5)]
private theorem part110 (prev : WindowThrough 4294967296 1175400411561969) : WindowThrough 4294967296 1175447186440193 :=
  gridWindow_sound (e:=25) data110 1175400411561969 prev (by decide +kernel)
private theorem p111 : Nat.Prime 1175447186440169 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 449, 327240308029]},.lucas {root := 2, primeFactors := [2, 3, 17, 1604119157]},.lucas {root := 2, primeFactors := [2, 19, 21106831]},.lucas {root := 6, primeFactors := [2, 3, 5, 703561]},.lucas {root := 23, primeFactors := [2, 3, 5, 11, 13, 41]}])
private theorem part111 (prev : WindowThrough 4294967296 1175447186440193) : WindowThrough 4294967296 1175451481407465 :=
  single_window_step p111 ⟨587723593220084,by decide⟩ (by decide) prev
private def data112 : List (ℕ × ℕ) := [(17515575,17),(17515638,5),(17515698,5),(17515758,5),(17515809,5),(17515840,3),(17515899,5),(17515948,3),(17515978,3),(17516019,5),(17516067,11),(17516128,3),(17516187,7),(17516232,11),(17516278,3),(17516337,11),(17516397,7),(17516443,3)]
private theorem part112 (prev : WindowThrough 4294967296 1175451481407465) : WindowThrough 4294967296 1175512886018049 :=
  gridWindow_sound (e:=25) data112 1175451481407465 prev (by decide +kernel)
private theorem p113 : Nat.Prime 1175512886018027 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 587756443009013]},.lucas {root := 2, primeFactors := [2, 146939110752253]},.lucas {root := 20, primeFactors := [2, 3, 7, 13, 379, 355038589]},.lucas {root := 2, primeFactors := [2, 3, 593, 16631]},.lucas {root := 19, primeFactors := [2, 5, 1663]},.lucas {root := 3, primeFactors := [2, 3, 277]}])
private theorem part113 (prev : WindowThrough 4294967296 1175512886018049) : WindowThrough 4294967296 1175517180985323 :=
  single_window_step p113 ⟨587756443009013,by decide⟩ (by decide) prev
private def data114 : List (ℕ × ℕ) := [(17516545,3),(17516572,3),(17516629,3),(17516683,3),(17516698,3),(17516760,11),(17516817,7),(17516869,3),(17516908,3),(17516965,3),(17517028,3),(17517060,7),(17517118,3),(17517180,13),(17517219,5)]
private theorem part114 (prev : WindowThrough 4294967296 1175517180985323) : WindowThrough 4294967296 1175564962496513 :=
  gridWindow_sound (e:=25) data114 1175517180985323 prev (by decide +kernel)
private theorem p115 : Nat.Prime 1175564962496461 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 373, 52527478217]},.lucas {root := 3, primeFactors := [2, 6565934777]},.lucas {root := 3, primeFactors := [2, 29, 73, 317, 1223]},.lucas {root := 5, primeFactors := [2, 13, 47]}])
private theorem part115 (prev : WindowThrough 4294967296 1175564962496513) : WindowThrough 4294967296 1175569257463757 :=
  single_window_step p115 ⟨587782481248230,by decide⟩ (by decide) prev
private def data116 : List (ℕ × ℕ) := [(17517327,11)]
private theorem part116 (prev : WindowThrough 4294967296 1175569257463757) : WindowThrough 4294967296 1175572210253825 :=
  gridWindow_sound (e:=25) data116 1175569257463757 prev (by decide +kernel)
private theorem p117 : Nat.Prime 1175572210253767 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 13, 239, 443, 142348561]},.lucas {root := 7, primeFactors := [2, 3, 5, 593119]},.lucas {root := 3, primeFactors := [2, 3, 83, 397]}])
private theorem part117 (prev : WindowThrough 4294967296 1175572210253825) : WindowThrough 4294967296 1175576505221063 :=
  single_window_step p117 ⟨587786105126883,by decide⟩ (by decide) prev
private def data118 : List (ℕ × ℕ) := [(17517453,5),(17517510,7),(17517543,5),(17517600,11),(17517658,3)]
private theorem part118 (prev : WindowThrough 4294967296 1175576505221063) : WindowThrough 4294967296 1175594423287809 :=
  gridWindow_sound (e:=25) data118 1175576505221063 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1172097984364545) : WindowThrough 4294967296 1175594423287809 := part118 (part117 (part116 (part115 (part114 (part113 (part112 (part111 (part110 (part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors046
