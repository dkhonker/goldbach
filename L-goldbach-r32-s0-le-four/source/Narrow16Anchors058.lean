import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors058
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(18091192,3),(18091254,5),(18091317,11),(18091378,3),(18091423,3),(18091483,3),(18091545,7),(18091599,5),(18091653,5),(18091714,3),(18091767,7),(18091822,3),(18091885,3),(18091929,5)]
private theorem part0 (prev : WindowThrough 4294967296 1214082766077953) : WindowThrough 4294967296 1214133097725953 :=
  gridWindow_sound (e:=25) data0 1214082766077953 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1214133097725829 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 37, 15887, 910709]},.lucas {root := 5, primeFactors := [2, 13, 47]},.lucas {root := 2, primeFactors := [2, 19, 23, 521]}])
private theorem part1 (prev : WindowThrough 4294967296 1214133097725953) : WindowThrough 4294967296 1214137392693125 :=
  single_window_step p1 ⟨607066548862914,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(18092022,7),(18092083,3),(18092133,5),(18092188,3),(18092244,5),(18092304,5)]
private theorem part2 (prev : WindowThrough 4294967296 1214137392693125) : WindowThrough 4294967296 1214158263549953 :=
  gridWindow_sound (e:=25) data2 1214137392693125 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1214158263549943 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 192757, 1049817701]},.lucas {root := 2, primeFactors := [2, 3, 16063]},.lucas {root := 5, primeFactors := [2, 3, 2677]},.lucas {root := 2, primeFactors := [2, 3, 223]},.lucas {root := 2, primeFactors := [2, 5, 10498177]},.lucas {root := 5, primeFactors := [2, 3, 13, 701]}])
private theorem part3 (prev : WindowThrough 4294967296 1214158263549953) : WindowThrough 4294967296 1214162558517239 :=
  single_window_step p3 ⟨607079131774971,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(18092419,3),(18092482,3),(18092518,3),(18092563,3),(18092622,17),(18092665,3),(18092715,7),(18092757,7),(18092802,11),(18092854,3),(18092913,5),(18092964,5),(18092997,17),(18093055,3),(18093112,3),(18093175,3),(18093237,7),(18093295,3),(18093358,3),(18093414,5),(18093462,11),(18093525,13),(18093564,5),(18093600,11),(18093655,3),(18093718,3),(18093748,3),(18093802,3),(18093855,7),(18093915,13),(18093978,5),(18094030,3),(18094089,5),(18094147,3),(18094182,7),(18094230,13),(18094279,3),(18094330,3),(18094380,7),(18094440,11),(18094479,5),(18094540,3),(18094590,7),(18094642,3),(18094705,3),(18094750,3)]
private theorem part4 (prev : WindowThrough 4294967296 1214162558517239) : WindowThrough 4294967296 1214322411831297 :=
  gridWindow_sound (e:=25) data4 1214162558517239 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1214322411831241 := by primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2, 3, 5, 17, 595256084231]},.lucas {root := 7, primeFactors := [2, 5, 29, 167, 12291061]},.lucas {root := 2, primeFactors := [2, 3, 5, 127, 1613]},.lucas {root := 3, primeFactors := [2, 13, 31]}])
private theorem part5 (prev : WindowThrough 4294967296 1214322411831297) : WindowThrough 4294967296 1214326706798537 :=
  single_window_step p5 ⟨607161205915620,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(18094857,7),(18094878,5),(18094927,3),(18094987,3),(18095022,7),(18095052,7),(18095115,7),(18095169,5),(18095224,3),(18095274,5)]
private theorem part6 (prev : WindowThrough 4294967296 1214326706798537) : WindowThrough 4294967296 1214357576876033 :=
  gridWindow_sound (e:=25) data6 1214326706798537 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1214357576876029 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 13, 864927049057]},.lucas {root := 5, primeFactors := [2, 3, 7, 23, 55960601]},.lucas {root := 6, primeFactors := [2, 5, 17, 109, 151]}])
private theorem part7 (prev : WindowThrough 4294967296 1214357576876033) : WindowThrough 4294967296 1214361871843325 :=
  single_window_step p7 ⟨607178788438014,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(18095395,3),(18095434,3),(18095478,5),(18095508,5)]
private theorem part8 (prev : WindowThrough 4294967296 1214361871843325) : WindowThrough 4294967296 1214373280350209 :=
  gridWindow_sound (e:=25) data8 1214361871843325 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1214373280350161 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 7, 89, 1567, 15549097]},.lucas {root := 3, primeFactors := [2, 3, 29]},.lucas {root := 5, primeFactors := [2, 3, 59, 79, 139]}])
private theorem part9 (prev : WindowThrough 4294967296 1214373280350209) : WindowThrough 4294967296 1214377575317457 :=
  single_window_step p9 ⟨607186640175080,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(18095629,3),(18095692,3),(18095752,3),(18095784,5),(18095832,13),(18095884,3),(18095928,5),(18095970,7),(18096033,5),(18096060,7),(18096123,5),(18096178,3),(18096240,7),(18096297,13),(18096339,5),(18096399,5),(18096448,3),(18096507,17),(18096567,11),(18096630,11),(18096649,3),(18096702,7),(18096754,3),(18096817,3)]
private theorem part10 (prev : WindowThrough 4294967296 1214377575317457) : WindowThrough 4294967296 1214461125853185 :=
  gridWindow_sound (e:=25) data10 1214377575317457 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1214461125853133 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 871837, 348247759]},.lucas {root := 2, primeFactors := [2, 3, 7, 97, 107]},.lucas {root := 17, primeFactors := [2, 3, 71, 817483]},.lucas {root := 2, primeFactors := [2, 3, 136247]},.lucas {root := 5, primeFactors := [2, 11, 563]}])
private theorem part11 (prev : WindowThrough 4294967296 1214461125853185) : WindowThrough 4294967296 1214465420820429 :=
  single_window_step p11 ⟨607230562926566,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(18096927,11),(18096984,5),(18097038,5),(18097050,13),(18097113,5),(18097165,3),(18097219,3),(18097258,3)]
private theorem part12 (prev : WindowThrough 4294967296 1214465420820429) : WindowThrough 4294967296 1214490720862209 :=
  gridWindow_sound (e:=25) data12 1214465420820429 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1214490720862193 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 37, 2051504596051]},.lucas {root := 2, primeFactors := [2, 3, 5, 7, 13, 103, 107, 1049]},.lucas {root := 3, primeFactors := [2, 131]}])
private theorem part13 (prev : WindowThrough 4294967296 1214490720862209) : WindowThrough 4294967296 1214495015829489 :=
  single_window_step p13 ⟨607245360431096,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(18097384,3),(18097425,7),(18097480,3),(18097543,3),(18097605,7),(18097633,3),(18097683,5),(18097717,3),(18097780,3),(18097837,3),(18097873,3),(18097930,3),(18097978,3),(18098014,3),(18098067,7),(18098128,3),(18098179,3),(18098242,3),(18098298,5),(18098325,11),(18098364,5),(18098412,7),(18098475,7),(18098532,7),(18098580,7),(18098620,3),(18098677,3),(18098727,7),(18098787,11),(18098847,7),(18098887,3),(18098934,5),(18098992,3),(18099048,5),(18099094,3),(18099150,11),(18099195,13),(18099243,5),(18099304,3),(18099367,3),(18099385,3)]
private theorem part14 (prev : WindowThrough 4294967296 1214495015829489) : WindowThrough 4294967296 1214633461415937 :=
  gridWindow_sound (e:=25) data14 1214495015829489 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1214633461415861 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 8273, 7340949241]},.lucas {root := 3, primeFactors := [2, 11, 47]},.lucas {root := 7, primeFactors := [2, 3, 5, 61174577]},.lucas {root := 3, primeFactors := [2, 3823411]},.lucas {root := 2, primeFactors := [2, 3, 5, 127447]},.lucas {root := 3, primeFactors := [2, 3, 11, 1931]},.lucas {root := 2, primeFactors := [2, 5, 193]}])
private theorem part15 (prev : WindowThrough 4294967296 1214633461415937) : WindowThrough 4294967296 1214637756383157 :=
  single_window_step p15 ⟨607316730707930,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(18099495,7),(18099540,7),(18099603,5),(18099640,3),(18099693,5),(18099742,3),(18099798,5),(18099859,3),(18099895,3),(18099948,5),(18100008,5),(18100063,3),(18100123,3),(18100177,3),(18100224,5),(18100270,3),(18100324,3),(18100378,3),(18100438,3),(18100477,3),(18100534,3),(18100552,3),(18100609,3),(18100672,3),(18100707,13),(18100755,7),(18100818,5),(18100863,5),(18100914,5)]
private theorem part16 (prev : WindowThrough 4294967296 1214637756383157) : WindowThrough 4294967296 1214736070868993 :=
  gridWindow_sound (e:=25) data16 1214637756383157 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1214736070868989 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5431, 13103, 1422493]},.lucas {root := 3, primeFactors := [2, 3, 5, 181]},.lucas {root := 5, primeFactors := [2, 6551]},.lucas {root := 17, primeFactors := [2, 5, 131]},.lucas {root := 5, primeFactors := [2, 3, 17, 19, 367]}])
private theorem part17 (prev : WindowThrough 4294967296 1214736070868993) : WindowThrough 4294967296 1214740365836285 :=
  single_window_step p17 ⟨607368035434494,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(18101040,11)]
private theorem part18 (prev : WindowThrough 4294967296 1214740365836285) : WindowThrough 4294967296 1214744526585857 :=
  gridWindow_sound (e:=25) data18 1214740365836285 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1214744526585841 := by primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2, 3, 5, 547, 9253081403]},.lucas {root := 2, primeFactors := [2, 17, 277, 982489]},.lucas {root := 11, primeFactors := [2, 3, 13, 47, 67]}])
private theorem part19 (prev : WindowThrough 4294967296 1214744526585857) : WindowThrough 4294967296 1214748821553137 :=
  single_window_step p19 ⟨607372263292920,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(18101157,7),(18101205,7),(18101259,5),(18101295,11),(18101335,3),(18101392,3),(18101440,3),(18101490,7),(18101548,3),(18101605,3),(18101665,3),(18101722,3),(18101773,3),(18101832,11),(18101877,7),(18101917,3),(18101962,3)]
private theorem part20 (prev : WindowThrough 4294967296 1214748821553137) : WindowThrough 4294967296 1214806400958465 :=
  gridWindow_sound (e:=25) data20 1214748821553137 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1214806400958439 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 113, 597249951307]},.lucas {root := 2, primeFactors := [2, 3, 99541658551]},.lucas {root := 3, primeFactors := [2, 3, 5, 663611057]},.lucas {root := 3, primeFactors := [2, 89, 466019]},.lucas {root := 2, primeFactors := [2, 7, 33287]},.lucas {root := 5, primeFactors := [2, 11, 17, 89]}])
private theorem part21 (prev : WindowThrough 4294967296 1214806400958465) : WindowThrough 4294967296 1214810695925735 :=
  single_window_step p21 ⟨607403200479219,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(18102088,3),(18102150,7),(18102168,5),(18102223,3),(18102280,3),(18102333,5),(18102384,5),(18102444,5),(18102489,5),(18102549,5),(18102564,5),(18102627,7),(18102654,5)]
private theorem part22 (prev : WindowThrough 4294967296 1214810695925735) : WindowThrough 4294967296 1214852840292353 :=
  gridWindow_sound (e:=25) data22 1214810695925735 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1214852840292251 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 5, 31, 1789, 87621691]},.lucas {root := 6, primeFactors := [2, 3, 149]},.lucas {root := 2, primeFactors := [2, 3, 5, 13, 199, 1129]},.lucas {root := 11, primeFactors := [2, 3, 47]}])
private theorem part23 (prev : WindowThrough 4294967296 1214852840292353) : WindowThrough 4294967296 1214857135259547 :=
  single_window_step p23 ⟨607426420146125,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(18102762,37),(18102798,5),(18102853,3),(18102909,5),(18102963,5),(18103008,5),(18103035,11),(18103098,5),(18103143,5),(18103177,3),(18103225,3),(18103282,3),(18103324,3),(18103378,3),(18103438,3),(18103459,3),(18103518,5),(18103579,3),(18103618,3),(18103669,3),(18103717,3),(18103744,3),(18103792,3),(18103854,5),(18103897,3),(18103939,3),(18104002,3),(18104034,5),(18104073,5),(18104130,13),(18104179,3),(18104229,5),(18104289,5),(18104352,11),(18104407,3),(18104467,3),(18104520,11),(18104577,7),(18104614,3),(18104668,3),(18104724,5),(18104758,3),(18104820,11),(18104872,3),(18104932,3),(18104995,3),(18105054,5),(18105117,11),(18105147,7),(18105210,7),(18105249,5),(18105297,11),(18105352,3),(18105399,5),(18105453,5),(18105507,11),(18105567,7),(18105625,3),(18105637,3),(18105700,3),(18105747,13),(18105783,5),(18105825,7),(18105879,5)]
private theorem part24 (prev : WindowThrough 4294967296 1214857135259547) : WindowThrough 4294967296 1215069266378753 :=
  gridWindow_sound (e:=25) data24 1214857135259547 prev (by decide +kernel)
private def data25 : List (ℕ × ℕ) := [(18105934,3),(18105997,3),(18106054,3),(18106098,5),(18106140,7),(18106200,11),(18106249,3),(18106302,7),(18106329,5),(18106374,5),(18106425,7),(18106482,19),(18106537,3),(18106594,3),(18106648,3),(18106692,17),(18106735,3),(18106797,11),(18106860,11),(18106920,17),(18106980,7),(18107043,5),(18107104,3),(18107130,11),(18107188,3),(18107250,13),(18107310,7),(18107362,3),(18107419,3),(18107467,3),(18107494,3)]
private theorem part25 (prev : WindowThrough 4294967296 1215069266378753) : WindowThrough 4294967296 1215177647194113 :=
  gridWindow_sound (e:=25) data25 1215069266378753 prev (by decide +kernel)
private theorem p26 : Nat.Prime 1215177647194099 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 7, 37, 260655865979]},.lucas {root := 2, primeFactors := [2, 8543, 15255523]},.lucas {root := 5, primeFactors := [2, 4271]},.lucas {root := 7, primeFactors := [2, 5, 7, 61]},.lucas {root := 5, primeFactors := [2, 3, 229, 3701]},.lucas {root := 2, primeFactors := [2, 5, 37]}])
private theorem part26 (prev : WindowThrough 4294967296 1215177647194113) : WindowThrough 4294967296 1215181942161395 :=
  single_window_step p26 ⟨607588823597049,by decide⟩ (by decide) prev
private def data27 : List (ℕ × ℕ) := [(18107620,3),(18107662,3),(18107718,5),(18107767,3)]
private theorem part27 (prev : WindowThrough 4294967296 1215181942161395) : WindowThrough 4294967296 1215195967913985 :=
  gridWindow_sound (e:=25) data27 1215181942161395 prev (by decide +kernel)
private theorem p28 : Nat.Prime 1215195967913951 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 11, 59, 1877, 19951123]},.lucas {root := 2, primeFactors := [2, 7, 67]},.lucas {root := 2, primeFactors := [2, 3, 3325187]},.lucas {root := 2, primeFactors := [2, 1662593]},.lucas {root := 3, primeFactors := [2, 31, 419]}])
private theorem part28 (prev : WindowThrough 4294967296 1215195967913985) : WindowThrough 4294967296 1215200262881247 :=
  single_window_step p28 ⟨607597983956975,by decide⟩ (by decide) prev
private def data29 : List (ℕ × ℕ) := [(18107884,3),(18107932,3),(18107995,3),(18108007,3)]
private theorem part29 (prev : WindowThrough 4294967296 1215200262881247) : WindowThrough 4294967296 1215212074041345 :=
  gridWindow_sound (e:=25) data29 1215200262881247 prev (by decide +kernel)
private theorem p30 : Nat.Prime 1215212074041331 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 673, 1861, 2131, 5059]},.lucas {root := 2, primeFactors := [2, 3, 5, 31]},.lucas {root := 2, primeFactors := [2, 3, 5, 71]},.lucas {root := 2, primeFactors := [2, 3, 281]}])
private theorem part30 (prev : WindowThrough 4294967296 1215212074041345) : WindowThrough 4294967296 1215216369008627 :=
  single_window_step p30 ⟨607606037020665,by decide⟩ (by decide) prev
private def data31 : List (ℕ × ℕ) := [(18108120,11)]
private theorem part31 (prev : WindowThrough 4294967296 1215216369008627) : WindowThrough 4294967296 1215219657342977 :=
  gridWindow_sound (e:=25) data31 1215216369008627 prev (by decide +kernel)
private theorem p32 : Nat.Prime 1215219657342907 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 307, 821, 267855611]},.lucas {root := 6, primeFactors := [2, 5, 11, 2435051]},.lucas {root := 6, primeFactors := [2, 5, 31, 1571]},.lucas {root := 2, primeFactors := [2, 5, 157]}])
private theorem part32 (prev : WindowThrough 4294967296 1215219657342977) : WindowThrough 4294967296 1215223952310203 :=
  single_window_step p32 ⟨607609828671453,by decide⟩ (by decide) prev
private def data33 : List (ℕ × ℕ) := [(18108222,17),(18108265,3),(18108307,3)]
private theorem part33 (prev : WindowThrough 4294967296 1215223952310203) : WindowThrough 4294967296 1215232206700545 :=
  gridWindow_sound (e:=25) data33 1215223952310203 prev (by decide +kernel)
private theorem p34 : Nat.Prime 1215232206700423 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 17, 19, 37, 349, 48559963]},.lucas {root := 2, primeFactors := [2, 3, 11, 211, 317]}])
private theorem part34 (prev : WindowThrough 4294967296 1215232206700545) : WindowThrough 4294967296 1215236501667719 :=
  single_window_step p34 ⟨607616103350211,by decide⟩ (by decide) prev
private def data35 : List (ℕ × ℕ) := [(18108423,5),(18108477,11),(18108528,5),(18108588,5),(18108645,11),(18108708,5),(18108759,5),(18108790,3),(18108850,3),(18108895,3),(18108939,5),(18108960,11),(18109018,3),(18109078,3),(18109128,5),(18109158,5)]
private theorem part35 (prev : WindowThrough 4294967296 1215236501667719) : WindowThrough 4294967296 1215289316343809 :=
  gridWindow_sound (e:=25) data35 1215236501667719 prev (by decide +kernel)
private theorem p36 : Nat.Prime 1215289316343757 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 593, 9719, 17572039]},.lucas {root := 17, primeFactors := [2, 43, 113]},.lucas {root := 15, primeFactors := [2, 3, 11, 443, 601]}])
private theorem part36 (prev : WindowThrough 4294967296 1215289316343809) : WindowThrough 4294967296 1215293611311053 :=
  single_window_step p36 ⟨607644658171878,by decide⟩ (by decide) prev
private def data37 : List (ℕ × ℕ) := [(18109242,7),(18109303,3),(18109342,3),(18109395,7),(18109455,11),(18109500,7),(18109555,3),(18109615,3),(18109665,11),(18109728,5),(18109785,7),(18109840,3),(18109903,3),(18109963,3),(18110025,7),(18110077,3),(18110133,5),(18110185,3),(18110248,3),(18110305,3),(18110352,7)]
private theorem part37 (prev : WindowThrough 4294967296 1215293611311053) : WindowThrough 4294967296 1215369444327425 :=
  gridWindow_sound (e:=25) data37 1215293611311053 prev (by decide +kernel)
private theorem p38 : Nat.Prime 1215369444327421 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 37, 36061, 15181601]},.lucas {root := 2, primeFactors := [2, 3, 5, 601]},.lucas {root := 6, primeFactors := [2, 5, 7, 2711]},.lucas {root := 7, primeFactors := [2, 5, 271]}])
private theorem part38 (prev : WindowThrough 4294967296 1215369444327425) : WindowThrough 4294967296 1215373739294717 :=
  single_window_step p38 ⟨607684722163710,by decide⟩ (by decide) prev
private def data39 : List (ℕ × ℕ) := [(18110473,3),(18110520,7),(18110557,3),(18110613,5),(18110655,7),(18110712,7),(18110775,7),(18110829,5),(18110892,11),(18110925,11),(18110985,7),(18111048,5),(18111100,3),(18111118,3),(18111178,3),(18111202,3)]
private theorem part39 (prev : WindowThrough 4294967296 1215373739294717) : WindowThrough 4294967296 1215426486861825 :=
  gridWindow_sound (e:=25) data39 1215373739294717 prev (by decide +kernel)
private theorem p40 : Nat.Prime 1215426486861817 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 3209, 15781480301]},.lucas {root := 3, primeFactors := [2, 401]},.lucas {root := 2, primeFactors := [2, 5, 157814803]},.lucas {root := 2, primeFactors := [2, 3, 1327, 6607]},.lucas {root := 3, primeFactors := [2, 3, 13, 17]},.lucas {root := 3, primeFactors := [2, 3, 367]}])
private theorem part40 (prev : WindowThrough 4294967296 1215426486861825) : WindowThrough 4294967296 1215430781829113 :=
  single_window_step p40 ⟨607713243430908,by decide⟩ (by decide) prev
private def data41 : List (ℕ × ℕ) := [(18111313,3),(18111354,5),(18111387,11),(18111442,3),(18111492,11),(18111547,3),(18111580,3),(18111612,7),(18111675,7),(18111738,5),(18111762,7),(18111823,3),(18111883,3),(18111939,5),(18111988,3)]
private theorem part41 (prev : WindowThrough 4294967296 1215430781829113) : WindowThrough 4294967296 1215479234428929 :=
  gridWindow_sound (e:=25) data41 1215430781829113 prev (by decide +kernel)
private theorem p42 : Nat.Prime 1215479234428909 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 19, 5331049273811]},.lucas {root := 7, primeFactors := [2, 5, 13, 743, 55192559]},.lucas {root := 7, primeFactors := [2, 27596279]},.lucas {root := 7, primeFactors := [2, 61, 226199]},.lucas {root := 7, primeFactors := [2, 7, 107, 151]}])
private theorem part42 (prev : WindowThrough 4294967296 1215479234428929) : WindowThrough 4294967296 1215483529396205 :=
  single_window_step p42 ⟨607739617214454,by decide⟩ (by decide) prev
private def data43 : List (ℕ × ℕ) := [(18112108,3),(18112167,7),(18112219,3),(18112282,3),(18112329,5),(18112368,5),(18112423,3),(18112483,3),(18112543,3),(18112594,3),(18112632,13),(18112690,3),(18112753,3),(18112798,3),(18112849,3),(18112905,11),(18112962,13),(18113004,5),(18113053,3),(18113110,3),(18113169,5),(18113224,3),(18113287,3),(18113335,3),(18113392,3),(18113448,5),(18113490,7),(18113535,13),(18113587,3),(18113638,3)]
private theorem part43 (prev : WindowThrough 4294967296 1215483529396205) : WindowThrough 4294967296 1215589964054529 :=
  gridWindow_sound (e:=25) data43 1215483529396205 prev (by decide +kernel)
private theorem p44 : Nat.Prime 1215589964054503 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 17, 2837, 4200757373]},.lucas {root := 2, primeFactors := [2, 709]},.lucas {root := 2, primeFactors := [2, 7, 113, 1327673]},.lucas {root := 3, primeFactors := [2, 67, 2477]},.lucas {root := 2, primeFactors := [2, 619]}])
private theorem part44 (prev : WindowThrough 4294967296 1215589964054529) : WindowThrough 4294967296 1215594259021799 :=
  single_window_step p44 ⟨607794982027251,by decide⟩ (by decide) prev
private def data45 : List (ℕ × ℕ) := [(18113754,5),(18113778,5),(18113824,3),(18113869,3),(18113925,7),(18113988,5),(18114039,5),(18114085,3),(18114130,3),(18114193,3),(18114244,3),(18114285,11),(18114342,7),(18114379,3),(18114438,5),(18114478,3),(18114538,3),(18114568,3),(18114627,11),(18114690,13),(18114753,5),(18114793,3),(18114855,7),(18114910,3),(18114972,7),(18115002,7)]
private theorem part45 (prev : WindowThrough 4294967296 1215594259021799) : WindowThrough 4294967296 1215681500545025 :=
  gridWindow_sound (e:=25) data45 1215594259021799 prev (by decide +kernel)
private theorem p46 : Nat.Prime 1215681500545021 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 6753786114139]},.lucas {root := 7, primeFactors := [2, 3, 7, 31, 5187239719]},.lucas {root := 3, primeFactors := [2, 3, 864539953]},.lucas {root := 5, primeFactors := [2, 3, 83, 217003]},.lucas {root := 3, primeFactors := [2, 3, 59, 613]}])
private theorem part46 (prev : WindowThrough 4294967296 1215681500545025) : WindowThrough 4294967296 1215685795512317 :=
  single_window_step p46 ⟨607840750272510,by decide⟩ (by decide) prev
private def data47 : List (ℕ × ℕ) := [(18115108,3),(18115159,3),(18115203,5),(18115258,3),(18115302,13),(18115363,3),(18115420,3),(18115479,5),(18115524,5),(18115584,5),(18115632,7),(18115695,7),(18115717,3),(18115762,3),(18115813,3),(18115869,5),(18115902,11),(18115957,3),(18116013,5),(18116059,3),(18116092,3),(18116125,3),(18116157,7),(18116220,7),(18116277,7),(18116337,7),(18116389,3),(18116437,3),(18116490,17),(18116529,5),(18116568,5)]
private theorem part47 (prev : WindowThrough 4294967296 1215685795512317) : WindowThrough 4294967296 1215786593026049 :=
  gridWindow_sound (e:=25) data47 1215685795512317 prev (by decide +kernel)
private theorem p48 : Nat.Prime 1215786593026001 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 19, 1009, 31709003]},.lucas {root := 2, primeFactors := [2, 13, 1219577]},.lucas {root := 3, primeFactors := [2, 157, 971]}])
private theorem part48 (prev : WindowThrough 4294967296 1215786593026049) : WindowThrough 4294967296 1215790887993297 :=
  single_window_step p48 ⟨607893296513000,by decide⟩ (by decide) prev
private def data49 : List (ℕ × ℕ) := [(18116667,11),(18116718,5)]
private theorem part49 (prev : WindowThrough 4294967296 1215790887993297) : WindowThrough 4294967296 1215796659355649 :=
  gridWindow_sound (e:=25) data49 1215790887993297 prev (by decide +kernel)
private theorem p50 : Nat.Prime 1215796659355541 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 13313, 20599, 221671]},.lucas {root := 3, primeFactors := [2, 13]},.lucas {root := 3, primeFactors := [2, 3, 3433]},.lucas {root := 5, primeFactors := [2, 3, 11, 13]},.lucas {root := 13, primeFactors := [2, 3, 5, 821]}])
private theorem part50 (prev : WindowThrough 4294967296 1215796659355649) : WindowThrough 4294967296 1215800954322837 :=
  single_window_step p50 ⟨607898329677770,by decide⟩ (by decide) prev
private def data51 : List (ℕ × ℕ) := [(18116814,5),(18116872,3),(18116917,3),(18116953,3),(18117012,7),(18117073,3),(18117130,3),(18117177,7),(18117238,3),(18117289,3),(18117348,5),(18117403,3),(18117459,5),(18117502,3),(18117558,5),(18117597,7),(18117660,7),(18117723,5),(18117759,5),(18117819,5),(18117840,19),(18117898,3),(18117940,3),(18117988,3),(18118044,5),(18118075,3),(18118138,3),(18118195,3),(18118255,3),(18118309,3),(18118342,3),(18118380,11),(18118435,3),(18118489,3),(18118540,3),(18118575,11),(18118633,3),(18118660,3),(18118708,3)]
private theorem part51 (prev : WindowThrough 4294967296 1215800954322837) : WindowThrough 4294967296 1215930205995009 :=
  gridWindow_sound (e:=25) data51 1215800954322837 prev (by decide +kernel)
private theorem p52 : Nat.Prime 1215930205994989 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 11, 53, 173803631503]},.lucas {root := 5, primeFactors := [2, 3, 37, 137, 757, 7549]},.lucas {root := 2, primeFactors := [2, 3, 17, 37]}])
private theorem part52 (prev : WindowThrough 4294967296 1215930205995009) : WindowThrough 4294967296 1215934500962285 :=
  single_window_step p52 ⟨607965102997494,by decide⟩ (by decide) prev
private def data53 : List (ℕ × ℕ) := [(18118834,3),(18118879,3),(18118939,3),(18118977,11),(18119014,3),(18119077,3),(18119103,5),(18119145,13),(18119193,5),(18119223,5),(18119268,5),(18119313,5),(18119343,5),(18119394,5),(18119452,3),(18119509,3),(18119553,5),(18119595,7),(18119655,7),(18119697,7),(18119758,3),(18119814,5),(18119872,3),(18119928,5),(18119989,3),(18120019,3),(18120070,3),(18120132,11),(18120195,11),(18120243,5),(18120297,11),(18120360,11),(18120409,3),(18120465,23),(18120522,11),(18120582,7),(18120633,5),(18120685,3)]
private theorem part53 (prev : WindowThrough 4294967296 1215934500962285) : WindowThrough 4294967296 1216062880219137 :=
  gridWindow_sound (e:=25) data53 1215934500962285 prev (by decide +kernel)
private theorem p54 : Nat.Prime 1216062880219129 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 79, 229, 1993, 1405319]},.lucas {root := 5, primeFactors := [2, 3, 83]},.lucas {root := 11, primeFactors := [2, 61, 11519]},.lucas {root := 7, primeFactors := [2, 13, 443]}])
private theorem part54 (prev : WindowThrough 4294967296 1216062880219137) : WindowThrough 4294967296 1216067175186425 :=
  single_window_step p54 ⟨608031440109564,by decide⟩ (by decide) prev
private def data55 : List (ℕ × ℕ) := [(18120808,3),(18120862,3),(18120925,3),(18120987,7),(18121039,3),(18121092,7),(18121140,13),(18121203,5),(18121260,7),(18121323,5),(18121378,3),(18121438,3),(18121495,3),(18121557,11),(18121620,13),(18121677,11),(18121707,19),(18121768,3)]
private theorem part55 (prev : WindowThrough 4294967296 1216067175186425) : WindowThrough 4294967296 1216135559118849 :=
  gridWindow_sound (e:=25) data55 1216067175186425 prev (by decide +kernel)
private theorem p56 : Nat.Prime 1216135559118811 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 11, 3685259270057]},.lucas {root := 3, primeFactors := [2, 7, 13, 29, 127, 197, 6977]},.lucas {root := 3, primeFactors := [2, 109]}])
private theorem part56 (prev : WindowThrough 4294967296 1216135559118849) : WindowThrough 4294967296 1216139854086107 :=
  single_window_step p56 ⟨608067779559405,by decide⟩ (by decide) prev
private def data57 : List (ℕ × ℕ) := [(18121887,11),(18121942,3),(18121960,3),(18122008,3),(18122065,3),(18122104,3),(18122148,5),(18122182,3),(18122227,3),(18122287,3),(18122329,3),(18122379,5),(18122433,5),(18122472,7),(18122527,3)]
private theorem part57 (prev : WindowThrough 4294967296 1216139854086107) : WindowThrough 4294967296 1216186494746625 :=
  gridWindow_sound (e:=25) data57 1216139854086107 prev (by decide +kernel)
private theorem p58 : Nat.Prime 1216186494746621 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 19, 3200490775649]},.lucas {root := 3, primeFactors := [2, 100015336739]},.lucas {root := 2, primeFactors := [2, 73, 685036553]},.lucas {root := 3, primeFactors := [2, 757, 113117]},.lucas {root := 2, primeFactors := [2, 28279]},.lucas {root := 3, primeFactors := [2, 3, 1571]},.lucas {root := 2, primeFactors := [2, 5, 157]}])
private theorem part58 (prev : WindowThrough 4294967296 1216186494746625) : WindowThrough 4294967296 1216190789713917 :=
  single_window_step p58 ⟨608093247373310,by decide⟩ (by decide) prev
private def data59 : List (ℕ × ℕ) := [(18122644,3),(18122700,7),(18122755,3),(18122817,13),(18122875,3),(18122923,3),(18122985,11),(18123039,5),(18123102,7),(18123135,11),(18123189,5),(18123217,3),(18123280,3),(18123283,3)]
private theorem part59 (prev : WindowThrough 4294967296 1216190789713917) : WindowThrough 4294967296 1216237229047809 :=
  gridWindow_sound (e:=25) data59 1216190789713917 prev (by decide +kernel)
private theorem p60 : Nat.Prime 1216237229047793 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 7, 17, 46337, 13785529]},.lucas {root := 3, primeFactors := [2, 181]},.lucas {root := 11, primeFactors := [2, 3, 307, 1871]},.lucas {root := 14, primeFactors := [2, 5, 11, 17]}])
private theorem part60 (prev : WindowThrough 4294967296 1216237229047809) : WindowThrough 4294967296 1216241524015089 :=
  single_window_step p60 ⟨608118614523896,by decide⟩ (by decide) prev
private def data61 : List (ℕ × ℕ) := [(18123409,3),(18123469,3),(18123528,5),(18123588,5),(18123645,7),(18123652,3),(18123715,3),(18123777,11),(18123834,5),(18123885,7),(18123928,3),(18123955,3),(18123997,3),(18124060,3),(18124110,7)]
private theorem part61 (prev : WindowThrough 4294967296 1216241524015089) : WindowThrough 4294967296 1216292728078337 :=
  gridWindow_sound (e:=25) data61 1216241524015089 prev (by decide +kernel)
private theorem p62 : Nat.Prime 1216292728078279 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 19, 317, 3251, 1150309]},.lucas {root := 6, primeFactors := [2, 5, 13]},.lucas {root := 2, primeFactors := [2, 3, 10651]},.lucas {root := 7, primeFactors := [2, 3, 5, 71]}])
private theorem part62 (prev : WindowThrough 4294967296 1216292728078337) : WindowThrough 4294967296 1216297023045575 :=
  single_window_step p62 ⟨608146364039139,by decide⟩ (by decide) prev
private def data63 : List (ℕ × ℕ) := [(18124198,3),(18124257,7),(18124308,5),(18124338,5),(18124399,3),(18124443,5),(18124498,3),(18124560,11),(18124614,5),(18124638,5),(18124687,3),(18124740,7),(18124800,7),(18124852,3),(18124908,5),(18124950,7),(18125005,3),(18125059,3),(18125122,3),(18125178,5),(18125218,3),(18125272,3),(18125328,5),(18125368,3),(18125415,13),(18125439,5),(18125502,7),(18125530,3),(18125592,11),(18125650,3),(18125694,5),(18125754,5),(18125803,3),(18125823,5)]
private theorem part63 (prev : WindowThrough 4294967296 1216297023045575) : WindowThrough 4294967296 1216407685562369 :=
  gridWindow_sound (e:=25) data63 1216297023045575 prev (by decide +kernel)
private theorem p64 : Nat.Prime 1216407685562327 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 608203842781163]},.lucas {root := 2, primeFactors := [2, 17, 903899, 19790207]},.lucas {root := 6, primeFactors := [2, 31, 61, 239]},.lucas {root := 5, primeFactors := [2, 9895103]},.lucas {root := 5, primeFactors := [2, 7, 706793]},.lucas {root := 3, primeFactors := [2, 17, 5197]},.lucas {root := 7, primeFactors := [2, 3, 433]}])
private theorem part64 (prev : WindowThrough 4294967296 1216407685562369) : WindowThrough 4294967296 1216411980529623 :=
  single_window_step p64 ⟨608203842781163,by decide⟩ (by decide) prev
private def data65 : List (ℕ × ℕ) := [(18125947,3),(18125995,3),(18126055,3)]
private theorem part65 (prev : WindowThrough 4294967296 1216411980529623) : WindowThrough 4294967296 1216423254818817 :=
  gridWindow_sound (e:=25) data65 1216411980529623 prev (by decide +kernel)
private theorem p66 : Nat.Prime 1216423254818801 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 7, 1231, 352913791]},.lucas {root := 3, primeFactors := [2, 3, 5, 41]},.lucas {root := 3, primeFactors := [2, 3, 5, 19, 67, 9241]},.lucas {root := 13, primeFactors := [2, 3, 5, 7, 11]}])
private theorem part66 (prev : WindowThrough 4294967296 1216423254818817) : WindowThrough 4294967296 1216427549786097 :=
  single_window_step p66 ⟨608211627409400,by decide⟩ (by decide) prev
private def data67 : List (ℕ × ℕ) := [(18126138,5),(18126199,3),(18126255,23),(18126294,5),(18126348,5),(18126385,3),(18126438,5),(18126480,7)]
private theorem part67 (prev : WindowThrough 4294967296 1216427549786097) : WindowThrough 4294967296 1216451776086017 :=
  gridWindow_sound (e:=25) data67 1216427549786097 prev (by decide +kernel)
private theorem p68 : Nat.Prime 1216451776086011 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 121645177608601]},.lucas {root := 7, primeFactors := [2, 3, 5, 67, 16673, 60497]},.lucas {root := 3, primeFactors := [2, 521]},.lucas {root := 3, primeFactors := [2, 19, 199]}])
private theorem part68 (prev : WindowThrough 4294967296 1216451776086017) : WindowThrough 4294967296 1216456071053307 :=
  single_window_step p68 ⟨608225888043005,by decide⟩ (by decide) prev
private def data69 : List (ℕ × ℕ) := [(18126597,11),(18126639,5),(18126702,13),(18126744,5),(18126784,3),(18126843,5),(18126892,3),(18126937,3),(18126975,13),(18127035,7),(18127083,5),(18127140,7),(18127165,3),(18127215,7),(18127278,5),(18127339,3),(18127365,7),(18127407,7),(18127458,5),(18127507,3),(18127542,31),(18127602,7),(18127623,5),(18127683,5),(18127735,3),(18127785,7),(18127834,3),(18127882,3),(18127914,5),(18127974,5),(18128020,3),(18128062,3),(18128089,3),(18128148,5),(18128172,13),(18128214,5),(18128268,5),(18128305,3),(18128368,3),(18128427,13),(18128488,3),(18128544,5),(18128595,11)]
private theorem part69 (prev : WindowThrough 4294967296 1216456071053307) : WindowThrough 4294967296 1216593711333377 :=
  gridWindow_sound (e:=25) data69 1216456071053307 prev (by decide +kernel)
private theorem p70 : Nat.Prime 1216593711333359 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 16229, 37482091051]},.lucas {root := 2, primeFactors := [2, 4057]},.lucas {root := 5, primeFactors := [2, 3, 13]},.lucas {root := 2, primeFactors := [2, 3, 5, 249880607]},.lucas {root := 5, primeFactors := [2, 73, 1711511]},.lucas {root := 31, primeFactors := [2, 5, 31, 5521]},.lucas {root := 11, primeFactors := [2, 3, 5, 23]}])
private theorem part70 (prev : WindowThrough 4294967296 1216593711333377) : WindowThrough 4294967296 1216598006300655 :=
  single_window_step p70 ⟨608296855666679,by decide⟩ (by decide) prev
private def data71 : List (ℕ × ℕ) := [(18128695,3),(18128758,3),(18128797,3),(18128847,13),(18128898,5),(18128953,3),(18128995,3),(18129052,3),(18129100,3),(18129147,7),(18129177,7),(18129240,7),(18129274,3)]
private theorem part71 (prev : WindowThrough 4294967296 1216598006300655) : WindowThrough 4294967296 1216639278252033 :=
  gridWindow_sound (e:=25) data71 1216598006300655 prev (by decide +kernel)
private theorem p72 : Nat.Prime 1216639278252017 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 241783, 314496697]},.lucas {root := 5, primeFactors := [2, 3, 59, 683]},.lucas {root := 15, primeFactors := [2, 3, 227, 57727]},.lucas {root := 3, primeFactors := [2, 3, 1069]},.lucas {root := 6, primeFactors := [2, 3, 89]}])
private theorem part72 (prev : WindowThrough 4294967296 1216639278252033) : WindowThrough 4294967296 1216643573219313 :=
  single_window_step p72 ⟨608319639126008,by decide⟩ (by decide) prev
private def data73 : List (ℕ × ℕ) := [(18129378,5),(18129432,11),(18129472,3),(18129514,3),(18129573,5),(18129628,3),(18129687,19)]
private theorem part73 (prev : WindowThrough 4294967296 1216643573219313) : WindowThrough 4294967296 1216666994212865 :=
  gridWindow_sound (e:=25) data73 1216643573219313 prev (by decide +kernel)
private theorem p74 : Nat.Prime 1216666994212837 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 83, 269, 1171, 1292653]},.lucas {root := 2, primeFactors := [2, 3, 5, 13]},.lucas {root := 6, primeFactors := [2, 3, 11969]},.lucas {root := 3, primeFactors := [2, 11, 17]}])
private theorem part74 (prev : WindowThrough 4294967296 1216666994212865) : WindowThrough 4294967296 1216671289180133 :=
  single_window_step p74 ⟨608333497106418,by decide⟩ (by decide) prev
private def data75 : List (ℕ × ℕ) := [(18129778,3),(18129834,5),(18129895,3),(18129952,3),(18130002,19),(18130057,3),(18130104,5)]
private theorem part75 (prev : WindowThrough 4294967296 1216671289180133) : WindowThrough 4294967296 1216694978609153 :=
  gridWindow_sound (e:=25) data75 1216671289180133 prev (by decide +kernel)
private theorem p76 : Nat.Prime 1216694978609057 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 47, 59, 13711402121]},.lucas {root := 3, primeFactors := [2, 5, 13, 47, 109, 5147]},.lucas {root := 2, primeFactors := [2, 31, 83]}])
private theorem part76 (prev : WindowThrough 4294967296 1216694978609153) : WindowThrough 4294967296 1216699273576353 :=
  single_window_step p76 ⟨608347489304528,by decide⟩ (by decide) prev
private def data77 : List (ℕ × ℕ) := [(18130207,3),(18130263,5),(18130318,3),(18130377,11),(18130434,5),(18130483,3),(18130527,11),(18130560,11)]
private theorem part77 (prev : WindowThrough 4294967296 1216699273576353) : WindowThrough 4294967296 1216725580251137 :=
  gridWindow_sound (e:=25) data77 1216699273576353 prev (by decide +kernel)
private theorem p78 : Nat.Prime 1216725580251047 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 9533, 45757, 1394683]},.lucas {root := 2, primeFactors := [2, 2383]},.lucas {root := 5, primeFactors := [2, 3, 397]},.lucas {root := 2, primeFactors := [2, 3, 31, 41]},.lucas {root := 3, primeFactors := [2, 3, 191, 1217]},.lucas {root := 3, primeFactors := [2, 19]}])
private theorem part78 (prev : WindowThrough 4294967296 1216725580251137) : WindowThrough 4294967296 1216729875218343 :=
  single_window_step p78 ⟨608362790125523,by decide⟩ (by decide) prev
private def data79 : List (ℕ × ℕ) := [(18130639,3),(18130689,5),(18130735,3),(18130788,5),(18130849,3),(18130893,5),(18130945,3)]
private theorem part79 (prev : WindowThrough 4294967296 1216729875218343) : WindowThrough 4294967296 1216751417163777 :=
  gridWindow_sound (e:=25) data79 1216729875218343 prev (by decide +kernel)
private theorem p80 : Nat.Prime 1216751417163719 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 608375708581859]},.lucas {root := 6, primeFactors := [2, 7, 43455407755847]},.lucas {root := 10, primeFactors := [2, 23, 2719, 347437579]},.lucas {root := 3, primeFactors := [2, 3, 151]},.lucas {root := 2, primeFactors := [2, 3, 53, 61, 17911]},.lucas {root := 3, primeFactors := [2, 3, 5, 199]}])
private theorem part80 (prev : WindowThrough 4294967296 1216751417163777) : WindowThrough 4294967296 1216755712131015 :=
  single_window_step p80 ⟨608375708581859,by decide⟩ (by decide) prev
private def data81 : List (ℕ × ℕ) := [(18131068,3),(18131127,11),(18131179,3),(18131242,3),(18131304,5),(18131358,5),(18131374,3),(18131437,3),(18131497,3),(18131553,5),(18131602,3),(18131655,7),(18131679,5),(18131742,11),(18131767,3),(18131817,7),(18131850,13),(18131910,11),(18131964,5),(18132027,7),(18132079,3),(18132138,5),(18132180,7),(18132237,7),(18132300,7),(18132363,5),(18132397,3),(18132444,5),(18132492,13),(18132555,11),(18132618,5),(18132664,3),(18132718,3),(18132733,3),(18132792,17),(18132853,3),(18132885,7),(18132940,3),(18133002,11),(18133065,11),(18133117,3),(18133180,3),(18133237,3),(18133284,5),(18133345,3),(18133395,11),(18133438,3),(18133485,17),(18133542,13),(18133600,3),(18133653,5),(18133714,3),(18133758,5),(18133779,5)]
private theorem part81 (prev : WindowThrough 4294967296 1216755712131015) : WindowThrough 4294967296 1216941603684353 :=
  gridWindow_sound (e:=25) data81 1216755712131015 prev (by decide +kernel)
private theorem p82 : Nat.Prime 1216941603684307 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 43, 6133, 769089829]},.lucas {root := 5, primeFactors := [2, 3, 7, 73]},.lucas {root := 6, primeFactors := [2, 3, 13, 19, 313, 829]}])
private theorem part82 (prev : WindowThrough 4294967296 1216941603684353) : WindowThrough 4294967296 1216945898651603 :=
  single_window_step p82 ⟨608470801842153,by decide⟩ (by decide) prev
private def data83 : List (ℕ × ℕ) := [(18133905,13),(18133948,3),(18134007,7),(18134049,5),(18134109,5),(18134148,5),(18134203,3),(18134242,3),(18134299,3),(18134355,7),(18134403,5),(18134460,7),(18134500,3),(18134559,5),(18134620,3),(18134679,5),(18134718,5),(18134764,3),(18134802,13),(18134865,11),(18134920,3),(18134979,5),(18135034,3),(18135082,3),(18135124,3),(18135183,5),(18135208,3),(18135258,5),(18135295,3),(18135355,3)]
private theorem part83 (prev : WindowThrough 4294967296 1216945898651603) : WindowThrough 4294967296 1217047367254017 :=
  gridWindow_sound (e:=25) data83 1216945898651603 prev (by decide +kernel)
private theorem p84 : Nat.Prime 1217047367253983 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 11, 661, 83691883321]},.lucas {root := 11, primeFactors := [2, 3, 5, 17, 71, 139, 4157]},.lucas {root := 2, primeFactors := [2, 1039]},.lucas {root := 3, primeFactors := [2, 3, 173]}])
private theorem part84 (prev : WindowThrough 4294967296 1217047367254017) : WindowThrough 4294967296 1217051662221279 :=
  single_window_step p84 ⟨608523683626991,by decide⟩ (by decide) prev
private def data85 : List (ℕ × ℕ) := [(18135478,3),(18135532,3),(18135567,13),(18135613,3),(18135663,5),(18135712,3),(18135754,3),(18135802,3),(18135862,3),(18135907,3),(18135954,5),(18136009,3),(18136059,5),(18136078,3),(18136138,3),(18136183,3),(18136237,3),(18136287,7)]
private theorem part85 (prev : WindowThrough 4294967296 1217051662221279) : WindowThrough 4294967296 1217109912715265 :=
  gridWindow_sound (e:=25) data85 1217051662221279 prev (by decide +kernel)
private theorem p86 : Nat.Prime 1217109912715223 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 257, 4229, 23417, 23911]},.lucas {root := 2, primeFactors := [2, 7, 151]},.lucas {root := 3, primeFactors := [2, 2927]},.lucas {root := 5, primeFactors := [2, 7, 11, 19]},.lucas {root := 6, primeFactors := [2, 3, 5, 797]}])
private theorem part86 (prev : WindowThrough 4294967296 1217109912715265) : WindowThrough 4294967296 1217114207682519 :=
  single_window_step p86 ⟨608554956357611,by decide⟩ (by decide) prev
private def data87 : List (ℕ × ℕ) := [(18136405,3),(18136458,5),(18136497,7),(18136560,7),(18136618,3),(18136657,3),(18136717,3),(18136768,3),(18136818,5),(18136854,5),(18136912,3)]
private theorem part87 (prev : WindowThrough 4294967296 1217114207682519) : WindowThrough 4294967296 1217151855755265 :=
  gridWindow_sound (e:=25) data87 1217114207682519 prev (by decide +kernel)
private theorem p88 : Nat.Prime 1217151855755233 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 233, 12473, 4362613]},.lucas {root := 3, primeFactors := [2, 1559]},.lucas {root := 19, primeFactors := [2, 19, 41]},.lucas {root := 2, primeFactors := [2, 3, 363551]},.lucas {root := 11, primeFactors := [2, 5, 11, 661]}])
private theorem part88 (prev : WindowThrough 4294967296 1217151855755265) : WindowThrough 4294967296 1217156150722529 :=
  single_window_step p88 ⟨608575927877616,by decide⟩ (by decide) prev
private def data89 : List (ℕ × ℕ) := [(18137038,3),(18137050,3),(18137107,3),(18137163,5),(18137220,7),(18137277,7),(18137337,7),(18137398,3),(18137452,3),(18137490,11),(18137533,3),(18137575,3),(18137625,19),(18137685,11),(18137748,5),(18137793,5),(18137854,3),(18137913,5),(18137974,3)]
private theorem part89 (prev : WindowThrough 4294967296 1217156150722529) : WindowThrough 4294967296 1217223125368833 :=
  gridWindow_sound (e:=25) data89 1217156150722529 prev (by decide +kernel)
private theorem p90 : Nat.Prime 1217223125368769 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 7, 37, 569, 691, 26681]},.lucas {root := 6, primeFactors := [2, 5, 23, 29]}])
private theorem part90 (prev : WindowThrough 4294967296 1217223125368833) : WindowThrough 4294967296 1217227420336065 :=
  single_window_step p90 ⟨608611562684384,by decide⟩ (by decide) prev
private def data91 : List (ℕ × ℕ) := [(18138094,3),(18138130,3),(18138190,3),(18138207,7),(18138264,5),(18138288,5)]
private theorem part91 (prev : WindowThrough 4294967296 1217227420336065) : WindowThrough 4294967296 1217244197552129 :=
  gridWindow_sound (e:=25) data91 1217227420336065 prev (by decide +kernel)
private theorem p92 : Nat.Prime 1217244197552077 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 547, 1051, 58814603]},.lucas {root := 7, primeFactors := [2, 3, 5, 7]},.lucas {root := 2, primeFactors := [2, 7, 11, 54559]},.lucas {root := 3, primeFactors := [2, 3, 7, 433]}])
private theorem part92 (prev : WindowThrough 4294967296 1217244197552129) : WindowThrough 4294967296 1217248492519373 :=
  single_window_step p92 ⟨608622098776038,by decide⟩ (by decide) prev
private def data93 : List (ℕ × ℕ) := [(18138387,7),(18138442,3),(18138499,3),(18138550,3),(18138607,3),(18138658,3),(18138712,3),(18138757,3),(18138813,5),(18138847,3),(18138910,3),(18138912,7)]
private theorem part93 (prev : WindowThrough 4294967296 1217248492519373) : WindowThrough 4294967296 1217286073483265 :=
  gridWindow_sound (e:=25) data93 1217248492519373 prev (by decide +kernel)
private theorem p94 : Nat.Prime 1217286073483261 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 11, 1844372838611]},.lucas {root := 2, primeFactors := [2, 5, 184437283861]},.lucas {root := 6, primeFactors := [2, 3, 5, 29, 35332813]},.lucas {root := 2, primeFactors := [2, 3, 981467]},.lucas {root := 2, primeFactors := [2, 490733]},.lucas {root := 2, primeFactors := [2, 11, 19, 587]}])
private theorem part94 (prev : WindowThrough 4294967296 1217286073483265) : WindowThrough 4294967296 1217290368450557 :=
  single_window_step p94 ⟨608643036741630,by decide⟩ (by decide) prev
private def data95 : List (ℕ × ℕ) := [(18139023,5),(18139069,3),(18139128,5),(18139185,7),(18139197,13),(18139255,3),(18139309,3),(18139354,3),(18139405,3)]
private theorem part95 (prev : WindowThrough 4294967296 1217290368450557) : WindowThrough 4294967296 1217319158153217 :=
  gridWindow_sound (e:=25) data95 1217290368450557 prev (by decide +kernel)
private theorem p96 : Nat.Prime 1217319158153167 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 1003841, 202110221]},.lucas {root := 6, primeFactors := [2, 5, 3137]},.lucas {root := 3, primeFactors := [2, 7]},.lucas {root := 2, primeFactors := [2, 5, 13, 19, 163, 251]}])
private theorem part96 (prev : WindowThrough 4294967296 1217319158153217) : WindowThrough 4294967296 1217323453120463 :=
  single_window_step p96 ⟨608659579076583,by decide⟩ (by decide) prev
private def data97 : List (ℕ × ℕ) := [(18139524,5),(18139575,11),(18139638,5),(18139692,7),(18139744,3),(18139783,3),(18139843,3),(18139869,5),(18139927,3),(18139984,3),(18140028,5),(18140065,3),(18140124,5),(18140185,3),(18140247,13),(18140310,11),(18140362,3),(18140412,7),(18140452,3),(18140503,3),(18140565,11),(18140583,5),(18140640,11),(18140703,5),(18140758,3)]
private theorem part97 (prev : WindowThrough 4294967296 1217323453120463) : WindowThrough 4294967296 1217409956446209 :=
  gridWindow_sound (e:=25) data97 1217323453120463 prev (by decide +kernel)
private theorem p98 : Nat.Prime 1217409956446093 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 107, 241, 3934185043]},.lucas {root := 2, primeFactors := [2, 3, 173, 397, 9547]},.lucas {root := 2, primeFactors := [2, 3, 37, 43]}])
private theorem part98 (prev : WindowThrough 4294967296 1217409956446209) : WindowThrough 4294967296 1217414251413389 :=
  single_window_step p98 ⟨608704978223046,by decide⟩ (by decide) prev
private def data99 : List (ℕ × ℕ) := [(18140877,13),(18140919,5),(18140977,3),(18141039,5),(18141102,11),(18141150,11),(18141213,5),(18141273,5),(18141330,7),(18141343,3),(18141403,3),(18141462,7),(18141523,3),(18141570,13),(18141615,11),(18141669,5),(18141717,13),(18141777,7),(18141840,7),(18141873,5),(18141925,3),(18141967,3),(18142002,7),(18142054,3),(18142105,3),(18142158,5),(18142210,3),(18142252,3),(18142315,3),(18142375,3),(18142429,3),(18142492,3),(18142554,5),(18142593,5),(18142638,5),(18142692,7),(18142753,3),(18142782,13)]
private theorem part99 (prev : WindowThrough 4294967296 1217414251413389) : WindowThrough 4294967296 1217545784786945 :=
  gridWindow_sound (e:=25) data99 1217414251413389 prev (by decide +kernel)
private theorem p100 : Nat.Prime 1217545784786879 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 608772892393439]},.lucas {root := 7, primeFactors := [2, 29, 31, 17977, 649457]},.lucas {root := 5, primeFactors := [2, 3, 7, 107]},.lucas {root := 3, primeFactors := [2, 40591]},.lucas {root := 13, primeFactors := [2, 3, 5, 11, 41]}])
private theorem part100 (prev : WindowThrough 4294967296 1217545784786945) : WindowThrough 4294967296 1217550079754175 :=
  single_window_step p100 ⟨608772892393439,by decide⟩ (by decide) prev
private def data101 : List (ℕ × ℕ) := [(18142890,7),(18142942,3),(18142989,5),(18143040,11),(18143079,5),(18143139,5)]
private theorem part101 (prev : WindowThrough 4294967296 1217550079754175) : WindowThrough 4294967296 1217569742651393 :=
  gridWindow_sound (e:=25) data101 1217550079754175 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1214082766077953) : WindowThrough 4294967296 1217569742651393 := part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors058
