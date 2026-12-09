import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors059
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(18143190,19),(18143250,13),(18143313,5),(18143370,11),(18143433,5),(18143493,5),(18143524,3),(18143584,3),(18143647,3),(18143694,5),(18143737,3),(18143793,5),(18143853,5),(18143899,3)]
private theorem part0 (prev : WindowThrough 4294967296 1217569742651393) : WindowThrough 4294967296 1217620745388033 :=
  gridWindow_sound (e:=25) data0 1217569742651393 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1217620745387989 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 1394557, 72760307]},.lucas {root := 6, primeFactors := [2, 3, 251, 463]},.lucas {root := 2, primeFactors := [2, 17, 569, 3761]},.lucas {root := 3, primeFactors := [2, 5, 47]}])
private theorem part1 (prev : WindowThrough 4294967296 1217620745388033) : WindowThrough 4294967296 1217625040355285 :=
  single_window_step p1 ⟨608810372693994,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(18144024,5),(18144058,3),(18144114,5),(18144169,3),(18144225,7),(18144258,5),(18144309,5),(18144372,7),(18144435,7),(18144477,7),(18144510,19),(18144547,3),(18144609,5),(18144652,3),(18144703,3),(18144760,3),(18144808,3),(18144843,5),(18144897,7),(18144928,3),(18144970,3),(18145008,5),(18145063,3),(18145102,3)]
private theorem part2 (prev : WindowThrough 4294967296 1217625040355285) : WindowThrough 4294967296 1217701477351425 :=
  gridWindow_sound (e:=25) data2 1217625040355285 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1217701477351391 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 109, 137, 8154432983]},.lucas {root := 5, primeFactors := [2, 359, 11357149]},.lucas {root := 2, primeFactors := [2, 3, 11, 97, 887]}])
private theorem part3 (prev : WindowThrough 4294967296 1217701477351425) : WindowThrough 4294967296 1217705772318687 :=
  single_window_step p3 ⟨608850738675695,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(18145228,3),(18145264,3),(18145315,3),(18145365,17),(18145422,7),(18145465,3),(18145504,3),(18145543,3),(18145603,3)]
private theorem part4 (prev : WindowThrough 4294967296 1217705772318687) : WindowThrough 4294967296 1217735098892289 :=
  gridWindow_sound (e:=25) data4 1217705772318687 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1217735098892231 := by primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2, 5, 121773509889223]},.lucas {root := 31, primeFactors := [2, 3, 31, 229, 2858935763]},.lucas {root := 2, primeFactors := [2, 2939, 486379]},.lucas {root := 2, primeFactors := [2, 13, 113]},.lucas {root := 10, primeFactors := [2, 3, 9007]},.lucas {root := 3, primeFactors := [2, 3, 19, 79]}])
private theorem part5 (prev : WindowThrough 4294967296 1217735098892289) : WindowThrough 4294967296 1217739393859527 :=
  single_window_step p5 ⟨608867549446115,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(18145729,3),(18145752,13),(18145813,3),(18145864,3),(18145893,5),(18145948,3),(18146004,5),(18146065,3),(18146122,3),(18146185,3),(18146242,3),(18146257,3)]
private theorem part6 (prev : WindowThrough 4294967296 1217739393859527) : WindowThrough 4294967296 1217778988089345 :=
  gridWindow_sound (e:=25) data6 1217739393859527 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1217778988089331 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 19, 4931, 16047037]},.lucas {root := 6, primeFactors := [2, 5, 17, 29]},.lucas {root := 6, primeFactors := [2, 3, 67, 6653]},.lucas {root := 2, primeFactors := [2, 1663]},.lucas {root := 3, primeFactors := [2, 3, 277]}])
private theorem part7 (prev : WindowThrough 4294967296 1217778988089345) : WindowThrough 4294967296 1217783283056627 :=
  single_window_step p7 ⟨608889494044665,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(18146377,3),(18146395,3)]
private theorem part8 (prev : WindowThrough 4294967296 1217783283056627) : WindowThrough 4294967296 1217788249112577 :=
  gridWindow_sound (e:=25) data8 1217783283056627 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1217788249112509 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 89, 293, 2699, 1441883]},.lucas {root := 2, primeFactors := [2, 19, 71]},.lucas {root := 2, primeFactors := [2, 13, 55457]},.lucas {root := 3, primeFactors := [2, 1733]},.lucas {root := 2, primeFactors := [2, 433]}])
private theorem part9 (prev : WindowThrough 4294967296 1217788249112577) : WindowThrough 4294967296 1217792544079805 :=
  single_window_step p9 ⟨608894124556254,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(18146515,3),(18146554,3),(18146614,3),(18146667,19),(18146730,11),(18146758,3),(18146818,3),(18146880,7),(18146935,3),(18146988,5),(18147034,3),(18147084,5),(18147142,3),(18147199,3),(18147252,7),(18147310,3),(18147373,3),(18147420,7)]
private theorem part10 (prev : WindowThrough 4294967296 1217792544079805) : WindowThrough 4294967296 1217857035698177 :=
  gridWindow_sound (e:=25) data10 1217792544079805 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1217857035698143 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 7, 53, 113, 929, 5211671]},.lucas {root := 11, primeFactors := [2, 5, 521167]},.lucas {root := 3, primeFactors := [2, 3, 86861]},.lucas {root := 2, primeFactors := [2, 5, 43, 101]}])
private theorem part11 (prev : WindowThrough 4294967296 1217857035698177) : WindowThrough 4294967296 1217861330665439 :=
  single_window_step p11 ⟨608928517849071,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(18147517,3),(18147580,3),(18147598,3),(18147655,3),(18147705,17),(18147763,3),(18147804,5),(18147858,5),(18147913,3),(18147970,3)]
private theorem part12 (prev : WindowThrough 4294967296 1217861330665439) : WindowThrough 4294967296 1217893945573377 :=
  gridWindow_sound (e:=25) data12 1217861330665439 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1217893945573367 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 71, 101, 347, 244720459]},.lucas {root := 2, primeFactors := [2, 3, 13595581]},.lucas {root := 6, primeFactors := [2, 3, 5, 17, 1481]},.lucas {root := 3, primeFactors := [2, 5, 37]}])
private theorem part13 (prev : WindowThrough 4294967296 1217893945573377) : WindowThrough 4294967296 1217898240540663 :=
  single_window_step p13 ⟨608946972786683,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(18148095,19),(18148140,7),(18148192,3),(18148234,3),(18148294,3),(18148347,11),(18148410,11),(18148470,7),(18148530,7),(18148582,3),(18148635,7),(18148698,5),(18148699,3)]
private theorem part14 (prev : WindowThrough 4294967296 1217898240540663) : WindowThrough 4294967296 1217942867935233 :=
  gridWindow_sound (e:=25) data14 1217898240540663 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1217942867935201 := by primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2, 3, 5, 11, 29, 1590834467]},.lucas {root := 2, primeFactors := [2, 13, 17, 67, 53719]},.lucas {root := 6, primeFactors := [2, 3, 7, 1279]},.lucas {root := 3, primeFactors := [2, 3, 71]}])
private theorem part15 (prev : WindowThrough 4294967296 1217942867935233) : WindowThrough 4294967296 1217947162902497 :=
  single_window_step p15 ⟨608971433967600,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(18148819,3),(18148869,5),(18148909,3),(18148969,3),(18149025,13),(18149055,7),(18149113,3)]
private theorem part16 (prev : WindowThrough 4294967296 1217947162902497) : WindowThrough 4294967296 1217970651004929 :=
  gridWindow_sound (e:=25) data16 1217947162902497 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1217970651004873 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 23, 2206468570661]},.lucas {root := 2, primeFactors := [2, 5, 110323428533]},.lucas {root := 2, primeFactors := [2, 151, 10711, 17053]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 17]},.lucas {root := 2, primeFactors := [2, 3, 7, 29]}])
private theorem part17 (prev : WindowThrough 4294967296 1217970651004929) : WindowThrough 4294967296 1217974945972169 :=
  single_window_step p17 ⟨608985325502436,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(18149223,5),(18149263,3)]
private theorem part18 (prev : WindowThrough 4294967296 1217974945972169) : WindowThrough 4294967296 1217980717334529 :=
  gridWindow_sound (e:=25) data18 1217974945972169 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1217980717334519 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 31, 709, 22433, 1235137]},.lucas {root := 3, primeFactors := [2, 701]},.lucas {root := 5, primeFactors := [2, 3, 7, 919]}])
private theorem part19 (prev : WindowThrough 4294967296 1217980717334529) : WindowThrough 4294967296 1217985012301815 :=
  single_window_step p19 ⟨608990358667259,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(18149389,3),(18149428,3),(18149475,7),(18149499,5),(18149545,3),(18149592,17),(18149652,7),(18149679,5),(18149739,5),(18149785,3),(18149848,3),(18149905,3),(18149968,3),(18150030,7),(18150048,5),(18150099,5),(18150162,11),(18150202,3),(18150244,3),(18150297,7),(18150357,7),(18150415,3),(18150478,3),(18150535,3),(18150568,3),(18150630,7),(18150682,3),(18150723,5)]
private theorem part20 (prev : WindowThrough 4294967296 1217985012301815) : WindowThrough 4294967296 1218078696275969 :=
  gridWindow_sound (e:=25) data20 1217985012301815 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1218078696275963 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 584183, 1042548907]},.lucas {root := 5, primeFactors := [2, 292091]},.lucas {root := 2, primeFactors := [2, 5, 29209]},.lucas {root := 7, primeFactors := [2, 3, 1217]},.lucas {root := 3, primeFactors := [2, 19]},.lucas {root := 5, primeFactors := [2, 3, 7, 24822593]},.lucas {root := 3, primeFactors := [2, 387853]},.lucas {root := 6, primeFactors := [2, 3, 32321]},.lucas {root := 6, primeFactors := [2, 5, 101]}])
private theorem part21 (prev : WindowThrough 4294967296 1218078696275969) : WindowThrough 4294967296 1218082991243259 :=
  single_window_step p21 ⟨609039348137981,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(18150849,5)]
private theorem part22 (prev : WindowThrough 4294967296 1218082991243259) : WindowThrough 4294967296 1218087151992833 :=
  gridWindow_sound (e:=25) data22 1218082991243259 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1218087151992817 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 3625259380931]},.lucas {root := 2, primeFactors := [2, 5, 11, 29, 73, 128659]},.lucas {root := 11, primeFactors := [2, 3, 41, 523]}])
private theorem part23 (prev : WindowThrough 4294967296 1218087151992833) : WindowThrough 4294967296 1218091446960113 :=
  single_window_step p23 ⟨609043575996408,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(18150934,3),(18150994,3),(18151015,3),(18151078,3),(18151137,7),(18151174,3),(18151209,5),(18151252,3),(18151309,3),(18151360,3),(18151377,11),(18151440,13),(18151468,3),(18151528,3),(18151575,7),(18151602,13),(18151665,19),(18151704,5),(18151767,7),(18151828,3),(18151885,3),(18151897,3)]
private theorem part24 (prev : WindowThrough 4294967296 1218091446960113) : WindowThrough 4294967296 1218157482082305 :=
  gridWindow_sound (e:=25) data24 1218091446960113 prev (by decide +kernel)
private theorem p25 : Nat.Prime 1218157482082249 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 179, 197, 159930181]},.lucas {root := 10, primeFactors := [2, 3, 5, 353, 839]}])
private theorem part25 (prev : WindowThrough 4294967296 1218157482082305) : WindowThrough 4294967296 1218161777049545 :=
  single_window_step p25 ⟨609078741041124,by decide⟩ (by decide) prev
private def data26 : List (ℕ × ℕ) := [(18152017,3),(18152080,3),(18152143,3),(18152197,3),(18152253,5),(18152310,7),(18152329,3),(18152388,5),(18152442,13),(18152472,11),(18152535,11),(18152595,19),(18152658,5),(18152719,3),(18152782,3),(18152824,3),(18152863,3),(18152922,7),(18152980,3),(18153037,3),(18153072,11),(18153129,5),(18153160,3),(18153208,3),(18153270,11),(18153310,3),(18153370,3),(18153432,7),(18153484,3),(18153534,5),(18153594,5),(18153654,5),(18153688,3),(18153732,11),(18153789,5),(18153820,3),(18153883,3),(18153942,13),(18153984,5),(18154047,23),(18154105,3),(18154150,3),(18154200,7),(18154258,3),(18154305,7),(18154353,5),(18154410,7),(18154468,3),(18154522,3),(18154585,3),(18154609,3),(18154668,5),(18154723,3),(18154770,7),(18154809,5),(18154870,3),(18154929,5),(18154962,11),(18155017,3),(18155067,13),(18155130,17),(18155190,7),(18155229,5),(18155292,7)]
private theorem part26 (prev : WindowThrough 4294967296 1218161777049545) : WindowThrough 4294967296 1218385316675585 :=
  gridWindow_sound (e:=25) data26 1218161777049545 prev (by decide +kernel)
private def data27 : List (ℕ × ℕ) := [(18155337,7),(18155397,7),(18155455,3),(18155518,3),(18155580,11),(18155643,5),(18155703,5),(18155742,7),(18155769,5),(18155830,3),(18155887,3),(18155943,5),(18155994,5),(18156030,7),(18156069,5),(18156124,3),(18156172,3),(18156195,7),(18156253,3),(18156267,7)]
private theorem part27 (prev : WindowThrough 4294967296 1218385316675585) : WindowThrough 4294967296 1218450747817985 :=
  gridWindow_sound (e:=25) data27 1218385316675585 prev (by decide +kernel)
private theorem p28 : Nat.Prime 1218450747817967 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 13, 450799, 103956509]},.lucas {root := 3, primeFactors := [2, 3, 75133]},.lucas {root := 2, primeFactors := [2, 3, 2087]},.lucas {root := 5, primeFactors := [2, 7, 149]},.lucas {root := 2, primeFactors := [2, 331, 78517]},.lucas {root := 2, primeFactors := [2, 3, 727]}])
private theorem part28 (prev : WindowThrough 4294967296 1218450747817985) : WindowThrough 4294967296 1218455042785263 :=
  single_window_step p28 ⟨609225373908983,by decide⟩ (by decide) prev
private def data29 : List (ℕ × ℕ) := [(18156382,3),(18156442,3),(18156502,3),(18156543,5),(18156585,13),(18156645,7),(18156679,3),(18156720,7),(18156768,5),(18156823,3),(18156880,3),(18156937,3),(18156982,3),(18157017,7),(18157080,7),(18157135,3),(18157185,7),(18157239,5),(18157300,3),(18157362,11),(18157423,3),(18157470,11),(18157527,7),(18157587,11),(18157647,7),(18157699,3),(18157759,3),(18157815,7),(18157863,5),(18157897,3),(18157944,5),(18157989,5),(18158029,3),(18158092,3),(18158149,3),(18158184,5),(18158227,3),(18158284,3),(18158335,3),(18158394,5),(18158445,7),(18158505,7),(18158548,3),(18158610,7),(18158662,3),(18158692,3),(18158742,11),(18158760,7),(18158818,3),(18158865,7),(18158920,3),(18158977,3),(18159033,5),(18159054,5),(18159109,3),(18159172,3),(18159204,5),(18159247,3),(18159297,11),(18159340,3),(18159402,11),(18159462,11),(18159507,11),(18159555,7)]
private theorem part29 (prev : WindowThrough 4294967296 1218455042785263) : WindowThrough 4294967296 1218671401762817 :=
  gridWindow_sound (e:=25) data29 1218455042785263 prev (by decide +kernel)
private def data30 : List (ℕ × ℕ) := [(18159595,3),(18159658,3),(18159702,7),(18159759,5),(18159814,3),(18159865,3),(18159919,3),(18159978,5),(18160039,3),(18160092,11),(18160138,3),(18160200,11),(18160263,5),(18160293,5),(18160330,3),(18160380,17),(18160432,3),(18160479,5),(18160540,3),(18160593,5),(18160647,7),(18160710,7),(18160744,3),(18160800,13),(18160858,3),(18160909,3),(18160930,3),(18160989,5),(18161052,11),(18161110,3),(18161158,3),(18161202,7),(18161265,7),(18161317,3)]
private theorem part30 (prev : WindowThrough 4294967296 1218671401762817) : WindowThrough 4294967296 1218789647581185 :=
  gridWindow_sound (e:=25) data30 1218671401762817 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1218789647581139 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 1232719, 1369391]},.lucas {root := 3, primeFactors := [2, 3, 205453]},.lucas {root := 2, primeFactors := [2, 3, 13, 439]},.lucas {root := 7, primeFactors := [2, 5, 11, 59, 211]}])
private theorem part31 (prev : WindowThrough 4294967296 1218789647581185) : WindowThrough 4294967296 1218793942548435 :=
  single_window_step p31 ⟨609394823790569,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(18161443,3),(18161503,3),(18161544,5),(18161599,3)]
private theorem part32 (prev : WindowThrough 4294967296 1218793942548435) : WindowThrough 4294967296 1218808572280833 :=
  gridWindow_sound (e:=25) data32 1218793942548435 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1218808572280757 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 19, 943350288143]},.lucas {root := 5, primeFactors := [2, 43, 61, 569, 316033]},.lucas {root := 5, primeFactors := [2, 3, 823]}])
private theorem part33 (prev : WindowThrough 4294967296 1218808572280833) : WindowThrough 4294967296 1218812867248053 :=
  single_window_step p33 ⟨609404286140378,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(18161712,11),(18161773,3),(18161815,3),(18161859,5),(18161880,13),(18161938,3),(18161979,5),(18162025,3),(18162088,3),(18162130,3),(18162187,3),(18162222,7),(18162283,3),(18162334,3),(18162364,3),(18162402,11),(18162454,3),(18162477,7),(18162529,3),(18162582,7),(18162630,7),(18162684,5),(18162724,3),(18162778,3),(18162819,5),(18162874,3),(18162925,3),(18162985,3),(18163035,17),(18163089,5),(18163125,7),(18163183,3),(18163224,5),(18163279,3),(18163333,3),(18163372,3),(18163435,3),(18163485,7),(18163548,5),(18163582,3),(18163638,5),(18163678,3),(18163732,3),(18163792,3),(18163840,3),(18163897,3),(18163953,5),(18164014,3),(18164070,7),(18164094,5)]
private theorem part34 (prev : WindowThrough 4294967296 1218812867248053) : WindowThrough 4294967296 1218976008896513 :=
  gridWindow_sound (e:=25) data34 1218812867248053 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1218976008896479 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 7, 61, 311, 1529873929]},.lucas {root := 7, primeFactors := [2, 3, 11, 17, 37, 83]}])
private theorem part35 (prev : WindowThrough 4294967296 1218976008896513) : WindowThrough 4294967296 1218980303863775 :=
  single_window_step p35 ⟨609488004448239,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(18164212,3),(18164269,3),(18164332,3),(18164395,3),(18164457,7),(18164499,5),(18164544,5),(18164598,5),(18164650,3),(18164707,3),(18164758,3),(18164794,3),(18164839,3)]
private theorem part36 (prev : WindowThrough 4294967296 1218980303863775) : WindowThrough 4294967296 1219026005000193 :=
  gridWindow_sound (e:=25) data36 1218980303863775 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1219026005000189 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 7, 11, 1733, 2283829567]},.lucas {root := 2, primeFactors := [2, 433]},.lucas {root := 3, primeFactors := [2, 3, 380638261]},.lucas {root := 10, primeFactors := [2, 3, 5, 41, 51577]},.lucas {root := 10, primeFactors := [2, 3, 7, 307]}])
private theorem part37 (prev : WindowThrough 4294967296 1219026005000193) : WindowThrough 4294967296 1219030299967485 :=
  single_window_step p37 ⟨609513002500094,by decide⟩ (by decide) prev
private def data38 : List (ℕ × ℕ) := [(18164964,5),(18165022,3),(18165079,3),(18165130,3)]
private theorem part38 (prev : WindowThrough 4294967296 1219030299967485) : WindowThrough 4294967296 1219045533679617 :=
  gridWindow_sound (e:=25) data38 1219030299967485 prev (by decide +kernel)
private theorem p39 : Nat.Prime 1219045533679591 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 53, 766695304201]},.lucas {root := 11, primeFactors := [2, 3, 5, 7, 73, 2500637]},.lucas {root := 2, primeFactors := [2, 401, 1559]},.lucas {root := 19, primeFactors := [2, 19, 41]}])
private theorem part39 (prev : WindowThrough 4294967296 1219045533679617) : WindowThrough 4294967296 1219049828646887 :=
  single_window_step p39 ⟨609522766839795,by decide⟩ (by decide) prev
private def data40 : List (ℕ × ℕ) := [(18165253,3),(18165289,3),(18165343,3),(18165402,7),(18165463,3),(18165510,17),(18165543,5),(18165589,3),(18165639,5),(18165700,3),(18165753,5),(18165814,3),(18165867,11),(18165924,5),(18165987,13),(18166023,5),(18166075,3),(18166135,3),(18166189,3),(18166248,5),(18166288,3),(18166347,7),(18166404,5),(18166428,5),(18166488,5),(18166498,3),(18166557,7),(18166603,3),(18166623,5),(18166672,3),(18166735,3),(18166777,3),(18166828,3),(18166887,7),(18166939,3),(18166992,7),(18167050,3),(18167107,3),(18167163,5),(18167172,11)]
private theorem part40 (prev : WindowThrough 4294967296 1219049828646887) : WindowThrough 4294967296 1219182569979905 :=
  gridWindow_sound (e:=25) data40 1219049828646887 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1219182569979893 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 7, 41, 661, 1606665239]},.lucas {root := 7, primeFactors := [2, 803332619]},.lucas {root := 2, primeFactors := [2, 11, 36515119]},.lucas {root := 7, primeFactors := [2, 3, 29, 209857]},.lucas {root := 5, primeFactors := [2, 3, 1093]},.lucas {root := 5, primeFactors := [2, 3, 7, 13]}])
private theorem part41 (prev : WindowThrough 4294967296 1219182569979905) : WindowThrough 4294967296 1219186864947189 :=
  single_window_step p41 ⟨609591284989946,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(18167284,3),(18167337,11),(18167358,5)]
private theorem part42 (prev : WindowThrough 4294967296 1219186864947189) : WindowThrough 4294967296 1219195052228609 :=
  gridWindow_sound (e:=25) data42 1219186864947189 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1219195052228603 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 29, 21020604348769]},.lucas {root := 19, primeFactors := [2, 3, 199, 1163, 946109]},.lucas {root := 5, primeFactors := [2, 7, 83]},.lucas {root := 2, primeFactors := [2, 236527]},.lucas {root := 3, primeFactors := [2, 3, 79, 499]}])
private theorem part43 (prev : WindowThrough 4294967296 1219195052228609) : WindowThrough 4294967296 1219199347195899 :=
  single_window_step p43 ⟨609597526114301,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(18167475,7),(18167514,5),(18167545,3),(18167578,3),(18167638,3),(18167695,3),(18167755,3),(18167814,5),(18167874,5),(18167923,3),(18167983,3),(18168000,7)]
private theorem part44 (prev : WindowThrough 4294967296 1219199347195899) : WindowThrough 4294967296 1219238136119297 :=
  gridWindow_sound (e:=25) data44 1219199347195899 prev (by decide +kernel)
private theorem p45 : Nat.Prime 1219238136119293 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 366433, 277276277]},.lucas {root := 10, primeFactors := [2, 3, 11, 347]},.lucas {root := 2, primeFactors := [2, 31, 41, 54539]},.lucas {root := 2, primeFactors := [2, 11, 37, 67]}])
private theorem part45 (prev : WindowThrough 4294967296 1219238136119297) : WindowThrough 4294967296 1219242431086589 :=
  single_window_step p45 ⟨609619068059646,by decide⟩ (by decide) prev
private def data46 : List (ℕ × ℕ) := [(18168117,29),(18168180,11),(18168229,3),(18168292,3),(18168345,11),(18168382,3),(18168415,3),(18168474,5),(18168537,11),(18168594,5),(18168655,3),(18168709,3),(18168765,17),(18168804,5),(18168865,3),(18168912,11)]
private theorem part46 (prev : WindowThrough 4294967296 1219242431086589) : WindowThrough 4294967296 1219299339403265 :=
  gridWindow_sound (e:=25) data46 1219242431086589 prev (by decide +kernel)
private theorem p47 : Nat.Prime 1219299339403259 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 157, 40111, 96809327]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 191]},.lucas {root := 5, primeFactors := [2, 48404663]},.lucas {root := 5, primeFactors := [2, 59, 311, 1319]},.lucas {root := 13, primeFactors := [2, 659]}])
private theorem part47 (prev : WindowThrough 4294967296 1219299339403265) : WindowThrough 4294967296 1219303634370555 :=
  single_window_step p47 ⟨609649669701629,by decide⟩ (by decide) prev
private def data48 : List (ℕ × ℕ) := [(18169020,11),(18169074,5),(18169137,11),(18169200,11),(18169252,3),(18169314,5),(18169339,3),(18169390,3),(18169449,5),(18169510,3),(18169545,19),(18169600,3),(18169633,3),(18169668,5)]
private theorem part48 (prev : WindowThrough 4294967296 1219303634370555) : WindowThrough 4294967296 1219350073704449 :=
  gridWindow_sound (e:=25) data48 1219303634370555 prev (by decide +kernel)
private theorem p49 : Nat.Prime 1219350073704409 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 16921, 333617353]},.lucas {root := 17, primeFactors := [2, 3, 5, 47]},.lucas {root := 7, primeFactors := [2, 3, 19, 173, 4229]},.lucas {root := 2, primeFactors := [2, 7, 151]}])
private theorem part49 (prev : WindowThrough 4294967296 1219350073704449) : WindowThrough 4294967296 1219354368671705 :=
  single_window_step p49 ⟨609675036852204,by decide⟩ (by decide) prev
private def data50 : List (ℕ × ℕ) := [(18169789,3),(18169813,3)]
private theorem part50 (prev : WindowThrough 4294967296 1219354368671705) : WindowThrough 4294967296 1219359804489729 :=
  gridWindow_sound (e:=25) data50 1219354368671705 prev (by decide +kernel)
private theorem p51 : Nat.Prime 1219359804489689 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 116797, 1304999063]},.lucas {root := 5, primeFactors := [2, 3, 9733]},.lucas {root := 2, primeFactors := [2, 3, 811]},.lucas {root := 5, primeFactors := [2, 2887, 226013]},.lucas {root := 5, primeFactors := [2, 3, 13, 37]},.lucas {root := 2, primeFactors := [2, 56503]},.lucas {root := 3, primeFactors := [2, 3, 43, 73]}])
private theorem part51 (prev : WindowThrough 4294967296 1219359804489729) : WindowThrough 4294967296 1219364099456985 :=
  single_window_step p51 ⟨609679902244844,by decide⟩ (by decide) prev
private def data52 : List (ℕ × ℕ) := [(18169939,3),(18169980,7),(18170034,5),(18170088,5),(18170124,5),(18170175,11)]
private theorem part52 (prev : WindowThrough 4294967296 1219364099456985) : WindowThrough 4294967296 1219384097898497 :=
  gridWindow_sound (e:=25) data52 1219364099456985 prev (by decide +kernel)
private theorem p53 : Nat.Prime 1219384097898413 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 359, 849153271517]},.lucas {root := 2, primeFactors := [2, 11, 19298937989]},.lucas {root := 2, primeFactors := [2, 11, 71, 6177637]},.lucas {root := 6, primeFactors := [2, 3, 157, 1093]},.lucas {root := 5, primeFactors := [2, 3, 7, 13]}])
private theorem part53 (prev : WindowThrough 4294967296 1219384097898497) : WindowThrough 4294967296 1219388392865709 :=
  single_window_step p53 ⟨609692048949206,by decide⟩ (by decide) prev
private def data54 : List (ℕ × ℕ) := [(18170278,3),(18170328,5),(18170383,3)]
private theorem part54 (prev : WindowThrough 4294967296 1219388392865709) : WindowThrough 4294967296 1219398056542209 :=
  gridWindow_sound (e:=25) data54 1219388392865709 prev (by decide +kernel)
private theorem p55 : Nat.Prime 1219398056542201 := by primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2, 3, 5, 433, 691, 1307, 5197]},.lucas {root := 2, primeFactors := [2, 653]},.lucas {root := 7, primeFactors := [2, 3, 433]}])
private theorem part55 (prev : WindowThrough 4294967296 1219398056542209) : WindowThrough 4294967296 1219402351509497 :=
  single_window_step p55 ⟨609699028271100,by decide⟩ (by decide) prev
private def data56 : List (ℕ × ℕ) := [(18170508,5),(18170568,5),(18170628,5),(18170679,5),(18170698,3)]
private theorem part56 (prev : WindowThrough 4294967296 1219402351509497) : WindowThrough 4294967296 1219419195834369 :=
  gridWindow_sound (e:=25) data56 1219402351509497 prev (by decide +kernel)
private theorem p57 : Nat.Prime 1219419195834349 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 19, 43, 71, 73, 107, 74759]},.lucas {root := 11, primeFactors := [2, 37379]},.lucas {root := 2, primeFactors := [2, 11, 1699]},.lucas {root := 3, primeFactors := [2, 3, 283]}])
private theorem part57 (prev : WindowThrough 4294967296 1219419195834369) : WindowThrough 4294967296 1219423490801645 :=
  single_window_step p57 ⟨609709597917174,by decide⟩ (by decide) prev
private def data58 : List (ℕ × ℕ) := [(18170809,3),(18170833,3),(18170890,3),(18170952,11),(18170995,3),(18171043,3),(18171105,7),(18171163,3),(18171220,3),(18171250,3),(18171310,3),(18171373,3),(18171432,23)]
private theorem part58 (prev : WindowThrough 4294967296 1219423490801645) : WindowThrough 4294967296 1219468453740545 :=
  gridWindow_sound (e:=25) data58 1219423490801645 prev (by decide +kernel)
private theorem p59 : Nat.Prime 1219468453740541 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 59, 67, 101, 16968751]},.lucas {root := 7, primeFactors := [2, 3, 5, 181]}])
private theorem part59 (prev : WindowThrough 4294967296 1219468453740545) : WindowThrough 4294967296 1219472748707837 :=
  single_window_step p59 ⟨609734226870270,by decide⟩ (by decide) prev
private def data60 : List (ℕ × ℕ) := [(18171514,3),(18171567,7),(18171619,3),(18171645,11),(18171700,3)]
private theorem part60 (prev : WindowThrough 4294967296 1219472748707837) : WindowThrough 4294967296 1219486438916097 :=
  gridWindow_sound (e:=25) data60 1219472748707837 prev (by decide +kernel)
private theorem p61 : Nat.Prime 1219486438916087 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 11, 37, 47, 73, 241, 1811819]},.lucas {root := 2, primeFactors := [2, 905909]},.lucas {root := 3, primeFactors := [2, 37, 6121]},.lucas {root := 7, primeFactors := [2, 3, 5, 17]}])
private theorem part61 (prev : WindowThrough 4294967296 1219486438916097) : WindowThrough 4294967296 1219490733883383 :=
  single_window_step p61 ⟨609743219458043,by decide⟩ (by decide) prev
private def data62 : List (ℕ × ℕ) := [(18171805,3),(18171864,5),(18171912,7),(18171972,11),(18172030,3)]
private theorem part62 (prev : WindowThrough 4294967296 1219490733883383) : WindowThrough 4294967296 1219508584841217 :=
  gridWindow_sound (e:=25) data62 1219490733883383 prev (by decide +kernel)
private theorem p63 : Nat.Prime 1219508584841203 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 17, 29, 21673, 19022503]},.lucas {root := 10, primeFactors := [2, 3, 7, 43]},.lucas {root := 3, primeFactors := [2, 3, 3170417]},.lucas {root := 3, primeFactors := [2, 19, 10429]},.lucas {root := 7, primeFactors := [2, 3, 11, 79]}])
private theorem part63 (prev : WindowThrough 4294967296 1219508584841217) : WindowThrough 4294967296 1219512879808499 :=
  single_window_step p63 ⟨609754292420601,by decide⟩ (by decide) prev
private def data64 : List (ℕ × ℕ) := [(18172147,3),(18172207,3),(18172258,3),(18172297,3),(18172342,3),(18172393,3),(18172434,5),(18172492,3),(18172542,7),(18172603,3),(18172654,3),(18172714,3),(18172725,7)]
private theorem part64 (prev : WindowThrough 4294967296 1219512879808499) : WindowThrough 4294967296 1219555225501697 :=
  gridWindow_sound (e:=25) data64 1219512879808499 prev (by decide +kernel)
private theorem p65 : Nat.Prime 1219555225501681 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 5, 41, 281, 383, 1151599]},.lucas {root := 3, primeFactors := [2, 3, 7, 3917]},.lucas {root := 2, primeFactors := [2, 11, 89]}])
private theorem part65 (prev : WindowThrough 4294967296 1219555225501697) : WindowThrough 4294967296 1219559520468977 :=
  single_window_step p65 ⟨609777612750840,by decide⟩ (by decide) prev
private def data66 : List (ℕ × ℕ) := [(18172849,3),(18172903,3),(18172917,13),(18172980,11),(18173025,7),(18173088,5),(18173142,7),(18173203,3),(18173254,3),(18173313,5),(18173367,11),(18173400,11),(18173449,3),(18173493,5),(18173554,3),(18173614,3),(18173655,7),(18173698,3),(18173760,7),(18173815,3),(18173875,3),(18173928,5),(18173985,7),(18174043,3),(18174097,3),(18174124,3),(18174163,3),(18174220,3),(18174274,3),(18174324,5),(18174387,13),(18174418,3),(18174480,11),(18174522,11)]
private theorem part66 (prev : WindowThrough 4294967296 1219559520468977) : WindowThrough 4294967296 1219675820130305 :=
  gridWindow_sound (e:=25) data66 1219559520468977 prev (by decide +kernel)
private theorem p67 : Nat.Prime 1219675820130293 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 43559850718939]},.lucas {root := 2, primeFactors := [2, 3, 37, 196215543779]},.lucas {root := 2, primeFactors := [2, 647, 151634887]},.lucas {root := 3, primeFactors := [2, 3, 13, 461, 4217]},.lucas {root := 3, primeFactors := [2, 17, 31]}])
private theorem part67 (prev : WindowThrough 4294967296 1219675820130305) : WindowThrough 4294967296 1219680115097589 :=
  single_window_step p67 ⟨609837910065146,by decide⟩ (by decide) prev
private def data68 : List (ℕ × ℕ) := [(18174649,3),(18174697,3),(18174754,3),(18174807,11),(18174853,3),(18174915,7),(18174969,5),(18175023,5),(18175083,5),(18175140,7),(18175198,3),(18175243,3),(18175293,5),(18175354,3),(18175404,5),(18175467,11),(18175473,5)]
private theorem part68 (prev : WindowThrough 4294967296 1219680115097589) : WindowThrough 4294967296 1219739640659969 :=
  gridWindow_sound (e:=25) data68 1219680115097589 prev (by decide +kernel)
private theorem p69 : Nat.Prime 1219739640659957 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 29, 808845915557]},.lucas {root := 2, primeFactors := [2, 7, 28887354127]},.lucas {root := 3, primeFactors := [2, 3, 113, 14202239]},.lucas {root := 7, primeFactors := [2, 563, 12613]},.lucas {root := 2, primeFactors := [2, 3, 1051]},.lucas {root := 7, primeFactors := [2, 3, 5, 7]}])
private theorem part69 (prev : WindowThrough 4294967296 1219739640659969) : WindowThrough 4294967296 1219743935627253 :=
  single_window_step p69 ⟨609869820329978,by decide⟩ (by decide) prev
private def data70 : List (ℕ × ℕ) := [(18175587,7),(18175650,7),(18175705,3)]
private theorem part70 (prev : WindowThrough 4294967296 1219743935627253) : WindowThrough 4294967296 1219755209916417 :=
  gridWindow_sound (e:=25) data70 1219743935627253 prev (by decide +kernel)
private theorem p71 : Nat.Prime 1219755209916413 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 41, 572117828291]},.lucas {root := 6, primeFactors := [2, 5, 151, 4051, 93529]},.lucas {root := 10, primeFactors := [2, 3, 5]},.lucas {root := 11, primeFactors := [2, 3, 433]}])
private theorem part71 (prev : WindowThrough 4294967296 1219755209916417) : WindowThrough 4294967296 1219759504883709 :=
  single_window_step p71 ⟨609877604958206,by decide⟩ (by decide) prev
private def data72 : List (ℕ × ℕ) := [(18175807,3),(18175857,13),(18175893,5),(18175923,5),(18175984,3),(18176038,3),(18176074,3),(18176133,5),(18176194,3),(18176232,7),(18176293,3),(18176328,5)]
private theorem part72 (prev : WindowThrough 4294967296 1219759504883709) : WindowThrough 4294967296 1219797018738689 :=
  gridWindow_sound (e:=25) data72 1219759504883709 prev (by decide +kernel)
private theorem p73 : Nat.Prime 1219797018738667 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 1093, 62000458409]},.lucas {root := 5, primeFactors := [2, 3, 7, 13]},.lucas {root := 3, primeFactors := [2, 7, 5233, 211571]},.lucas {root := 10, primeFactors := [2, 3, 109]},.lucas {root := 2, primeFactors := [2, 5, 21157]},.lucas {root := 2, primeFactors := [2, 3, 41, 43]}])
private theorem part73 (prev : WindowThrough 4294967296 1219797018738689) : WindowThrough 4294967296 1219801313705963 :=
  single_window_step p73 ⟨609898509369333,by decide⟩ (by decide) prev
private def data74 : List (ℕ × ℕ) := [(18176454,5),(18176514,5),(18176559,5),(18176584,3),(18176647,3),(18176704,3),(18176745,19)]
private theorem part74 (prev : WindowThrough 4294967296 1219801313705963) : WindowThrough 4294967296 1219825003134977 :=
  gridWindow_sound (e:=25) data74 1219801313705963 prev (by decide +kernel)
private theorem p75 : Nat.Prime 1219825003134973 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 13, 17, 459964179161]},.lucas {root := 6, primeFactors := [2, 5, 1453, 2081, 3803]},.lucas {root := 2, primeFactors := [2, 3, 11]},.lucas {root := 3, primeFactors := [2, 5, 13]},.lucas {root := 2, primeFactors := [2, 1901]},.lucas {root := 2, primeFactors := [2, 5, 19]}])
private theorem part75 (prev : WindowThrough 4294967296 1219825003134977) : WindowThrough 4294967296 1219829298102269 :=
  single_window_step p75 ⟨609912501567486,by decide⟩ (by decide) prev
private def data76 : List (ℕ × ℕ) := [(18176872,3),(18176917,3),(18176974,3),(18177007,3),(18177070,3),(18177105,11)]
private theorem part76 (prev : WindowThrough 4294967296 1219829298102269) : WindowThrough 4294967296 1219849162326017 :=
  gridWindow_sound (e:=25) data76 1219829298102269 prev (by decide +kernel)
private theorem p77 : Nat.Prime 1219849162326001 := by primality (cert := .witnesses [.lucas {root := 43, primeFactors := [2, 3, 5, 17, 18691, 213281]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 89]},.lucas {root := 3, primeFactors := [2, 5, 31, 43]}])
private theorem part77 (prev : WindowThrough 4294967296 1219849162326017) : WindowThrough 4294967296 1219853457293297 :=
  single_window_step p77 ⟨609924581163000,by decide⟩ (by decide) prev
private def data78 : List (ℕ × ℕ) := [(18177229,3),(18177274,3),(18177310,3),(18177369,5),(18177412,3),(18177469,3),(18177523,3),(18177574,3),(18177597,7),(18177639,5),(18177699,5),(18177762,7),(18177810,11),(18177868,3),(18177928,3),(18177987,11),(18178050,17),(18178113,5),(18178125,23)]
private theorem part78 (prev : WindowThrough 4294967296 1219853457293297) : WindowThrough 4294967296 1219917613367297 :=
  gridWindow_sound (e:=25) data78 1219853457293297 prev (by decide +kernel)
private theorem p79 : Nat.Prime 1219917613367281 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 17, 23, 53, 269, 911831]},.lucas {root := 13, primeFactors := [2, 5, 91183]},.lucas {root := 3, primeFactors := [2, 3, 7, 13, 167]}])
private theorem part79 (prev : WindowThrough 4294967296 1219917613367297) : WindowThrough 4294967296 1219921908334577 :=
  single_window_step p79 ⟨609958806683640,by decide⟩ (by decide) prev
private def data80 : List (ℕ × ℕ) := [(18178225,3),(18178273,3),(18178318,3),(18178360,3),(18178422,7),(18178483,3),(18178545,13),(18178600,3),(18178647,7),(18178695,7),(18178755,11),(18178812,7),(18178873,3),(18178933,3),(18178987,3),(18179044,3),(18179098,3),(18179140,3),(18179179,3),(18179232,7),(18179269,3),(18179317,3),(18179380,3),(18179434,3),(18179494,3),(18179550,7),(18179590,3),(18179650,3),(18179713,3),(18179767,3),(18179818,3),(18179863,3),(18179917,3),(18179967,7),(18179998,3),(18180039,5),(18180085,3)]
private theorem part80 (prev : WindowThrough 4294967296 1219921908334577) : WindowThrough 4294967296 1220049146740737 :=
  gridWindow_sound (e:=25) data80 1219921908334577 prev (by decide +kernel)
private theorem p81 : Nat.Prime 1220049146740703 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 29, 43, 489193723633]},.lucas {root := 7, primeFactors := [2, 3, 43, 237012463]},.lucas {root := 3, primeFactors := [2, 3, 13167359]},.lucas {root := 7, primeFactors := [2, 263, 25033]},.lucas {root := 5, primeFactors := [2, 3, 7, 149]}])
private theorem part81 (prev : WindowThrough 4294967296 1220049146740737) : WindowThrough 4294967296 1220053441707999 :=
  single_window_step p81 ⟨610024573370351,by decide⟩ (by decide) prev
private def data82 : List (ℕ × ℕ) := [(18180208,3),(18180262,3),(18180315,13),(18180354,5),(18180414,5),(18180462,11),(18180522,7),(18180579,5),(18180598,3)]
private theorem part82 (prev : WindowThrough 4294967296 1220053441707999) : WindowThrough 4294967296 1220083573587969 :=
  gridWindow_sound (e:=25) data82 1220053441707999 prev (by decide +kernel)
private theorem p83 : Nat.Prime 1220083573587947 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 610041786793973]},.lucas {root := 2, primeFactors := [2, 13, 23, 1307, 390258901]},.lucas {root := 2, primeFactors := [2, 653]},.lucas {root := 2, primeFactors := [2, 3, 5, 199, 2179]},.lucas {root := 7, primeFactors := [2, 3, 11]}])
private theorem part83 (prev : WindowThrough 4294967296 1220083573587969) : WindowThrough 4294967296 1220087868555243 :=
  single_window_step p83 ⟨610041786793973,by decide⟩ (by decide) prev
private def data84 : List (ℕ × ℕ) := [(18180723,5),(18180780,11),(18180835,3),(18180885,11),(18180925,3),(18180963,5),(18181012,3)]
private theorem part84 (prev : WindowThrough 4294967296 1220087868555243) : WindowThrough 4294967296 1220111356657665 :=
  gridWindow_sound (e:=25) data84 1220087868555243 prev (by decide +kernel)
private theorem p85 : Nat.Prime 1220111356657577 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 19, 97, 82753076279]},.lucas {root := 11, primeFactors := [2, 43, 962245073]},.lucas {root := 3, primeFactors := [2, 41, 163, 8999]},.lucas {root := 7, primeFactors := [2, 11, 409]}])
private theorem part85 (prev : WindowThrough 4294967296 1220111356657665) : WindowThrough 4294967296 1220115651624873 :=
  single_window_step p85 ⟨610055678328788,by decide⟩ (by decide) prev
private def data86 : List (ℕ × ℕ) := [(18181137,17),(18181195,3),(18181243,3),(18181297,3),(18181359,5),(18181393,3),(18181423,3),(18181480,3),(18181542,7),(18181603,3),(18181659,5),(18181698,5),(18181755,7),(18181780,3)]
private theorem part86 (prev : WindowThrough 4294967296 1220115651624873) : WindowThrough 4294967296 1220162896265217 :=
  gridWindow_sound (e:=25) data86 1220115651624873 prev (by decide +kernel)
private theorem p87 : Nat.Prime 1220162896265213 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 127, 42683, 56272883]},.lucas {root := 2, primeFactors := [2, 21341]},.lucas {root := 2, primeFactors := [2, 5, 11, 97]},.lucas {root := 2, primeFactors := [2, 157, 179213]},.lucas {root := 2, primeFactors := [2, 11, 4073]},.lucas {root := 3, primeFactors := [2, 509]}])
private theorem part87 (prev : WindowThrough 4294967296 1220162896265217) : WindowThrough 4294967296 1220167191232509 :=
  single_window_step p87 ⟨610081448132606,by decide⟩ (by decide) prev
private def data88 : List (ℕ × ℕ) := [(18181890,11),(18181930,3),(18181984,3),(18182047,3),(18182110,3),(18182152,3),(18182209,3),(18182230,3)]
private theorem part88 (prev : WindowThrough 4294967296 1220167191232509) : WindowThrough 4294967296 1220193095254017 :=
  gridWindow_sound (e:=25) data88 1220167191232509 prev (by decide +kernel)
private theorem p89 : Nat.Prime 1220193095254013 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 11, 75577, 366932549]},.lucas {root := 17, primeFactors := [2, 3, 47, 67]},.lucas {root := 2, primeFactors := [2, 91733137]},.lucas {root := 5, primeFactors := [2, 3, 11, 71, 2447]},.lucas {root := 5, primeFactors := [2, 1223]},.lucas {root := 5, primeFactors := [2, 13, 47]}])
private theorem part89 (prev : WindowThrough 4294967296 1220193095254017) : WindowThrough 4294967296 1220197390221309 :=
  single_window_step p89 ⟨610096547627006,by decide⟩ (by decide) prev
private def data90 : List (ℕ × ℕ) := [(18182322,7),(18182385,7),(18182448,5),(18182502,11),(18182548,3),(18182595,7),(18182650,3)]
private theorem part90 (prev : WindowThrough 4294967296 1220197390221309) : WindowThrough 4294967296 1220221280976897 :=
  gridWindow_sound (e:=25) data90 1220197390221309 prev (by decide +kernel)
private theorem p91 : Nat.Prime 1220221280976889 := by primality (cert := .witnesses [.lucas {root := 38, primeFactors := [2, 3, 3697, 13752381221]},.lucas {root := 5, primeFactors := [2, 3, 7, 11]},.lucas {root := 2, primeFactors := [2, 5, 83, 8284567]},.lucas {root := 6, primeFactors := [2, 3, 577, 2393]},.lucas {root := 3, primeFactors := [2, 13, 23]}])
private theorem part91 (prev : WindowThrough 4294967296 1220221280976897) : WindowThrough 4294967296 1220225575944185 :=
  single_window_step p91 ⟨610110640488444,by decide⟩ (by decide) prev
private def data92 : List (ℕ × ℕ) := [(18182770,3),(18182832,7),(18182878,3),(18182935,3),(18182998,3),(18183060,11),(18183115,3),(18183175,3),(18183225,7),(18183279,5),(18183322,3),(18183370,3),(18183433,3),(18183484,3),(18183537,7),(18183577,3),(18183630,7),(18183687,7),(18183735,7),(18183784,3),(18183834,5),(18183894,5),(18183957,7),(18184014,5),(18184042,3),(18184092,7),(18184149,5),(18184210,3),(18184257,11),(18184308,5),(18184357,3),(18184419,5),(18184443,5),(18184489,3),(18184527,7),(18184578,5)]
private theorem part92 (prev : WindowThrough 4294967296 1220225575944185) : WindowThrough 4294967296 1220350666866689 :=
  gridWindow_sound (e:=25) data92 1220225575944185 prev (by decide +kernel)
private theorem p93 : Nat.Prime 1220350666866679 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 47, 160277208677]},.lucas {root := 2, primeFactors := [2, 13, 3082254013]},.lucas {root := 2, primeFactors := [2, 3, 23, 443, 2801]},.lucas {root := 3, primeFactors := [2, 5, 7]}])
private theorem part93 (prev : WindowThrough 4294967296 1220350666866689) : WindowThrough 4294967296 1220354961833975 :=
  single_window_step p93 ⟨610175333433339,by decide⟩ (by decide) prev
private def data94 : List (ℕ × ℕ) := [(18184692,7),(18184749,5),(18184803,5),(18184855,3),(18184912,3),(18184935,17),(18184993,3),(18185017,3),(18185077,3),(18185128,3)]
private theorem part94 (prev : WindowThrough 4294967296 1220354961833975) : WindowThrough 4294967296 1220387576741889 :=
  gridWindow_sound (e:=25) data94 1220354961833975 prev (by decide +kernel)
private theorem p95 : Nat.Prime 1220387576741831 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 5, 7, 6079, 2867923711]},.lucas {root := 17, primeFactors := [2, 3, 1013]},.lucas {root := 6, primeFactors := [2, 3, 5, 157, 202967]},.lucas {root := 5, primeFactors := [2, 101483]},.lucas {root := 2, primeFactors := [2, 50741]},.lucas {root := 2, primeFactors := [2, 5, 43, 59]}])
private theorem part95 (prev : WindowThrough 4294967296 1220387576741889) : WindowThrough 4294967296 1220391871709127 :=
  single_window_step p95 ⟨610193788370915,by decide⟩ (by decide) prev
private def data96 : List (ℕ × ℕ) := [(18185223,5)]
private theorem part96 (prev : WindowThrough 4294967296 1220391871709127) : WindowThrough 4294967296 1220393952083969 :=
  gridWindow_sound (e:=25) data96 1220391871709127 prev (by decide +kernel)
private theorem p97 : Nat.Prime 1220393952083963 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 1641907, 19559957]},.lucas {root := 2, primeFactors := [2, 3, 7, 83, 157]},.lucas {root := 2, primeFactors := [2, 13, 376153]},.lucas {root := 5, primeFactors := [2, 3, 7, 2239]},.lucas {root := 3, primeFactors := [2, 3, 373]}])
private theorem part97 (prev : WindowThrough 4294967296 1220393952083969) : WindowThrough 4294967296 1220398247051259 :=
  single_window_step p97 ⟨610196976041981,by decide⟩ (by decide) prev
private def data98 : List (ℕ × ℕ) := [(18185332,3),(18185394,5),(18185442,17),(18185505,11),(18185559,5),(18185622,31),(18185682,7),(18185740,3),(18185787,7),(18185850,7),(18185905,3),(18185968,3),(18186013,3),(18186069,5),(18186112,3),(18186153,5),(18186205,3),(18186237,11)]
private theorem part98 (prev : WindowThrough 4294967296 1220398247051259) : WindowThrough 4294967296 1220462000472065 :=
  gridWindow_sound (e:=25) data98 1220398247051259 prev (by decide +kernel)
private theorem p99 : Nat.Prime 1220462000472017 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3041, 25083484061]},.lucas {root := 3, primeFactors := [2, 5, 19]},.lucas {root := 2, primeFactors := [2, 5, 1254174203]},.lucas {root := 2, primeFactors := [2, 627087101]},.lucas {root := 3, primeFactors := [2, 5, 37, 169483]},.lucas {root := 3, primeFactors := [2, 3, 47, 601]}])
private theorem part99 (prev : WindowThrough 4294967296 1220462000472065) : WindowThrough 4294967296 1220466295439313 :=
  single_window_step p99 ⟨610231000236008,by decide⟩ (by decide) prev
private def data100 : List (ℕ × ℕ) := [(18186364,3),(18186423,5),(18186480,7),(18186540,7),(18186583,3),(18186627,7),(18186690,7),(18186753,5),(18186813,5),(18186865,3),(18186895,3),(18186949,3),(18186967,3),(18187015,3),(18187078,3),(18187137,7),(18187183,3),(18187245,13),(18187303,3),(18187347,7)]
private theorem part100 (prev : WindowThrough 4294967296 1220466295439313) : WindowThrough 4294967296 1220536491311105 :=
  gridWindow_sound (e:=25) data100 1220466295439313 prev (by decide +kernel)
private theorem p101 : Nat.Prime 1220536491311089 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 7, 53, 1409, 5404831]},.lucas {root := 3, primeFactors := [2, 11]},.lucas {root := 3, primeFactors := [2, 3, 5, 180161]},.lucas {root := 3, primeFactors := [2, 5, 563]}])
private theorem part101 (prev : WindowThrough 4294967296 1220536491311105) : WindowThrough 4294967296 1220540786278385 :=
  single_window_step p101 ⟨610268245655544,by decide⟩ (by decide) prev
private def data102 : List (ℕ × ℕ) := [(18187470,19),(18187530,7),(18187548,5),(18187602,17),(18187639,3)]
private theorem part102 (prev : WindowThrough 4294967296 1220540786278385) : WindowThrough 4294967296 1220556087099393 :=
  gridWindow_sound (e:=25) data102 1220540786278385 prev (by decide +kernel)
private theorem p103 : Nat.Prime 1220556087099373 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 419, 3167, 76650397]},.lucas {root := 5, primeFactors := [2, 1583]},.lucas {root := 5, primeFactors := [2, 7, 113]},.lucas {root := 5, primeFactors := [2, 3, 6387533]},.lucas {root := 2, primeFactors := [2, 37, 43159]},.lucas {root := 3, primeFactors := [2, 3, 7193]},.lucas {root := 3, primeFactors := [2, 29, 31]}])
private theorem part103 (prev : WindowThrough 4294967296 1220556087099393) : WindowThrough 4294967296 1220560382066669 :=
  single_window_step p103 ⟨610278043549686,by decide⟩ (by decide) prev
private def data104 : List (ℕ × ℕ) := [(18187759,3),(18187815,11),(18187855,3)]
private theorem part104 (prev : WindowThrough 4294967296 1220560382066669) : WindowThrough 4294967296 1220570582614017 :=
  gridWindow_sound (e:=25) data104 1220560382066669 prev (by decide +kernel)
private theorem p105 : Nat.Prime 1220570582614003 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7433, 9122760233]},.lucas {root := 3, primeFactors := [2, 929]},.lucas {root := 3, primeFactors := [2, 109, 10461881]},.lucas {root := 3, primeFactors := [2, 5, 11, 13, 31, 59]}])
private theorem part105 (prev : WindowThrough 4294967296 1220570582614017) : WindowThrough 4294967296 1220574877581299 :=
  single_window_step p105 ⟨610285291307001,by decide⟩ (by decide) prev
private def data106 : List (ℕ × ℕ) := [(18187969,3),(18187990,3),(18188052,7),(18188097,7),(18188128,3),(18188178,5),(18188230,3),(18188248,3),(18188310,11),(18188373,5),(18188422,3),(18188467,3),(18188527,3),(18188577,7),(18188635,3),(18188674,3),(18188733,5),(18188793,5),(18188830,3),(18188860,3),(18188920,3),(18188983,3),(18188995,3),(18189058,3),(18189097,3),(18189145,3),(18189207,7),(18189270,7),(18189322,3),(18189363,5),(18189412,3),(18189465,11),(18189517,3),(18189574,3),(18189634,3),(18189697,3),(18189717,19),(18189777,7),(18189838,3),(18189900,7),(18189949,3),(18189979,3),(18190027,3),(18190080,19),(18190143,5),(18190197,7),(18190249,3),(18190287,7)]
private theorem part106 (prev : WindowThrough 4294967296 1220574877581299) : WindowThrough 4294967296 1220733791371265 :=
  gridWindow_sound (e:=25) data106 1220574877581299 prev (by decide +kernel)
private theorem p107 : Nat.Prime 1220733791371231 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 40691126379041]},.lucas {root := 3, primeFactors := [2, 5, 719, 353712851]},.lucas {root := 2, primeFactors := [2, 5, 7074257]},.lucas {root := 3, primeFactors := [2, 7, 83, 761]}])
private theorem part107 (prev : WindowThrough 4294967296 1220733791371265) : WindowThrough 4294967296 1220738086338527 :=
  single_window_step p107 ⟨610366895685615,by decide⟩ (by decide) prev
private def data108 : List (ℕ × ℕ) := [(18190410,23),(18190468,3),(18190489,3),(18190537,3),(18190560,7),(18190615,3),(18190645,3),(18190699,3),(18190743,5),(18190798,3),(18190852,3),(18190897,3),(18190960,3),(18190995,7),(18191044,3),(18191107,3),(18191158,3),(18191200,3),(18191263,3)]
private theorem part108 (prev : WindowThrough 4294967296 1220738086338527) : WindowThrough 4294967296 1220799289622529 :=
  gridWindow_sound (e:=25) data108 1220738086338527 prev (by decide +kernel)
private theorem p109 : Nat.Prime 1220799289622467 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 31, 113, 179, 324488903]},.lucas {root := 5, primeFactors := [2, 162244451]},.lucas {root := 2, primeFactors := [2, 5, 3244889]},.lucas {root := 3, primeFactors := [2, 405611]},.lucas {root := 2, primeFactors := [2, 5, 47, 863]}])
private theorem part109 (prev : WindowThrough 4294967296 1220799289622529) : WindowThrough 4294967296 1220803584589763 :=
  single_window_step p109 ⟨610399644811233,by decide⟩ (by decide) prev
private def data110 : List (ℕ × ℕ) := [(18191380,3),(18191442,7),(18191502,23),(18191560,3),(18191622,7),(18191677,3),(18191737,3),(18191797,3),(18191854,3),(18191895,7),(18191953,3),(18192000,7),(18192042,7),(18192093,5),(18192154,3),(18192187,3),(18192243,5),(18192295,3),(18192358,3),(18192409,3),(18192465,7),(18192525,7),(18192583,3),(18192637,3)]
private theorem part110 (prev : WindowThrough 4294967296 1220803584589763) : WindowThrough 4294967296 1220891497201665 :=
  gridWindow_sound (e:=25) data110 1220803584589763 prev (by decide +kernel)
private theorem p111 : Nat.Prime 1220891497201627 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7321, 26759, 1038689]},.lucas {root := 7, primeFactors := [2, 3, 5, 61]},.lucas {root := 13, primeFactors := [2, 17, 787]},.lucas {root := 3, primeFactors := [2, 7, 4637]},.lucas {root := 2, primeFactors := [2, 19, 61]}])
private theorem part111 (prev : WindowThrough 4294967296 1220891497201665) : WindowThrough 4294967296 1220895792168923 :=
  single_window_step p111 ⟨610445748600813,by decide⟩ (by decide) prev
private def data112 : List (ℕ × ℕ) := [(18192748,3),(18192790,3)]
private theorem part112 (prev : WindowThrough 4294967296 1220895792168923) : WindowThrough 4294967296 1220901764857857 :=
  gridWindow_sound (e:=25) data112 1220895792168923 prev (by decide +kernel)
private theorem p113 : Nat.Prime 1220901764857717 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 31, 701, 4681874453]},.lucas {root := 2, primeFactors := [2, 107, 263, 41593]},.lucas {root := 5, primeFactors := [2, 3, 1733]},.lucas {root := 2, primeFactors := [2, 433]}])
private theorem part113 (prev : WindowThrough 4294967296 1220901764857857) : WindowThrough 4294967296 1220906059825013 :=
  single_window_step p113 ⟨610450882428858,by decide⟩ (by decide) prev
private def data114 : List (ℕ × ℕ) := [(18192913,3),(18192955,3),(18193018,3),(18193080,7),(18193123,3),(18193185,7),(18193242,7),(18193303,3),(18193354,3),(18193410,7),(18193428,5),(18193483,3),(18193534,3),(18193563,5),(18193624,3),(18193675,3),(18193734,5),(18193783,3),(18193843,3),(18193903,3),(18193960,3)]
private theorem part114 (prev : WindowThrough 4294967296 1220906059825013) : WindowThrough 4294967296 1220980282228737 :=
  gridWindow_sound (e:=25) data114 1220906059825013 prev (by decide +kernel)
private theorem p115 : Nat.Prime 1220980282228723 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 17, 17909, 668401079]},.lucas {root := 2, primeFactors := [2, 11, 37]},.lucas {root := 11, primeFactors := [2, 37, 229, 39443]},.lucas {root := 2, primeFactors := [2, 13, 37, 41]}])
private theorem part115 (prev : WindowThrough 4294967296 1220980282228737) : WindowThrough 4294967296 1220984577196019 :=
  single_window_step p115 ⟨610490141114361,by decide⟩ (by decide) prev
private def data116 : List (ℕ × ℕ) := [(18194082,7),(18194122,3),(18194178,5),(18194227,3),(18194289,5),(18194350,3),(18194353,3)]
private theorem part116 (prev : WindowThrough 4294967296 1220984577196019) : WindowThrough 4294967296 1221006656012289 :=
  gridWindow_sound (e:=25) data116 1220984577196019 prev (by decide +kernel)
private theorem p117 : Nat.Prime 1221006656012261 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 5, 13, 10993, 13669, 31253]},.lucas {root := 7, primeFactors := [2, 3, 229]},.lucas {root := 6, primeFactors := [2, 3, 17, 67]},.lucas {root := 2, primeFactors := [2, 13, 601]}])
private theorem part117 (prev : WindowThrough 4294967296 1221006656012289) : WindowThrough 4294967296 1221010950979557 :=
  single_window_step p117 ⟨610503328006130,by decide⟩ (by decide) prev
private def data118 : List (ℕ × ℕ) := [(18194470,3),(18194515,3),(18194575,3),(18194607,7),(18194653,3),(18194704,3),(18194767,3),(18194824,3),(18194884,3),(18194922,7),(18194982,7),(18195043,3),(18195100,3),(18195142,3),(18195177,17),(18195229,3),(18195270,11),(18195312,11),(18195355,3)]
private theorem part118 (prev : WindowThrough 4294967296 1221010950979557) : WindowThrough 4294967296 1221073899094017 :=
  gridWindow_sound (e:=25) data118 1221010950979557 prev (by decide +kernel)
private theorem p119 : Nat.Prime 1221073899093991 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 13567487767711]},.lucas {root := 6, primeFactors := [2, 3, 5, 71, 79, 3847, 20959]},.lucas {root := 5, primeFactors := [2, 3, 641]},.lucas {root := 7, primeFactors := [2, 3, 7, 499]}])
private theorem part119 (prev : WindowThrough 4294967296 1221073899094017) : WindowThrough 4294967296 1221078194061287 :=
  single_window_step p119 ⟨610536949546995,by decide⟩ (by decide) prev
theorem step (prev : WindowThrough 4294967296 1217569742651393) : WindowThrough 4294967296 1221078194061287 := part119 (part118 (part117 (part116 (part115 (part114 (part113 (part112 (part111 (part110 (part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors059
