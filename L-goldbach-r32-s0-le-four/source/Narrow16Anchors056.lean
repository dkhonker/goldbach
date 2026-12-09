import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors056
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(17986759,3),(17986795,3),(17986828,3),(17986885,3),(17986938,5),(17986993,3),(17987013,5),(17987059,3),(17987122,3),(17987148,5)]
private theorem part0 (prev : WindowThrough 4294967296 1207071634620417) : WindowThrough 4294967296 1207101363847169 :=
  gridWindow_sound (e:=25) data0 1207071634620417 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1207101363847151 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 5, 107, 1181, 3877, 49277]},.lucas {root := 7, primeFactors := [2, 5, 59]},.lucas {root := 2, primeFactors := [2, 3, 17, 19]},.lucas {root := 2, primeFactors := [2, 97, 127]}])
private theorem part1 (prev : WindowThrough 4294967296 1207101363847169) : WindowThrough 4294967296 1207105658814447 :=
  single_window_step p1 ⟨603550681923575,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(17987274,5),(17987314,3)]
private theorem part2 (prev : WindowThrough 4294967296 1207105658814447) : WindowThrough 4294967296 1207112503918593 :=
  gridWindow_sound (e:=25) data2 1207105658814447 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1207112503918583 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 5669, 106466087839]},.lucas {root := 3, primeFactors := [2, 13, 109]},.lucas {root := 6, primeFactors := [2, 3, 11, 1613122543]},.lucas {root := 3, primeFactors := [2, 3, 331, 270749]},.lucas {root := 2, primeFactors := [2, 113, 599]}])
private theorem part3 (prev : WindowThrough 4294967296 1207112503918593) : WindowThrough 4294967296 1207116798885879 :=
  single_window_step p3 ⟨603556251959291,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(17987418,5),(17987475,19),(17987538,5),(17987589,5),(17987647,3),(17987697,11),(17987754,5),(17987763,5),(17987820,7),(17987854,3),(17987917,3),(17987980,3),(17987994,5)]
private theorem part4 (prev : WindowThrough 4294967296 1207116798885879) : WindowThrough 4294967296 1207158137946113 :=
  gridWindow_sound (e:=25) data4 1207116798885879 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1207158137946109 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 17, 19391, 101721449]},.lucas {root := 11, primeFactors := [2, 5, 7, 277]},.lucas {root := 3, primeFactors := [2, 751, 16931]},.lucas {root := 2, primeFactors := [2, 5, 1693]},.lucas {root := 2, primeFactors := [2, 3, 47]}])
private theorem part5 (prev : WindowThrough 4294967296 1207158137946113) : WindowThrough 4294967296 1207162432913405 :=
  single_window_step p5 ⟨603579068973054,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(17988120,7),(17988183,5),(17988237,7),(17988289,3),(17988342,7),(17988378,5),(17988414,5)]
private theorem part6 (prev : WindowThrough 4294967296 1207162432913405) : WindowThrough 4294967296 1207186323668993 :=
  gridWindow_sound (e:=25) data6 1207162432913405 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1207186323668959 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 61, 827, 3988299019]},.lucas {root := 3, primeFactors := [2, 3, 11, 60428773]},.lucas {root := 2, primeFactors := [2, 3, 1678577]},.lucas {root := 3, primeFactors := [2, 104911]},.lucas {root := 6, primeFactors := [2, 3, 5, 13, 269]}])
private theorem part7 (prev : WindowThrough 4294967296 1207186323668993) : WindowThrough 4294967296 1207190618636255 :=
  single_window_step p7 ⟨603593161834479,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(17988534,5),(17988595,3),(17988652,3),(17988715,3),(17988769,3),(17988832,3),(17988859,3)]
private theorem part8 (prev : WindowThrough 4294967296 1207190618636255) : WindowThrough 4294967296 1207216187113473 :=
  gridWindow_sound (e:=25) data8 1207190618636255 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1207216187113403 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 603608093556701]},.lucas {root := 3, primeFactors := [2, 5, 19, 53, 97, 61795073]},.lucas {root := 3, primeFactors := [2, 199, 1213]},.lucas {root := 2, primeFactors := [2, 3, 101]}])
private theorem part9 (prev : WindowThrough 4294967296 1207216187113473) : WindowThrough 4294967296 1207220482080699 :=
  single_window_step p9 ⟨603608093556701,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(17988984,5),(17989033,3),(17989090,3),(17989152,11),(17989215,11),(17989269,5),(17989327,3),(17989348,3),(17989405,3),(17989447,3),(17989495,3),(17989554,5),(17989612,3),(17989674,5),(17989737,7),(17989785,13)]
private theorem part10 (prev : WindowThrough 4294967296 1207220482080699) : WindowThrough 4294967296 1207278329921537 :=
  gridWindow_sound (e:=25) data10 1207220482080699 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1207278329921527 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 12919, 15574971359]},.lucas {root := 6, primeFactors := [2, 3, 2153]},.lucas {root := 3, primeFactors := [2, 269]},.lucas {root := 17, primeFactors := [2, 4643, 1677253]},.lucas {root := 5, primeFactors := [2, 11, 211]},.lucas {root := 2, primeFactors := [2, 3, 23, 59, 103]}])
private theorem part11 (prev : WindowThrough 4294967296 1207278329921537) : WindowThrough 4294967296 1207282624888823 :=
  single_window_step p11 ⟨603639164960763,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(17989908,5),(17989954,3),(17990002,3),(17990032,3),(17990094,5),(17990148,5),(17990205,11),(17990239,3),(17990289,5),(17990350,3)]
private theorem part12 (prev : WindowThrough 4294967296 1207282624888823) : WindowThrough 4294967296 1207316246429697 :=
  gridWindow_sound (e:=25) data12 1207282624888823 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1207316246429681 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 5, 15091453080371]},.lucas {root := 2, primeFactors := [2, 5, 19, 61, 1123477]},.lucas {root := 2, primeFactors := [2, 3, 251, 373]}])
private theorem part13 (prev : WindowThrough 4294967296 1207316246429697) : WindowThrough 4294967296 1207320541396977 :=
  single_window_step p13 ⟨603658123214840,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(17990470,3),(17990505,7),(17990554,3),(17990598,5),(17990647,3)]
private theorem part14 (prev : WindowThrough 4294967296 1207320541396977) : WindowThrough 4294967296 1207336177762305 :=
  gridWindow_sound (e:=25) data14 1207320541396977 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1207336177762249 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 173, 515993, 563543]},.lucas {root := 3, primeFactors := [2, 64499]},.lucas {root := 2, primeFactors := [2, 7, 17, 271]},.lucas {root := 5, primeFactors := [2, 7, 40253]},.lucas {root := 2, primeFactors := [2, 29, 347]}])
private theorem part15 (prev : WindowThrough 4294967296 1207336177762305) : WindowThrough 4294967296 1207340472729545 :=
  single_window_step p15 ⟨603668088881124,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(17990749,3),(17990805,11),(17990862,7),(17990910,11),(17990967,7),(17990997,7),(17991037,3),(17991084,5),(17991127,3),(17991150,11),(17991207,7),(17991270,7),(17991322,3),(17991372,11),(17991414,5),(17991462,11)]
private theorem part16 (prev : WindowThrough 4294967296 1207340472729545) : WindowThrough 4294967296 1207390871486465 :=
  gridWindow_sound (e:=25) data16 1207340472729545 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1207390871486441 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 197, 1031, 1171, 126913]},.lucas {root := 14, primeFactors := [2, 5, 103]},.lucas {root := 2, primeFactors := [2, 3, 5, 13]},.lucas {root := 5, primeFactors := [2, 3, 661]}])
private theorem part17 (prev : WindowThrough 4294967296 1207390871486465) : WindowThrough 4294967296 1207395166453737 :=
  single_window_step p17 ⟨603695435743220,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(17991579,5),(17991637,3),(17991660,7),(17991708,5),(17991757,3),(17991778,3),(17991838,3),(17991877,3),(17991939,5),(17991997,3),(17992054,3),(17992110,7),(17992173,5),(17992218,5),(17992267,3),(17992324,3),(17992363,3),(17992422,11),(17992479,5),(17992537,3),(17992599,5),(17992635,7),(17992689,5),(17992732,3),(17992789,3),(17992834,3),(17992870,3),(17992912,3),(17992960,3),(17993007,7),(17993070,7),(17993122,3),(17993182,3),(17993214,5),(17993275,3),(17993332,3),(17993362,3),(17993424,5),(17993437,3),(17993499,5)]
private theorem part18 (prev : WindowThrough 4294967296 1207395166453737) : WindowThrough 4294967296 1207527572242433 :=
  gridWindow_sound (e:=25) data18 1207395166453737 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1207527572242399 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 11, 29, 110977, 5684891]},.lucas {root := 5, primeFactors := [2, 3, 17]},.lucas {root := 2, primeFactors := [2, 5, 431, 1319]},.lucas {root := 13, primeFactors := [2, 659]}])
private theorem part19 (prev : WindowThrough 4294967296 1207527572242433) : WindowThrough 4294967296 1207531867209695 :=
  single_window_step p19 ⟨603763786121199,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(17993595,7),(17993643,5),(17993700,7),(17993760,7),(17993818,3),(17993880,11),(17993929,3),(17993958,5)]
private theorem part20 (prev : WindowThrough 4294967296 1207531867209695) : WindowThrough 4294967296 1207558375211009 :=
  gridWindow_sound (e:=25) data20 1207531867209695 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1207558375210991 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 5, 11, 117727, 93247967]},.lucas {root := 6, primeFactors := [2, 3, 7, 2803]},.lucas {root := 2, primeFactors := [2, 3, 467]},.lucas {root := 5, primeFactors := [2, 7, 59, 79, 1429]},.lucas {root := 6, primeFactors := [2, 3, 7, 17]}])
private theorem part21 (prev : WindowThrough 4294967296 1207558375211009) : WindowThrough 4294967296 1207562670178287 :=
  single_window_step p21 ⟨603779187605495,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(17994082,3),(17994145,3),(17994208,3),(17994270,11),(17994319,3),(17994364,3),(17994423,5),(17994469,3),(17994529,3),(17994570,13),(17994630,7),(17994685,3),(17994745,3),(17994792,7),(17994853,3),(17994913,3),(17994969,5),(17995000,3)]
private theorem part22 (prev : WindowThrough 4294967296 1207562670178287) : WindowThrough 4294967296 1207628302647297 :=
  gridWindow_sound (e:=25) data22 1207562670178287 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1207628302647289 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 5237, 74189, 129509]},.lucas {root := 3, primeFactors := [2, 7, 11, 17]},.lucas {root := 2, primeFactors := [2, 17, 1091]},.lucas {root := 2, primeFactors := [2, 5, 109]},.lucas {root := 2, primeFactors := [2, 32377]},.lucas {root := 5, primeFactors := [2, 3, 19, 71]}])
private theorem part23 (prev : WindowThrough 4294967296 1207628302647297) : WindowThrough 4294967296 1207632597614585 :=
  single_window_step p23 ⟨603814151323644,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(17995114,3),(17995153,3),(17995209,5),(17995257,11),(17995275,7)]
private theorem part24 (prev : WindowThrough 4294967296 1207632597614585) : WindowThrough 4294967296 1207646757584897 :=
  gridWindow_sound (e:=25) data24 1207632597614585 prev (by decide +kernel)
private theorem p25 : Nat.Prime 1207646757584887 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 395897, 508401073]},.lucas {root := 3, primeFactors := [2, 17, 41, 71]},.lucas {root := 7, primeFactors := [2, 3, 3530563]},.lucas {root := 5, primeFactors := [2, 3, 7, 84061]},.lucas {root := 7, primeFactors := [2, 3, 5, 467]}])
private theorem part25 (prev : WindowThrough 4294967296 1207646757584897) : WindowThrough 4294967296 1207651052552183 :=
  single_window_step p25 ⟨603823378792443,by decide⟩ (by decide) prev
private def data26 : List (ℕ × ℕ) := [(17995387,3),(17995450,3),(17995477,3),(17995518,5),(17995573,3),(17995600,3),(17995653,5),(17995692,7),(17995735,3),(17995798,3),(17995849,3),(17995912,3),(17995974,5),(17996014,3),(17996065,3),(17996125,3),(17996157,7)]
private theorem part26 (prev : WindowThrough 4294967296 1207651052552183) : WindowThrough 4294967296 1207705947602945 :=
  gridWindow_sound (e:=25) data26 1207651052552183 prev (by decide +kernel)
private theorem p27 : Nat.Prime 1207705947602941 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 2236492495561]},.lucas {root := 23, primeFactors := [2, 3, 5, 132247, 140929]},.lucas {root := 3, primeFactors := [2, 3, 31, 79]},.lucas {root := 7, primeFactors := [2, 3, 367]}])
private theorem part27 (prev : WindowThrough 4294967296 1207705947602945) : WindowThrough 4294967296 1207710242570237 :=
  single_window_step p27 ⟨603852973801470,by decide⟩ (by decide) prev
private def data28 : List (ℕ × ℕ) := [(17996233,3)]
private theorem part28 (prev : WindowThrough 4294967296 1207710242570237) : WindowThrough 4294967296 1207711047876609 :=
  gridWindow_sound (e:=25) data28 1207710242570237 prev (by decide +kernel)
private theorem p29 : Nat.Prime 1207711047876583 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 23, 8751529332439]},.lucas {root := 6, primeFactors := [2, 3, 47, 31033791959]},.lucas {root := 7, primeFactors := [2, 13, 17, 37, 1897627]},.lucas {root := 2, primeFactors := [2, 3, 316271]},.lucas {root := 7, primeFactors := [2, 5, 31627]},.lucas {root := 3, primeFactors := [2, 3, 7, 251]}])
private theorem part29 (prev : WindowThrough 4294967296 1207711047876609) : WindowThrough 4294967296 1207715342843879 :=
  single_window_step p29 ⟨603855523938291,by decide⟩ (by decide) prev
private def data30 : List (ℕ × ℕ) := [(17996349,5),(17996409,5),(17996428,3),(17996478,5),(17996532,7),(17996587,3),(17996649,5),(17996703,5),(17996757,19),(17996815,3),(17996877,7),(17996940,7),(17996989,3),(17997028,3)]
private theorem part30 (prev : WindowThrough 4294967296 1207715342843879) : WindowThrough 4294967296 1207764399423489 :=
  gridWindow_sound (e:=25) data30 1207715342843879 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1207764399423419 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 26371, 40813, 561083]},.lucas {root := 3, primeFactors := [2, 3, 5, 293]},.lucas {root := 2, primeFactors := [2, 3, 19, 179]},.lucas {root := 2, primeFactors := [2, 280541]},.lucas {root := 2, primeFactors := [2, 5, 13, 83]}])
private theorem part31 (prev : WindowThrough 4294967296 1207764399423489) : WindowThrough 4294967296 1207768694390715 :=
  single_window_step p31 ⟨603882199711709,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(17997153,5),(17997184,3)]
private theorem part32 (prev : WindowThrough 4294967296 1207768694390715) : WindowThrough 4294967296 1207774868406273 :=
  gridWindow_sound (e:=25) data32 1207768694390715 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1207774868406221 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 60388743420311]},.lucas {root := 11, primeFactors := [2, 5, 95857, 62998783]},.lucas {root := 10, primeFactors := [2, 3, 1997]},.lucas {root := 2, primeFactors := [2, 499]},.lucas {root := 6, primeFactors := [2, 3, 7, 11, 136361]},.lucas {root := 6, primeFactors := [2, 5, 7, 487]}])
private theorem part33 (prev : WindowThrough 4294967296 1207774868406273) : WindowThrough 4294967296 1207779163373517 :=
  single_window_step p33 ⟨603887434203110,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(17997295,3),(17997354,5),(17997415,3),(17997457,3),(17997520,3),(17997555,19),(17997618,5),(17997679,3),(17997730,3),(17997787,3),(17997823,3)]
private theorem part34 (prev : WindowThrough 4294967296 1207779163373517) : WindowThrough 4294967296 1207817750970369 :=
  gridWindow_sound (e:=25) data34 1207779163373517 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1207817750970349 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 7, 37483, 383608109]},.lucas {root := 2, primeFactors := [2, 3, 6247]},.lucas {root := 5, primeFactors := [2, 3, 347]},.lucas {root := 2, primeFactors := [2, 13, 479, 15401]},.lucas {root := 6, primeFactors := [2, 5, 7, 11]}])
private theorem part35 (prev : WindowThrough 4294967296 1207817750970369) : WindowThrough 4294967296 1207822045937645 :=
  single_window_step p35 ⟨603908875485174,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(17997913,3),(17997954,5),(17998012,3),(17998045,3),(17998105,3),(17998147,3)]
private theorem part36 (prev : WindowThrough 4294967296 1207822045937645) : WindowThrough 4294967296 1207839494242305 :=
  gridWindow_sound (e:=25) data36 1207822045937645 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1207839494242253 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 37, 257, 48383, 656329]},.lucas {root := 5, primeFactors := [2, 17, 1423]},.lucas {root := 3, primeFactors := [2, 3, 79]},.lucas {root := 17, primeFactors := [2, 3, 23, 29, 41]}])
private theorem part37 (prev : WindowThrough 4294967296 1207839494242305) : WindowThrough 4294967296 1207843789209549 :=
  single_window_step p37 ⟨603919747121126,by decide⟩ (by decide) prev
private def data38 : List (ℕ × ℕ) := [(17998264,3),(17998318,3),(17998368,5),(17998408,3),(17998462,3),(17998518,5),(17998572,7),(17998612,3)]
private theorem part38 (prev : WindowThrough 4294967296 1207843789209549) : WindowThrough 4294967296 1207870699864065 :=
  gridWindow_sound (e:=25) data38 1207843789209549 prev (by decide +kernel)
private theorem p39 : Nat.Prime 1207870699864027 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 11, 18301071210061]},.lucas {root := 2, primeFactors := [2, 3, 5, 305017853501]},.lucas {root := 2, primeFactors := [2, 5, 233, 2618179]},.lucas {root := 7, primeFactors := [2, 3, 29, 41, 367]}])
private theorem part39 (prev : WindowThrough 4294967296 1207870699864065) : WindowThrough 4294967296 1207874994831323 :=
  single_window_step p39 ⟨603935349932013,by decide⟩ (by decide) prev
private def data40 : List (ℕ × ℕ) := [(17998719,5),(17998758,5),(17998812,17),(17998857,11),(17998915,3),(17998974,5),(17999034,5),(17999095,3),(17999148,5),(17999202,7)]
private theorem part40 (prev : WindowThrough 4294967296 1207874994831323) : WindowThrough 4294967296 1207910294093825 :=
  gridWindow_sound (e:=25) data40 1207874994831323 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1207910294093821 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 4014191, 5015167]},.lucas {root := 19, primeFactors := [2, 5, 23, 31, 563]},.lucas {root := 3, primeFactors := [2, 3, 13, 113, 569]}])
private theorem part41 (prev : WindowThrough 4294967296 1207910294093825) : WindowThrough 4294967296 1207914589061117 :=
  single_window_step p41 ⟨603955147046910,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(17999299,3),(17999358,5),(17999418,5)]
private theorem part42 (prev : WindowThrough 4294967296 1207914589061117) : WindowThrough 4294967296 1207924789608449 :=
  gridWindow_sound (e:=25) data42 1207914589061117 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1207924789608409 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 684113, 73570009]},.lucas {root := 3, primeFactors := [2, 11, 13, 23]},.lucas {root := 11, primeFactors := [2, 3, 23, 133279]},.lucas {root := 3, primeFactors := [2, 3, 97, 229]}])
private theorem part43 (prev : WindowThrough 4294967296 1207924789608449) : WindowThrough 4294967296 1207929084575705 :=
  single_window_step p43 ⟨603962394804204,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(17999509,3),(17999568,5),(17999622,7),(17999685,7),(17999743,3),(17999800,3),(17999863,3),(17999923,3),(17999974,3),(18000034,3),(18000088,3),(18000139,3),(18000202,3),(18000237,7),(18000294,5),(18000357,7),(18000409,3),(18000459,5)]
private theorem part44 (prev : WindowThrough 4294967296 1207929084575705) : WindowThrough 4294967296 1207994649935873 :=
  gridWindow_sound (e:=25) data44 1207929084575705 prev (by decide +kernel)
private theorem p45 : Nat.Prime 1207994649935861 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 2251, 26832400043]},.lucas {root := 7, primeFactors := [2, 3, 5]},.lucas {root := 2, primeFactors := [2, 7, 1916600003]},.lucas {root := 2, primeFactors := [2, 958300001]},.lucas {root := 11, primeFactors := [2, 5, 7, 37]}])
private theorem part45 (prev : WindowThrough 4294967296 1207994649935873) : WindowThrough 4294967296 1207998944903157 :=
  single_window_step p45 ⟨603997324967930,by decide⟩ (by decide) prev
private def data46 : List (ℕ × ℕ) := [(18000580,3),(18000633,5),(18000688,3),(18000733,3),(18000795,7),(18000840,7),(18000870,11),(18000927,13),(18000990,19),(18001045,3),(18001105,3),(18001159,3),(18001204,3),(18001255,3),(18001315,3),(18001375,3),(18001434,5),(18001488,5),(18001540,3),(18001603,3),(18001654,3),(18001705,3),(18001764,5),(18001824,5),(18001878,5),(18001923,5),(18001977,17),(18002022,7),(18002083,3),(18002142,7),(18002200,3),(18002259,5),(18002292,13),(18002328,5),(18002389,3),(18002448,5),(18002488,3),(18002550,11),(18002608,3),(18002625,7)]
private theorem part46 (prev : WindowThrough 4294967296 1207998944903157) : WindowThrough 4294967296 1208140007735297 :=
  gridWindow_sound (e:=25) data46 1207998944903157 prev (by decide +kernel)
private theorem p47 : Nat.Prime 1208140007735189 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 829, 33121504763]},.lucas {root := 2, primeFactors := [2, 8681, 1907701]},.lucas {root := 15, primeFactors := [2, 5, 7, 31]},.lucas {root := 2, primeFactors := [2, 3, 5, 6359]},.lucas {root := 13, primeFactors := [2, 11, 17]}])
private theorem part47 (prev : WindowThrough 4294967296 1208140007735297) : WindowThrough 4294967296 1208144302702485 :=
  single_window_step p47 ⟨604070003867594,by decide⟩ (by decide) prev
private def data48 : List (ℕ × ℕ) := [(18002748,5),(18002785,3),(18002839,3),(18002890,3),(18002950,3),(18003010,3),(18003033,5),(18003093,5),(18003124,3),(18003184,3),(18003204,5)]
private theorem part48 (prev : WindowThrough 4294967296 1208144302702485) : WindowThrough 4294967296 1208178863767553 :=
  gridWindow_sound (e:=25) data48 1208144302702485 prev (by decide +kernel)
private theorem p49 : Nat.Prime 1208178863767507 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 29, 28933, 239987443]},.lucas {root := 2, primeFactors := [2, 3, 2411]},.lucas {root := 6, primeFactors := [2, 5, 241]},.lucas {root := 3, primeFactors := [2, 3, 19, 1051, 2003]},.lucas {root := 7, primeFactors := [2, 3, 5, 7]},.lucas {root := 5, primeFactors := [2, 7, 11, 13]}])
private theorem part49 (prev : WindowThrough 4294967296 1208178863767553) : WindowThrough 4294967296 1208183158734803 :=
  single_window_step p49 ⟨604089431883753,by decide⟩ (by decide) prev
private def data50 : List (ℕ × ℕ) := [(18003328,3),(18003385,3),(18003427,3),(18003484,3),(18003525,7),(18003568,3)]
private theorem part50 (prev : WindowThrough 4294967296 1208183158734803) : WindowThrough 4294967296 1208203291394049 :=
  gridWindow_sound (e:=25) data50 1208183158734803 prev (by decide +kernel)
private theorem p51 : Nat.Prime 1208203291394017 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 65609, 191825069]},.lucas {root := 3, primeFactors := [2, 59, 139]},.lucas {root := 2, primeFactors := [2, 47956267]},.lucas {root := 2, primeFactors := [2, 3, 19, 43, 1087]},.lucas {root := 3, primeFactors := [2, 3, 181]}])
private theorem part51 (prev : WindowThrough 4294967296 1208203291394049) : WindowThrough 4294967296 1208207586361313 :=
  single_window_step p51 ⟨604101645697008,by decide⟩ (by decide) prev
private def data52 : List (ℕ × ℕ) := [(18003685,3),(18003745,3),(18003798,5),(18003853,3),(18003877,3)]
private theorem part52 (prev : WindowThrough 4294967296 1208207586361313) : WindowThrough 4294967296 1208224028033025 :=
  gridWindow_sound (e:=25) data52 1208207586361313 prev (by decide +kernel)
private theorem p53 : Nat.Prime 1208224028033003 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 1601, 377334174901]},.lucas {root := 3, primeFactors := [2, 5]},.lucas {root := 2, primeFactors := [2, 3, 5, 47, 73, 366593]},.lucas {root := 3, primeFactors := [2, 179]}])
private theorem part53 (prev : WindowThrough 4294967296 1208224028033025) : WindowThrough 4294967296 1208228323000299 :=
  single_window_step p53 ⟨604112014016501,by decide⟩ (by decide) prev
private def data54 : List (ℕ × ℕ) := [(18004000,3),(18004050,7),(18004107,23),(18004162,3),(18004224,5),(18004273,3),(18004312,3),(18004374,5),(18004408,3),(18004462,3),(18004504,3),(18004560,11),(18004623,5),(18004672,3),(18004735,3),(18004792,3),(18004855,3),(18004902,11),(18004945,3),(18004987,3),(18005035,3),(18005082,7),(18005127,11),(18005184,5),(18005247,7),(18005283,5),(18005332,3),(18005394,5),(18005437,3)]
private theorem part54 (prev : WindowThrough 4294967296 1208228323000299) : WindowThrough 4294967296 1208328717860865 :=
  gridWindow_sound (e:=25) data54 1208228323000299 prev (by decide +kernel)
private theorem p55 : Nat.Prime 1208328717860813 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 2953, 54151, 1889101]},.lucas {root := 13, primeFactors := [2, 3, 41]},.lucas {root := 6, primeFactors := [2, 3, 5, 19]},.lucas {root := 6, primeFactors := [2, 3, 5, 2099]},.lucas {root := 2, primeFactors := [2, 1049]},.lucas {root := 3, primeFactors := [2, 131]}])
private theorem part55 (prev : WindowThrough 4294967296 1208328717860865) : WindowThrough 4294967296 1208333012828109 :=
  single_window_step p55 ⟨604164358930406,by decide⟩ (by decide) prev
private def data56 : List (ℕ × ℕ) := [(18005550,7),(18005610,17),(18005665,3),(18005712,7),(18005760,7),(18005800,3)]
private theorem part56 (prev : WindowThrough 4294967296 1208333012828109) : WindowThrough 4294967296 1208353078378497 :=
  gridWindow_sound (e:=25) data56 1208333012828109 prev (by decide +kernel)
private theorem p57 : Nat.Prime 1208353078378493 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 302088269594623]},.lucas {root := 10, primeFactors := [2, 3, 7, 7192577847491]},.lucas {root := 6, primeFactors := [2, 5, 7, 59, 6871, 36209]},.lucas {root := 3, primeFactors := [2, 3, 5, 229]},.lucas {root := 3, primeFactors := [2, 31, 73]}])
private theorem part57 (prev : WindowThrough 4294967296 1208353078378497) : WindowThrough 4294967296 1208357373345789 :=
  single_window_step p57 ⟨604176539189246,by decide⟩ (by decide) prev
private def data58 : List (ℕ × ℕ) := [(18005925,11),(18005985,7),(18006045,7),(18006102,13),(18006163,3),(18006222,7),(18006282,11),(18006337,3),(18006373,3),(18006429,5),(18006460,3),(18006510,7),(18006565,3),(18006604,3),(18006640,3),(18006699,5),(18006738,5),(18006787,3),(18006844,3),(18006900,17),(18006958,3),(18007014,5),(18007074,5),(18007128,5),(18007180,3),(18007234,3),(18007258,3),(18007300,3),(18007353,5),(18007405,3),(18007443,5),(18007482,7),(18007524,5),(18007569,5),(18007620,7),(18007675,3),(18007737,17),(18007795,3),(18007858,3),(18007885,3),(18007945,3),(18007987,3),(18008035,3),(18008098,3),(18008158,3),(18008209,3),(18008265,23),(18008298,5),(18008355,7),(18008382,17)]
private theorem part58 (prev : WindowThrough 4294967296 1208357373345789) : WindowThrough 4294967296 1208526353465345 :=
  gridWindow_sound (e:=25) data58 1208357373345789 prev (by decide +kernel)
private theorem p59 : Nat.Prime 1208526353465317 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 100710529455443]},.lucas {root := 2, primeFactors := [2, 41, 1228177188481]},.lucas {root := 7, primeFactors := [2, 3, 5, 11, 157, 587, 631]}])
private theorem part59 (prev : WindowThrough 4294967296 1208526353465345) : WindowThrough 4294967296 1208530648432613 :=
  single_window_step p59 ⟨604263176732658,by decide⟩ (by decide) prev
private def data60 : List (ℕ × ℕ) := [(18008509,3),(18008572,3),(18008613,5),(18008650,3),(18008710,3),(18008748,5),(18008782,3),(18008833,3),(18008893,3),(18008928,5),(18008983,3),(18009027,7),(18009082,3),(18009144,5),(18009205,3),(18009237,7),(18009292,3),(18009340,3),(18009400,3),(18009457,3),(18009520,3),(18009582,7),(18009625,3),(18009678,5),(18009715,3),(18009765,7),(18009810,11),(18009849,5),(18009894,5),(18009949,3),(18010003,3),(18010062,13),(18010122,7),(18010180,3),(18010234,3),(18010293,5),(18010318,3),(18010369,3),(18010429,3),(18010464,5),(18010500,7),(18010560,7),(18010608,5),(18010668,5),(18010717,3),(18010752,7),(18010803,5),(18010854,5),(18010903,3),(18010950,11),(18011007,11),(18011064,5),(18011122,3),(18011182,3),(18011239,3),(18011272,3),(18011328,5),(18011389,3),(18011422,3),(18011485,3),(18011515,3)]
private theorem part60 (prev : WindowThrough 4294967296 1208530648432613) : WindowThrough 4294967296 1208736605536257 :=
  gridWindow_sound (e:=25) data60 1208530648432613 prev (by decide +kernel)
private theorem p61 : Nat.Prime 1208736605536249 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 199, 381527, 663349]},.lucas {root := 5, primeFactors := [2, 190763]},.lucas {root := 11, primeFactors := [2, 11, 13, 23, 29]},.lucas {root := 2, primeFactors := [2, 3, 7, 53, 149]}])
private theorem part61 (prev : WindowThrough 4294967296 1208736605536257) : WindowThrough 4294967296 1208740900503545 :=
  single_window_step p61 ⟨604368302768124,by decide⟩ (by decide) prev
private def data62 : List (ℕ × ℕ) := [(18011634,5),(18011682,7),(18011745,7),(18011794,3),(18011848,3),(18011899,3),(18011962,3)]
private theorem part62 (prev : WindowThrough 4294967296 1208740900503545) : WindowThrough 4294967296 1208766603198465 :=
  gridWindow_sound (e:=25) data62 1208740900503545 prev (by decide +kernel)
private theorem p63 : Nat.Prime 1208766603198457 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 271, 367, 168800839]},.lucas {root := 3, primeFactors := [2, 3, 28133473]},.lucas {root := 5, primeFactors := [2, 3, 227, 1291]},.lucas {root := 2, primeFactors := [2, 3, 5, 43]}])
private theorem part63 (prev : WindowThrough 4294967296 1208766603198465) : WindowThrough 4294967296 1208770898165753 :=
  single_window_step p63 ⟨604383301599228,by decide⟩ (by decide) prev
private def data64 : List (ℕ × ℕ) := [(18012084,5),(18012147,13),(18012175,3),(18012232,3),(18012288,5),(18012334,3),(18012393,5),(18012453,5),(18012480,7),(18012540,23),(18012600,7),(18012663,5),(18012714,5),(18012757,3),(18012798,5),(18012843,5),(18012900,7),(18012960,17),(18013020,7),(18013080,7),(18013125,7),(18013162,3),(18013200,13),(18013260,11)]
private theorem part64 (prev : WindowThrough 4294967296 1208770898165753) : WindowThrough 4294967296 1208853710503937 :=
  gridWindow_sound (e:=25) data64 1208770898165753 prev (by decide +kernel)
private theorem p65 : Nat.Prime 1208853710503931 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 1003111, 120510463]},.lucas {root := 7, primeFactors := [2, 3, 5, 29, 1153]},.lucas {root := 5, primeFactors := [2, 3]},.lucas {root := 5, primeFactors := [2, 3, 107, 187711]},.lucas {root := 21, primeFactors := [2, 3, 5, 6257]},.lucas {root := 3, primeFactors := [2, 17, 23]}])
private theorem part65 (prev : WindowThrough 4294967296 1208853710503937) : WindowThrough 4294967296 1208858005471227 :=
  single_window_step p65 ⟨604426855251965,by decide⟩ (by decide) prev
private def data66 : List (ℕ × ℕ) := [(18013372,3),(18013435,3),(18013498,3),(18013554,5)]
private theorem part66 (prev : WindowThrough 4294967296 1208858005471227) : WindowThrough 4294967296 1208873440509953 :=
  gridWindow_sound (e:=25) data66 1208858005471227 prev (by decide +kernel)
private theorem p67 : Nat.Prime 1208873440509941 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 23, 2627985740239]},.lucas {root := 3, primeFactors := [2, 3, 62057, 261407]},.lucas {root := 3, primeFactors := [2, 7757]},.lucas {root := 2, primeFactors := [2, 7, 277]},.lucas {root := 10, primeFactors := [2, 29, 4507]},.lucas {root := 2, primeFactors := [2, 3, 751]}])
private theorem part67 (prev : WindowThrough 4294967296 1208873440509953) : WindowThrough 4294967296 1208877735477237 :=
  single_window_step p67 ⟨604436720254970,by decide⟩ (by decide) prev
private def data68 : List (ℕ × ℕ) := [(18013677,7),(18013740,7),(18013797,7),(18013822,3)]
private theorem part68 (prev : WindowThrough 4294967296 1208877735477237) : WindowThrough 4294967296 1208891425685505 :=
  gridWindow_sound (e:=25) data68 1208877735477237 prev (by decide +kernel)
private theorem p69 : Nat.Prime 1208891425685501 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 2417782851371]},.lucas {root := 2, primeFactors := [2, 5, 137, 1764805001]},.lucas {root := 3, primeFactors := [2, 5, 7, 50423]},.lucas {root := 5, primeFactors := [2, 17, 1483]},.lucas {root := 2, primeFactors := [2, 3, 13, 19]}])
private theorem part69 (prev : WindowThrough 4294967296 1208891425685505) : WindowThrough 4294967296 1208895720652797 :=
  single_window_step p69 ⟨604445712842750,by decide⟩ (by decide) prev
private def data70 : List (ℕ × ℕ) := [(18013948,3),(18014010,11),(18014058,5)]
private theorem part70 (prev : WindowThrough 4294967296 1208895720652797) : WindowThrough 4294967296 1208907263377409 :=
  gridWindow_sound (e:=25) data70 1208895720652797 prev (by decide +kernel)
private theorem p71 : Nat.Prime 1208907263377397 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 27475165076759]},.lucas {root := 7, primeFactors := [2, 7, 503, 3901613899]},.lucas {root := 2, primeFactors := [2, 3, 7, 13, 7145813]},.lucas {root := 2, primeFactors := [2, 223, 8011]},.lucas {root := 14, primeFactors := [2, 3, 5, 89]}])
private theorem part71 (prev : WindowThrough 4294967296 1208907263377409) : WindowThrough 4294967296 1208911558344693 :=
  single_window_step p71 ⟨604453631688698,by decide⟩ (by decide) prev
private def data72 : List (ℕ × ℕ) := [(18014160,7),(18014209,3),(18014238,5),(18014293,3),(18014317,3),(18014368,3),(18014404,3)]
private theorem part72 (prev : WindowThrough 4294967296 1208911558344693) : WindowThrough 4294967296 1208930483044353 :=
  gridWindow_sound (e:=25) data72 1208911558344693 prev (by decide +kernel)
private theorem p73 : Nat.Prime 1208930483044321 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 5, 1571, 4567, 351037]},.lucas {root := 2, primeFactors := [2, 5, 157]},.lucas {root := 3, primeFactors := [2, 3, 761]},.lucas {root := 5, primeFactors := [2, 3, 7, 199]}])
private theorem part73 (prev : WindowThrough 4294967296 1208930483044353) : WindowThrough 4294967296 1208934778011617 :=
  single_window_step p73 ⟨604465241522160,by decide⟩ (by decide) prev
private def data74 : List (ℕ × ℕ) := [(18014503,3),(18014562,11)]
private theorem part74 (prev : WindowThrough 4294967296 1208934778011617) : WindowThrough 4294967296 1208941086244865 :=
  gridWindow_sound (e:=25) data74 1208934778011617 prev (by decide +kernel)
private theorem p75 : Nat.Prime 1208941086244817 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 1040929, 72587869]},.lucas {root := 19, primeFactors := [2, 3, 7, 1549]},.lucas {root := 2, primeFactors := [2, 3, 43]},.lucas {root := 2, primeFactors := [2, 3, 6048989]},.lucas {root := 2, primeFactors := [2, 11, 137477]},.lucas {root := 2, primeFactors := [2, 34369]},.lucas {root := 7, primeFactors := [2, 3, 179]}])
private theorem part75 (prev : WindowThrough 4294967296 1208941086244865) : WindowThrough 4294967296 1208945381212113 :=
  single_window_step p75 ⟨604470543122408,by decide⟩ (by decide) prev
private def data76 : List (ℕ × ℕ) := [(18014689,3),(18014730,11),(18014763,5),(18014817,19),(18014880,17),(18014919,5),(18014973,5),(18015022,3),(18015075,7),(18015132,11),(18015187,3),(18015217,3),(18015279,5),(18015298,3),(18015357,7),(18015367,3)]
private theorem part76 (prev : WindowThrough 4294967296 1208945381212113) : WindowThrough 4294967296 1208995108880385 :=
  gridWindow_sound (e:=25) data76 1208945381212113 prev (by decide +kernel)
private theorem p77 : Nat.Prime 1208995108880353 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 1031, 12215033027]},.lucas {root := 14, primeFactors := [2, 5, 103]},.lucas {root := 2, primeFactors := [2, 7, 872502359]},.lucas {root := 7, primeFactors := [2, 7, 13, 4793969]},.lucas {root := 3, primeFactors := [2, 299623]},.lucas {root := 3, primeFactors := [2, 3, 49937]},.lucas {root := 3, primeFactors := [2, 3121]},.lucas {root := 7, primeFactors := [2, 3, 5, 13]}])
private theorem part77 (prev : WindowThrough 4294967296 1208995108880385) : WindowThrough 4294967296 1208999403847649 :=
  single_window_step p77 ⟨604497554440176,by decide⟩ (by decide) prev
private def data78 : List (ℕ × ℕ) := [(18015484,3),(18015544,3),(18015600,7),(18015640,3),(18015690,19),(18015747,7),(18015798,5),(18015847,3),(18015903,5),(18015955,3),(18015997,3),(18016057,3),(18016098,5),(18016152,13)]
private theorem part78 (prev : WindowThrough 4294967296 1208999403847649) : WindowThrough 4294967296 1209047789338625 :=
  gridWindow_sound (e:=25) data78 1208999403847649 prev (by decide +kernel)
private theorem p79 : Nat.Prime 1209047789338583 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 23, 947, 3527, 7869193]},.lucas {root := 5, primeFactors := [2, 41, 43]},.lucas {root := 10, primeFactors := [2, 3, 19, 17257]},.lucas {root := 5, primeFactors := [2, 3, 719]}])
private theorem part79 (prev : WindowThrough 4294967296 1209047789338625) : WindowThrough 4294967296 1209052084305879 :=
  single_window_step p79 ⟨604523894669291,by decide⟩ (by decide) prev
private def data80 : List (ℕ × ℕ) := [(18016273,3),(18016327,3),(18016387,3),(18016447,3),(18016509,5),(18016558,3),(18016615,3),(18016635,17),(18016684,3),(18016744,3),(18016783,3),(18016813,3),(18016858,3),(18016887,13),(18016938,5),(18016954,3),(18017008,3),(18017065,3),(18017110,3),(18017167,3),(18017205,7),(18017257,3),(18017320,3),(18017355,13)]
private theorem part80 (prev : WindowThrough 4294967296 1209052084305879) : WindowThrough 4294967296 1209128521302017 :=
  gridWindow_sound (e:=25) data80 1209052084305879 prev (by decide +kernel)
private theorem p81 : Nat.Prime 1209128521302011 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 331, 48889, 7471939]},.lucas {root := 34, primeFactors := [2, 3, 7, 97]},.lucas {root := 2, primeFactors := [2, 3, 43, 28961]},.lucas {root := 3, primeFactors := [2, 5, 181]}])
private theorem part81 (prev : WindowThrough 4294967296 1209128521302017) : WindowThrough 4294967296 1209132816269307 :=
  single_window_step p81 ⟨604564260651005,by decide⟩ (by decide) prev
private def data82 : List (ℕ × ℕ) := [(18017482,3),(18017545,3),(18017604,5),(18017653,3),(18017710,3),(18017772,7),(18017814,5),(18017857,3),(18017904,5),(18017967,17),(18018027,11),(18018069,5),(18018132,19),(18018192,7),(18018249,5),(18018295,3),(18018343,3),(18018364,3),(18018408,5),(18018465,7),(18018528,5),(18018583,3),(18018625,3)]
private theorem part82 (prev : WindowThrough 4294967296 1209132816269307) : WindowThrough 4294967296 1209213749559297 :=
  gridWindow_sound (e:=25) data82 1209132816269307 prev (by decide +kernel)
private theorem p83 : Nat.Prime 1209213749559209 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 4337, 34851675973]},.lucas {root := 3, primeFactors := [2, 271]},.lucas {root := 5, primeFactors := [2, 3, 31, 3022171]},.lucas {root := 2, primeFactors := [2, 3, 5, 131, 769]}])
private theorem part83 (prev : WindowThrough 4294967296 1209213749559297) : WindowThrough 4294967296 1209218044526505 :=
  single_window_step p83 ⟨604606874779604,by decide⟩ (by decide) prev
private def data84 : List (ℕ × ℕ) := [(18018742,3),(18018799,3),(18018849,5),(18018892,3),(18018954,5),(18019005,7),(18019054,3),(18019113,5),(18019170,7),(18019224,5),(18019269,5),(18019299,5),(18019350,11),(18019402,3),(18019462,3),(18019515,7),(18019578,5),(18019632,7),(18019675,3),(18019725,7),(18019770,23),(18019807,3),(18019848,5),(18019897,3),(18019959,5),(18019995,19),(18020047,3),(18020100,17),(18020155,3),(18020214,5),(18020275,3),(18020334,5),(18020388,5),(18020443,3),(18020494,3),(18020554,3),(18020598,5),(18020653,3),(18020692,3),(18020739,5),(18020790,7)]
private theorem part84 (prev : WindowThrough 4294967296 1209218044526505) : WindowThrough 4294967296 1209359040249857 :=
  gridWindow_sound (e:=25) data84 1209218044526505 prev (by decide +kernel)
private theorem p85 : Nat.Prime 1209359040249853 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 71, 3191, 148274887]},.lucas {root := 11, primeFactors := [2, 5, 11, 29]},.lucas {root := 3, primeFactors := [2, 3, 67, 103, 3581]},.lucas {root := 2, primeFactors := [2, 5, 179]}])
private theorem part85 (prev : WindowThrough 4294967296 1209359040249857) : WindowThrough 4294967296 1209363335217149 :=
  single_window_step p85 ⟨604679520124926,by decide⟩ (by decide) prev
private def data86 : List (ℕ × ℕ) := [(18020914,3),(18020958,5),(18021013,3),(18021069,5),(18021112,3),(18021159,5),(18021222,13),(18021270,7),(18021300,7),(18021354,5)]
private theorem part86 (prev : WindowThrough 4294967296 1209363335217149) : WindowThrough 4294967296 1209396889649153 :=
  gridWindow_sound (e:=25) data86 1209363335217149 prev (by decide +kernel)
private theorem p87 : Nat.Prime 1209396889649129 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 557, 271408637713]},.lucas {root := 7, primeFactors := [2, 3, 43, 73, 191, 9431]},.lucas {root := 7, primeFactors := [2, 5, 23, 41]}])
private theorem part87 (prev : WindowThrough 4294967296 1209396889649153) : WindowThrough 4294967296 1209401184616425 :=
  single_window_step p87 ⟨604698444824564,by decide⟩ (by decide) prev
private theorem p88 : Nat.Prime 1209401184616397 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 302350296154099]},.lucas {root := 2, primeFactors := [2, 3, 167, 175633, 1718053]},.lucas {root := 5, primeFactors := [2, 3, 3659]},.lucas {root := 2, primeFactors := [2, 31, 59]},.lucas {root := 5, primeFactors := [2, 3, 7, 113, 181]}])
private theorem part88 (prev : WindowThrough 4294967296 1209401184616425) : WindowThrough 4294967296 1209405479583693 :=
  single_window_step p88 ⟨604700592308198,by decide⟩ (by decide) prev
private def data89 : List (ℕ × ℕ) := [(18021514,3),(18021549,5),(18021595,3),(18021649,3),(18021709,3),(18021765,11),(18021828,5),(18021850,3),(18021892,3),(18021952,3),(18022014,5),(18022062,11),(18022122,11),(18022183,3),(18022234,3),(18022284,5),(18022347,11),(18022402,3),(18022444,3),(18022504,3),(18022558,3),(18022600,3),(18022650,11),(18022668,5),(18022729,3),(18022789,3),(18022848,5),(18022864,3)]
private theorem part89 (prev : WindowThrough 4294967296 1209405479583693) : WindowThrough 4294967296 1209498224033793 :=
  gridWindow_sound (e:=25) data89 1209405479583693 prev (by decide +kernel)
private theorem p90 : Nat.Prime 1209498224033779 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 28797576762709]},.lucas {root := 2, primeFactors := [2, 3, 13, 5779, 10647739]},.lucas {root := 2, primeFactors := [2, 3, 107]},.lucas {root := 7, primeFactors := [2, 3, 83, 7127]},.lucas {root := 5, primeFactors := [2, 7, 509]}])
private theorem part90 (prev : WindowThrough 4294967296 1209498224033793) : WindowThrough 4294967296 1209502519001075 :=
  single_window_step p90 ⟨604749112016889,by decide⟩ (by decide) prev
private def data91 : List (ℕ × ℕ) := [(18022987,3),(18023050,3),(18023103,5),(18023139,5),(18023194,3),(18023254,3),(18023314,3),(18023373,5),(18023427,17),(18023457,7),(18023512,3),(18023559,5),(18023622,7),(18023679,5),(18023718,5),(18023772,7),(18023805,11)]
private theorem part91 (prev : WindowThrough 4294967296 1209502519001075) : WindowThrough 4294967296 1209561373474817 :=
  gridWindow_sound (e:=25) data91 1209502519001075 prev (by decide +kernel)
private theorem p92 : Nat.Prime 1209561373474807 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 11, 83, 89, 2480937793]},.lucas {root := 5, primeFactors := [2, 3, 271, 47681]},.lucas {root := 3, primeFactors := [2, 5, 149]}])
private theorem part92 (prev : WindowThrough 4294967296 1209561373474817) : WindowThrough 4294967296 1209565668442103 :=
  single_window_step p92 ⟨604780686737403,by decide⟩ (by decide) prev
private def data93 : List (ℕ × ℕ) := [(18023929,3),(18023980,3),(18024042,7),(18024093,5),(18024153,5),(18024160,3)]
private theorem part93 (prev : WindowThrough 4294967296 1209565668442103) : WindowThrough 4294967296 1209585197121537 :=
  gridWindow_sound (e:=25) data93 1209565668442103 prev (by decide +kernel)
private theorem p94 : Nat.Prime 1209585197121479 := by primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2, 37, 449, 4519, 8055937]},.lucas {root := 3, primeFactors := [2, 3, 251]},.lucas {root := 5, primeFactors := [2, 3, 7, 37]}])
private theorem part94 (prev : WindowThrough 4294967296 1209585197121537) : WindowThrough 4294967296 1209589492088775 :=
  single_window_step p94 ⟨604792598560739,by decide⟩ (by decide) prev
private def data95 : List (ℕ × ℕ) := [(18024274,3),(18024327,11),(18024358,3),(18024394,3),(18024457,3),(18024472,3),(18024534,5),(18024583,3),(18024643,3),(18024670,3)]
private theorem part95 (prev : WindowThrough 4294967296 1209589492088775) : WindowThrough 4294967296 1209619422642177 :=
  gridWindow_sound (e:=25) data95 1209589492088775 prev (by decide +kernel)
private theorem p96 : Nat.Prime 1209619422642173 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 29, 10427753643467]},.lucas {root := 2, primeFactors := [2, 89003, 58580911]},.lucas {root := 2, primeFactors := [2, 44501]},.lucas {root := 2, primeFactors := [2, 5, 89]},.lucas {root := 6, primeFactors := [2, 3, 5, 683, 953]}])
private theorem part96 (prev : WindowThrough 4294967296 1209619422642177) : WindowThrough 4294967296 1209623717609469 :=
  single_window_step p96 ⟨604809711321086,by decide⟩ (by decide) prev
private def data97 : List (ℕ × ℕ) := [(18024759,5),(18024819,5),(18024873,5),(18024924,5),(18024957,11),(18025020,11),(18025083,5),(18025143,5),(18025165,3),(18025212,13),(18025269,5),(18025324,3),(18025353,5)]
private theorem part97 (prev : WindowThrough 4294967296 1209623717609469) : WindowThrough 4294967296 1209665257996289 :=
  gridWindow_sound (e:=25) data97 1209623717609469 prev (by decide +kernel)
private theorem p98 : Nat.Prime 1209665257996219 := by primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2, 3, 61, 22307, 148164089]},.lucas {root := 2, primeFactors := [2, 19, 587]},.lucas {root := 3, primeFactors := [2, 1759, 10529]},.lucas {root := 6, primeFactors := [2, 3, 293]},.lucas {root := 3, primeFactors := [2, 7, 47]}])
private theorem part98 (prev : WindowThrough 4294967296 1209665257996289) : WindowThrough 4294967296 1209669552963515 :=
  single_window_step p98 ⟨604832628998109,by decide⟩ (by decide) prev
private def data99 : List (ℕ × ℕ) := [(18025470,7),(18025525,3),(18025573,3),(18025605,7),(18025654,3),(18025714,3),(18025759,3),(18025798,3),(18025837,3),(18025900,3),(18025960,3),(18026002,3),(18026044,3),(18026103,5),(18026152,3),(18026197,3),(18026254,3),(18026304,5),(18026365,3),(18026409,5),(18026457,7),(18026508,5),(18026563,3),(18026602,3),(18026659,3),(18026709,5),(18026760,7),(18026815,3),(18026878,3),(18026925,19),(18026977,3)]
private theorem part99 (prev : WindowThrough 4294967296 1209669552963515) : WindowThrough 4294967296 1209774242791425 :=
  gridWindow_sound (e:=25) data99 1209669552963515 prev (by decide +kernel)
private theorem p100 : Nat.Prime 1209774242791399 := by primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2, 3, 283, 712470107651]},.lucas {root := 11, primeFactors := [2, 5, 7, 2035628879]},.lucas {root := 7, primeFactors := [2, 19, 53569181]},.lucas {root := 3, primeFactors := [2, 5, 7, 67, 5711]},.lucas {root := 19, primeFactors := [2, 5, 571]}])
private theorem part100 (prev : WindowThrough 4294967296 1209774242791425) : WindowThrough 4294967296 1209778537758695 :=
  single_window_step p100 ⟨604887121395699,by decide⟩ (by decide) prev
private def data101 : List (ℕ × ℕ) := [(18027100,3),(18027160,3),(18027219,5),(18027258,5),(18027319,3),(18027370,3),(18027405,7),(18027459,5),(18027514,3),(18027577,3),(18027627,11),(18027648,5)]
private theorem part101 (prev : WindowThrough 4294967296 1209778537758695) : WindowThrough 4294967296 1209819272839169 :=
  gridWindow_sound (e:=25) data101 1209778537758695 prev (by decide +kernel)
private theorem p102 : Nat.Prime 1209819272839109 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 61, 4958275708357]},.lucas {root := 2, primeFactors := [2, 3, 413189642363]},.lucas {root := 5, primeFactors := [2, 7, 419, 70438057]},.lucas {root := 5, primeFactors := [2, 3, 13, 401, 563]}])
private theorem part102 (prev : WindowThrough 4294967296 1209819272839169) : WindowThrough 4294967296 1209823567806405 :=
  single_window_step p102 ⟨604909636419554,by decide⟩ (by decide) prev
private def data103 : List (ℕ × ℕ) := [(18027775,3),(18027823,3),(18027877,3),(18027940,3),(18027975,19),(18028032,7),(18028084,3),(18028138,3),(18028179,5),(18028222,3),(18028278,5),(18028332,11),(18028392,7),(18028438,3),(18028492,3),(18028552,3),(18028615,3),(18028653,5),(18028704,5),(18028765,3),(18028824,5),(18028872,7),(18028894,3),(18028947,11),(18028999,3),(18029034,5),(18029070,7),(18029125,3),(18029175,7),(18029229,5),(18029290,3),(18029350,3),(18029400,7),(18029437,3)]
private theorem part103 (prev : WindowThrough 4294967296 1209823567806405) : WindowThrough 4294967296 1209939330596865 :=
  gridWindow_sound (e:=25) data103 1209823567806405 prev (by decide +kernel)
private theorem p104 : Nat.Prime 1209939330596849 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 37, 2043816436819]},.lucas {root := 3, primeFactors := [2, 3, 13, 31, 1699, 165833]},.lucas {root := 3, primeFactors := [2, 3, 283]},.lucas {root := 3, primeFactors := [2, 19, 1091]},.lucas {root := 2, primeFactors := [2, 5, 109]}])
private theorem part104 (prev : WindowThrough 4294967296 1209939330596865) : WindowThrough 4294967296 1209943625564145 :=
  single_window_step p104 ⟨604969665298424,by decide⟩ (by decide) prev
private theorem p105 : Nat.Prime 1209943625564123 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 59, 10253759538679]},.lucas {root := 15, primeFactors := [2, 3, 1708959923113]},.lucas {root := 5, primeFactors := [2, 3, 13, 71, 77146981]},.lucas {root := 2, primeFactors := [2, 3, 5, 89, 14447]},.lucas {root := 5, primeFactors := [2, 31, 233]}])
private theorem part105 (prev : WindowThrough 4294967296 1209943625564145) : WindowThrough 4294967296 1209947920531419 :=
  single_window_step p105 ⟨604971812782061,by decide⟩ (by decide) prev
private def data106 : List (ℕ × ℕ) := [(18029623,3),(18029680,3),(18029740,3),(18029782,3),(18029839,3),(18029892,11),(18029953,3),(18029979,5),(18030042,11),(18030100,3),(18030148,3),(18030202,3),(18030265,3),(18030312,11),(18030372,7),(18030429,5),(18030490,3),(18030534,5),(18030597,7),(18030655,3),(18030718,3),(18030772,3),(18030783,5)]
private theorem part106 (prev : WindowThrough 4294967296 1209947920531419) : WindowThrough 4294967296 1210029659127809 :=
  gridWindow_sound (e:=25) data106 1209947920531419 prev (by decide +kernel)
private theorem p107 : Nat.Prime 1210029659127769 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 59, 854540719723]},.lucas {root := 2, primeFactors := [2, 3, 15824828143]},.lucas {root := 6, primeFactors := [2, 3, 127, 2307499]},.lucas {root := 3, primeFactors := [2, 3, 23, 727]}])
private theorem part107 (prev : WindowThrough 4294967296 1210029659127809) : WindowThrough 4294967296 1210033954095065 :=
  single_window_step p107 ⟨605014829563884,by decide⟩ (by decide) prev
private def data108 : List (ℕ × ℕ) := [(18030859,3)]
private theorem part108 (prev : WindowThrough 4294967296 1210033954095065) : WindowThrough 4294967296 1210034759401473 :=
  gridWindow_sound (e:=25) data108 1210033954095065 prev (by decide +kernel)
private theorem p109 : Nat.Prime 1210034759401469 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 11, 13, 302206483367]},.lucas {root := 5, primeFactors := [2, 47, 8087, 397547]},.lucas {root := 5, primeFactors := [2, 13, 311]},.lucas {root := 2, primeFactors := [2, 197, 1009]}])
private theorem part109 (prev : WindowThrough 4294967296 1210034759401473) : WindowThrough 4294967296 1210039054368765 :=
  single_window_step p109 ⟨605017379700734,by decide⟩ (by decide) prev
private def data110 : List (ℕ × ℕ) := [(18030985,3),(18031048,3),(18031104,5),(18031150,3),(18031212,7),(18031267,3),(18031323,5),(18031359,5),(18031405,3),(18031453,3),(18031489,3),(18031548,5),(18031605,7)]
private theorem part110 (prev : WindowThrough 4294967296 1210039054368765) : WindowThrough 4294967296 1210084822614017 :=
  gridWindow_sound (e:=25) data110 1210039054368765 prev (by decide +kernel)
private theorem p111 : Nat.Prime 1210084822613951 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 43, 156781, 3589913]},.lucas {root := 2, primeFactors := [2, 3, 5, 13, 67]},.lucas {root := 3, primeFactors := [2, 163, 2753]},.lucas {root := 3, primeFactors := [2, 43]}])
private theorem part111 (prev : WindowThrough 4294967296 1210084822614017) : WindowThrough 4294967296 1210089117581247 :=
  single_window_step p111 ⟨605042411306975,by decide⟩ (by decide) prev
private def data112 : List (ℕ × ℕ) := [(18031708,3),(18031764,5),(18031818,5),(18031854,5),(18031902,13),(18031957,3),(18032007,23),(18032037,11)]
private theorem part112 (prev : WindowThrough 4294967296 1210089117581247) : WindowThrough 4294967296 1210113813643265 :=
  gridWindow_sound (e:=25) data112 1210089117581247 prev (by decide +kernel)
private theorem p113 : Nat.Prime 1210113813643223 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 31, 1193, 16360406317]},.lucas {root := 3, primeFactors := [2, 149]},.lucas {root := 2, primeFactors := [2, 3, 5021, 90511]},.lucas {root := 3, primeFactors := [2, 5, 251]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 431]}])
private theorem part113 (prev : WindowThrough 4294967296 1210113813643265) : WindowThrough 4294967296 1210118108610519 :=
  single_window_step p113 ⟨605056906821611,by decide⟩ (by decide) prev
private def data114 : List (ℕ × ℕ) := [(18032137,3),(18032200,3),(18032247,11),(18032302,3),(18032365,3),(18032422,3),(18032469,5),(18032490,11)]
private theorem part114 (prev : WindowThrough 4294967296 1210118108610519) : WindowThrough 4294967296 1210144213958657 :=
  gridWindow_sound (e:=25) data114 1210118108610519 prev (by decide +kernel)
private theorem p115 : Nat.Prime 1210144213958639 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 7, 31, 83, 1867, 17993887]},.lucas {root := 2, primeFactors := [2, 3, 311]},.lucas {root := 3, primeFactors := [2, 3, 2998981]},.lucas {root := 10, primeFactors := [2, 3, 5, 16661]},.lucas {root := 10, primeFactors := [2, 5, 7, 17]}])
private theorem part115 (prev : WindowThrough 4294967296 1210144213958657) : WindowThrough 4294967296 1210148508925935 :=
  single_window_step p115 ⟨605072106979319,by decide⟩ (by decide) prev
private def data116 : List (ℕ × ℕ) := [(18032613,5),(18032662,3),(18032710,3),(18032772,19),(18032832,17)]
private theorem part116 (prev : WindowThrough 4294967296 1210148508925935) : WindowThrough 4294967296 1210167165190145 :=
  gridWindow_sound (e:=25) data116 1210148508925935 prev (by decide +kernel)
private theorem p117 : Nat.Prime 1210167165190133 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5468893, 55320481]},.lucas {root := 2, primeFactors := [2, 3, 11, 13, 3187]},.lucas {root := 2, primeFactors := [2, 3, 59]},.lucas {root := 7, primeFactors := [2, 3, 5, 41, 937]}])
private theorem part117 (prev : WindowThrough 4294967296 1210167165190145) : WindowThrough 4294967296 1210171460157429 :=
  single_window_step p117 ⟨605083582595066,by decide⟩ (by decide) prev
private def data118 : List (ℕ × ℕ) := [(18032947,3),(18033007,3),(18033024,5)]
private theorem part118 (prev : WindowThrough 4294967296 1210171460157429) : WindowThrough 4294967296 1210180050092033 :=
  gridWindow_sound (e:=25) data118 1210171460157429 prev (by decide +kernel)
private theorem p119 : Nat.Prime 1210180050092021 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 7, 8644143214943]},.lucas {root := 5, primeFactors := [2, 43, 1087, 1471, 62861]},.lucas {root := 3, primeFactors := [2, 3, 181]},.lucas {root := 6, primeFactors := [2, 3, 5, 7]},.lucas {root := 3, primeFactors := [2, 5, 7, 449]}])
private theorem part119 (prev : WindowThrough 4294967296 1210180050092033) : WindowThrough 4294967296 1210184345059317 :=
  single_window_step p119 ⟨605090025046010,by decide⟩ (by decide) prev
private def data120 : List (ℕ × ℕ) := [(18033138,5),(18033199,3),(18033262,3),(18033325,3),(18033375,7),(18033435,11),(18033484,3),(18033532,3),(18033595,3),(18033640,3),(18033693,5),(18033732,7),(18033792,13),(18033844,3),(18033877,3)]
private theorem part120 (prev : WindowThrough 4294967296 1210184345059317) : WindowThrough 4294967296 1210237293953025 :=
  gridWindow_sound (e:=25) data120 1210184345059317 prev (by decide +kernel)
private theorem p121 : Nat.Prime 1210237293952993 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 43, 97, 12323, 245269]},.lucas {root := 2, primeFactors := [2, 61, 101]},.lucas {root := 7, primeFactors := [2, 3, 757]}])
private theorem part121 (prev : WindowThrough 4294967296 1210237293953025) : WindowThrough 4294967296 1210241588920289 :=
  single_window_step p121 ⟨605118646976496,by decide⟩ (by decide) prev
private def data122 : List (ℕ × ℕ) := [(18034002,11),(18034054,3),(18034104,5),(18034159,3),(18034200,11)]
private theorem part122 (prev : WindowThrough 4294967296 1210241588920289) : WindowThrough 4294967296 1210258970116097 :=
  gridWindow_sound (e:=25) data122 1210241588920289 prev (by decide +kernel)
private theorem p123 : Nat.Prime 1210258970116067 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 300431, 154938811]},.lucas {root := 17, primeFactors := [2, 5, 13, 2311]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 11]},.lucas {root := 3, primeFactors := [2, 3, 5, 13, 23, 751]}])
private theorem part123 (prev : WindowThrough 4294967296 1210258970116097) : WindowThrough 4294967296 1210263265083363 :=
  single_window_step p123 ⟨605129485058033,by decide⟩ (by decide) prev
private def data124 : List (ℕ × ℕ) := [(18034324,3),(18034353,5),(18034398,5)]
private theorem part124 (prev : WindowThrough 4294967296 1210263265083363) : WindowThrough 4294967296 1210272257671169 :=
  gridWindow_sound (e:=25) data124 1210263265083363 prev (by decide +kernel)
private theorem p125 : Nat.Prime 1210272257671133 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 15924634969357]},.lucas {root := 5, primeFactors := [2, 3, 139, 3182381089]},.lucas {root := 11, primeFactors := [2, 3, 5689, 5827]},.lucas {root := 11, primeFactors := [2, 3, 79]},.lucas {root := 2, primeFactors := [2, 3, 971]}])
private theorem part125 (prev : WindowThrough 4294967296 1210272257671169) : WindowThrough 4294967296 1210276552638429 :=
  single_window_step p125 ⟨605136128835566,by decide⟩ (by decide) prev
private def data126 : List (ℕ × ℕ) := [(18034503,5),(18034564,3),(18034620,19),(18034680,13),(18034732,3),(18034789,3)]
private theorem part126 (prev : WindowThrough 4294967296 1210276552638429) : WindowThrough 4294967296 1210298497236993 :=
  gridWindow_sound (e:=25) data126 1210276552638429 prev (by decide +kernel)
private theorem p127 : Nat.Prime 1210298497236949 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 14408315443297]},.lucas {root := 5, primeFactors := [2, 3, 50028873067]},.lucas {root := 3, primeFactors := [2, 3, 29, 67, 97, 14747]},.lucas {root := 2, primeFactors := [2, 73, 101]}])
private theorem part127 (prev : WindowThrough 4294967296 1210298497236993) : WindowThrough 4294967296 1210302792204245 :=
  single_window_step p127 ⟨605149248618474,by decide⟩ (by decide) prev
private def data128 : List (ℕ × ℕ) := [(18034912,3),(18034963,3),(18035025,7),(18035077,3)]
private theorem part128 (prev : WindowThrough 4294967296 1210302792204245) : WindowThrough 4294967296 1210317824589825 :=
  gridWindow_sound (e:=25) data128 1210302792204245 prev (by decide +kernel)
private theorem p129 : Nat.Prime 1210317824589803 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 12251, 49396695151]},.lucas {root := 2, primeFactors := [2, 5, 7]},.lucas {root := 3, primeFactors := [2, 3, 5, 11, 17, 160093]},.lucas {root := 5, primeFactors := [2, 3, 4447]},.lucas {root := 3, primeFactors := [2, 3, 13, 19]}])
private theorem part129 (prev : WindowThrough 4294967296 1210317824589825) : WindowThrough 4294967296 1210322119557099 :=
  single_window_step p129 ⟨605158912294901,by decide⟩ (by decide) prev
private def data130 : List (ℕ × ℕ) := [(18035167,3),(18035227,3),(18035278,3),(18035325,13),(18035377,3),(18035433,5),(18035494,3),(18035535,11),(18035580,7),(18035623,3),(18035649,5),(18035710,3),(18035739,5),(18035802,7),(18035845,3),(18035893,3),(18035955,11),(18036015,7),(18036067,3),(18036117,7),(18036175,3),(18036237,13),(18036300,13),(18036363,5),(18036412,3),(18036433,3),(18036480,17),(18036540,7),(18036594,5),(18036642,7),(18036687,7),(18036708,5),(18036768,5),(18036813,5)]
private theorem part130 (prev : WindowThrough 4294967296 1210322119557099) : WindowThrough 4294967296 1210434325577729 :=
  gridWindow_sound (e:=25) data130 1210322119557099 prev (by decide +kernel)
private theorem p131 : Nat.Prime 1210434325577723 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 6940391, 12457453]},.lucas {root := 23, primeFactors := [2, 5, 694039]},.lucas {root := 3, primeFactors := [2, 3, 131, 883]},.lucas {root := 14, primeFactors := [2, 3, 7, 148303]},.lucas {root := 3, primeFactors := [2, 3, 7, 11, 107]}])
private theorem part131 (prev : WindowThrough 4294967296 1210434325577729) : WindowThrough 4294967296 1210438620545019 :=
  single_window_step p131 ⟨605217162788861,by decide⟩ (by decide) prev
private def data132 : List (ℕ × ℕ) := [(18036924,5),(18036985,3),(18037020,7),(18037062,7),(18037119,5),(18037132,3),(18037188,5),(18037218,5),(18037270,3),(18037309,3),(18037354,3),(18037398,5),(18037453,3),(18037482,7),(18037518,5),(18037569,5),(18037627,3),(18037683,5),(18037744,3),(18037800,7),(18037855,3),(18037917,13),(18037953,5),(18038008,3),(18038068,3),(18038119,3),(18038155,3),(18038190,11),(18038229,5),(18038274,5),(18038329,3),(18038377,3),(18038418,5),(18038467,3),(18038527,3),(18038563,3),(18038614,3),(18038677,3),(18038724,5),(18038758,3),(18038817,11),(18038878,3),(18038937,17),(18038965,3)]
private theorem part132 (prev : WindowThrough 4294967296 1210438620545019) : WindowThrough 4294967296 1210578743853057 :=
  gridWindow_sound (e:=25) data132 1210438620545019 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1207071634620417) : WindowThrough 4294967296 1210578743853057 := part132 (part131 (part130 (part129 (part128 (part127 (part126 (part125 (part124 (part123 (part122 (part121 (part120 (part119 (part118 (part117 (part116 (part115 (part114 (part113 (part112 (part111 (part110 (part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors056
