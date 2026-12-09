import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors037
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(16995513,5),(16995573,5),(16995625,3),(16995658,3),(16995715,3),(16995772,3),(16995808,3),(16995870,7)]
private theorem part0 (prev : WindowThrough 4294967296 1140549838962689) : WindowThrough 4294967296 1140577823358977 :=
  gridWindow_sound (e:=25) data0 1140549838962689 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1140577823358907 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 7573, 25101849187]},.lucas {root := 2, primeFactors := [2, 3, 631]},.lucas {root := 3, primeFactors := [2, 3, 464849059]},.lucas {root := 2, primeFactors := [2, 3, 8783, 8821]},.lucas {root := 5, primeFactors := [2, 4391]},.lucas {root := 14, primeFactors := [2, 5, 439]},.lucas {root := 2, primeFactors := [2, 3, 5, 7]}])
private theorem part1 (prev : WindowThrough 4294967296 1140577823358977) : WindowThrough 4294967296 1140582118326203 :=
  single_window_step p1 ⟨570288911679453,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(16995978,5),(16996014,5),(16996050,7),(16996105,3),(16996153,3),(16996207,3),(16996248,5),(16996290,7),(16996312,3),(16996360,3),(16996408,3),(16996464,5),(16996482,11)]
private theorem part2 (prev : WindowThrough 4294967296 1140582118326203) : WindowThrough 4294967296 1140618893983745 :=
  gridWindow_sound (e:=25) data2 1140582118326203 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1140618893983651 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 2534708653297]},.lucas {root := 5, primeFactors := [2, 3, 367, 9829, 14639]},.lucas {root := 10, primeFactors := [2, 3, 7, 13]},.lucas {root := 11, primeFactors := [2, 13, 563]}])
private theorem part3 (prev : WindowThrough 4294967296 1140618893983745) : WindowThrough 4294967296 1140623188950947 :=
  single_window_step p3 ⟨570309446991825,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(16996609,3),(16996659,5),(16996708,3),(16996770,13),(16996818,5),(16996875,11),(16996923,5),(16996945,3)]
private theorem part4 (prev : WindowThrough 4294967296 1140623188950947) : WindowThrough 4294967296 1140649965387777 :=
  gridWindow_sound (e:=25) data4 1140623188950947 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1140649965387763 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 197, 950221, 1015571]},.lucas {root := 7, primeFactors := [2, 3, 5, 5279]},.lucas {root := 7, primeFactors := [2, 7, 13, 29]},.lucas {root := 2, primeFactors := [2, 5, 41, 2477]},.lucas {root := 2, primeFactors := [2, 619]}])
private theorem part5 (prev : WindowThrough 4294967296 1140649965387777) : WindowThrough 4294967296 1140654260355059 :=
  single_window_step p5 ⟨570324982693881,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(16997064,5),(16997115,11),(16997175,11)]
private theorem part6 (prev : WindowThrough 4294967296 1140654260355059) : WindowThrough 4294967296 1140665400426497 :=
  gridWindow_sound (e:=25) data6 1140654260355059 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1140665400426449 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 13, 701, 8087, 967363]},.lucas {root := 5, primeFactors := [2, 13, 311]},.lucas {root := 3, primeFactors := [2, 3, 11, 14657]},.lucas {root := 3, primeFactors := [2, 229]}])
private theorem part7 (prev : WindowThrough 4294967296 1140665400426497) : WindowThrough 4294967296 1140669695393745 :=
  single_window_step p7 ⟨570332700213224,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(16997278,3),(16997325,17),(16997374,3)]
private theorem part8 (prev : WindowThrough 4294967296 1140669695393745) : WindowThrough 4294967296 1140678755090433 :=
  gridWindow_sound (e:=25) data8 1140669695393745 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1140678755090419 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 577, 5861, 56216599]},.lucas {root := 3, primeFactors := [2, 5, 293]},.lucas {root := 3, primeFactors := [2, 3, 9369433]},.lucas {root := 5, primeFactors := [2, 3, 19, 761]}])
private theorem part9 (prev : WindowThrough 4294967296 1140678755090433) : WindowThrough 4294967296 1140683050057715 :=
  single_window_step p9 ⟨570339377545209,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(16997500,3),(16997557,3),(16997617,3),(16997665,3),(16997697,7)]
private theorem part10 (prev : WindowThrough 4294967296 1140683050057715) : WindowThrough 4294967296 1140700431253505 :=
  gridWindow_sound (e:=25) data10 1140683050057715 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1140700431253463 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 16057567, 35519093]},.lucas {root := 3, primeFactors := [2, 3, 7, 31, 4111]},.lucas {root := 12, primeFactors := [2, 3, 5, 137]},.lucas {root := 2, primeFactors := [2, 7, 641, 1979]},.lucas {root := 2, primeFactors := [2, 23, 43]}])
private theorem part11 (prev : WindowThrough 4294967296 1140700431253505) : WindowThrough 4294967296 1140704726220759 :=
  single_window_step p11 ⟨570350215626731,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(16997809,3),(16997872,3),(16997898,5)]
private theorem part12 (prev : WindowThrough 4294967296 1140704726220759) : WindowThrough 4294967296 1140713920135169 :=
  gridWindow_sound (e:=25) data12 1140704726220759 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1140713920135147 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 31, 223, 3928808801]},.lucas {root := 3, primeFactors := [2, 5, 7, 17, 41269]},.lucas {root := 2, primeFactors := [2, 3, 19, 181]}])
private theorem part13 (prev : WindowThrough 4294967296 1140713920135169) : WindowThrough 4294967296 1140718215102443 :=
  single_window_step p13 ⟨570356960067573,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(16998019,3),(16998082,3),(16998142,3),(16998178,3),(16998235,3),(16998292,3),(16998354,5),(16998408,5),(16998468,5),(16998514,3),(16998573,5),(16998628,3),(16998690,11),(16998745,3),(16998795,13),(16998853,3),(16998909,5),(16998957,7),(16999005,11),(16999059,5),(16999119,5),(16999182,7),(16999243,3),(16999293,5),(16999345,3),(16999389,5),(16999447,3),(16999509,5),(16999567,3),(16999605,19)]
private theorem part14 (prev : WindowThrough 4294967296 1140718215102443) : WindowThrough 4294967296 1140828474966017 :=
  gridWindow_sound (e:=25) data14 1140718215102443 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1140828474965939 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 11, 3209, 41233, 391907]},.lucas {root := 3, primeFactors := [2, 401]},.lucas {root := 5, primeFactors := [2, 3, 859]},.lucas {root := 2, primeFactors := [2, 29, 233]}])
private theorem part15 (prev : WindowThrough 4294967296 1140828474966017) : WindowThrough 4294967296 1140832769933235 :=
  single_window_step p15 ⟨570414237482969,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(16999710,11)]
private theorem part16 (prev : WindowThrough 4294967296 1140832769933235) : WindowThrough 4294967296 1140835521396737 :=
  gridWindow_sound (e:=25) data16 1140832769933235 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1140835521396691 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 7, 59, 30692373457]},.lucas {root := 5, primeFactors := [2, 3, 73, 83, 105533]},.lucas {root := 2, primeFactors := [2, 7, 3769]},.lucas {root := 7, primeFactors := [2, 3, 157]}])
private theorem part17 (prev : WindowThrough 4294967296 1140835521396737) : WindowThrough 4294967296 1140839816363987 :=
  single_window_step p17 ⟨570417760698345,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(16999833,5),(16999878,5),(16999935,7),(16999980,7),(17000014,3),(17000070,7),(17000127,7),(17000190,7),(17000197,3)]
private theorem part18 (prev : WindowThrough 4294967296 1140839816363987) : WindowThrough 4294967296 1140868203413505 :=
  gridWindow_sound (e:=25) data18 1140839816363987 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1140868203413461 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 71, 2999, 89299579]},.lucas {root := 17, primeFactors := [2, 1499]},.lucas {root := 2, primeFactors := [2, 7, 107]},.lucas {root := 2, primeFactors := [2, 3, 14883263]},.lucas {root := 5, primeFactors := [2, 17, 437743]},.lucas {root := 3, primeFactors := [2, 3, 83, 293]}])
private theorem part19 (prev : WindowThrough 4294967296 1140868203413505) : WindowThrough 4294967296 1140872498380757 :=
  single_window_step p19 ⟨570434101706730,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(17000320,3),(17000362,3),(17000419,3),(17000479,3),(17000542,3),(17000602,3)]
private theorem part20 (prev : WindowThrough 4294967296 1140872498380757) : WindowThrough 4294967296 1140895382503425 :=
  gridWindow_sound (e:=25) data20 1140872498380757 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1140895382503411 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 37, 53239, 6435343]},.lucas {root := 3, primeFactors := [2, 3, 19, 467]},.lucas {root := 5, primeFactors := [2, 3, 119173]},.lucas {root := 2, primeFactors := [2, 3, 9931]},.lucas {root := 10, primeFactors := [2, 3, 5, 331]}])
private theorem part21 (prev : WindowThrough 4294967296 1140895382503425) : WindowThrough 4294967296 1140899677470707 :=
  single_window_step p21 ⟨570447691251705,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(17000703,5),(17000764,3),(17000827,3),(17000890,3),(17000950,3),(17001009,5),(17001057,7),(17001120,7),(17001180,13),(17001237,7),(17001295,3),(17001358,3),(17001414,5),(17001462,11),(17001510,7),(17001543,5)]
private theorem part22 (prev : WindowThrough 4294967296 1140899677470707) : WindowThrough 4294967296 1140958531944449 :=
  gridWindow_sound (e:=25) data22 1140899677470707 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1140958531944419 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 51861751452019]},.lucas {root := 3, primeFactors := [2, 3, 960402804667]},.lucas {root := 2, primeFactors := [2, 3, 167, 958485833]},.lucas {root := 3, primeFactors := [2, 109, 1099181]},.lucas {root := 2, primeFactors := [2, 5, 54959]},.lucas {root := 7, primeFactors := [2, 27479]},.lucas {root := 7, primeFactors := [2, 11, 1249]},.lucas {root := 7, primeFactors := [2, 3, 13]}])
private theorem part23 (prev : WindowThrough 4294967296 1140958531944449) : WindowThrough 4294967296 1140962826911715 :=
  single_window_step p23 ⟨570479265972209,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(17001664,3),(17001714,5),(17001775,3),(17001834,5),(17001889,3),(17001939,5),(17001999,5),(17002062,23),(17002122,7),(17002177,3),(17002240,3),(17002272,11),(17002329,5),(17002390,3),(17002447,3),(17002462,3),(17002512,19),(17002567,3),(17002623,5),(17002672,3),(17002713,5),(17002765,3),(17002828,3),(17002848,5)]
private theorem part24 (prev : WindowThrough 4294967296 1140962826911715) : WindowThrough 4294967296 1141046109011969 :=
  gridWindow_sound (e:=25) data24 1140962826911715 prev (by decide +kernel)
private theorem p25 : Nat.Prime 1141046109011843 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 31, 47, 79273, 449051]},.lucas {root := 5, primeFactors := [2, 3, 367]},.lucas {root := 2, primeFactors := [2, 5, 7, 1283]},.lucas {root := 2, primeFactors := [2, 641]}])
private theorem part25 (prev : WindowThrough 4294967296 1141046109011969) : WindowThrough 4294967296 1141050403979139 :=
  single_window_step p25 ⟨570523054505921,by decide⟩ (by decide) prev
private def data26 : List (ℕ × ℕ) := [(17002975,3),(17003035,3),(17003097,11),(17003127,7),(17003164,3),(17003209,3),(17003269,3),(17003310,11),(17003373,5),(17003434,3),(17003493,5),(17003545,3),(17003590,3),(17003638,3),(17003692,3),(17003725,3),(17003757,7),(17003820,7),(17003865,7),(17003923,3),(17003935,3)]
private theorem part26 (prev : WindowThrough 4294967296 1141050403979139) : WindowThrough 4294967296 1141119056347137 :=
  gridWindow_sound (e:=25) data26 1141050403979139 prev (by decide +kernel)
private theorem p27 : Nat.Prime 1141119056347111 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 5, 149839, 84618161]},.lucas {root := 3, primeFactors := [2, 3, 13, 17, 113]},.lucas {root := 3, primeFactors := [2, 5, 11, 96157]},.lucas {root := 5, primeFactors := [2, 3, 2671]},.lucas {root := 7, primeFactors := [2, 3, 5, 89]}])
private theorem part27 (prev : WindowThrough 4294967296 1141119056347137) : WindowThrough 4294967296 1141123351314407 :=
  single_window_step p27 ⟨570559528173555,by decide⟩ (by decide) prev
private def data28 : List (ℕ × ℕ) := [(17004060,7),(17004112,3),(17004168,5),(17004229,3),(17004292,3),(17004333,5),(17004385,3),(17004448,3),(17004505,3),(17004544,3),(17004597,7),(17004654,5),(17004714,5),(17004765,7),(17004820,3),(17004880,3),(17004918,5),(17004975,7),(17005029,5),(17005089,5),(17005123,3),(17005180,3),(17005234,3),(17005278,5),(17005330,3),(17005380,23),(17005432,3),(17005482,7),(17005542,7),(17005594,3),(17005645,3),(17005702,3),(17005752,7),(17005815,7),(17005864,3),(17005908,5),(17005968,5),(17005983,5)]
private theorem part28 (prev : WindowThrough 4294967296 1141123351314407) : WindowThrough 4294967296 1141256495300609 :=
  gridWindow_sound (e:=25) data28 1141123351314407 prev (by decide +kernel)
private theorem p29 : Nat.Prime 1141256495300591 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 5, 19, 1783, 3368823967]},.lucas {root := 10, primeFactors := [2, 3, 11]},.lucas {root := 3, primeFactors := [2, 3, 62385629]},.lucas {root := 2, primeFactors := [2, 15596407]},.lucas {root := 3, primeFactors := [2, 3, 7, 17683]},.lucas {root := 5, primeFactors := [2, 3, 7, 421]}])
private theorem part29 (prev : WindowThrough 4294967296 1141256495300609) : WindowThrough 4294967296 1141260790267887 :=
  single_window_step p29 ⟨570628247650295,by decide⟩ (by decide) prev
private def data30 : List (ℕ × ℕ) := [(17006097,7),(17006139,5),(17006194,3),(17006247,11),(17006293,3),(17006335,3),(17006388,5),(17006409,5),(17006467,3),(17006527,3),(17006548,3)]
private theorem part30 (prev : WindowThrough 4294967296 1141260790267887) : WindowThrough 4294967296 1141294411808769 :=
  gridWindow_sound (e:=25) data30 1141260790267887 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1141294411808753 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 71330900738047]},.lucas {root := 5, primeFactors := [2, 3, 59, 201499719599]},.lucas {root := 17, primeFactors := [2, 79, 1275314681]},.lucas {root := 3, primeFactors := [2, 5, 919, 34693]},.lucas {root := 6, primeFactors := [2, 3, 7, 59]}])
private theorem part31 (prev : WindowThrough 4294967296 1141294411808769) : WindowThrough 4294967296 1141298706776049 :=
  single_window_step p31 ⟨570647205904376,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(17006664,5),(17006725,3),(17006784,5),(17006794,3)]
private theorem part32 (prev : WindowThrough 4294967296 1141298706776049) : WindowThrough 4294967296 1141310920589313 :=
  gridWindow_sound (e:=25) data32 1141298706776049 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1141310920589299 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 547, 115916201563]},.lucas {root := 2, primeFactors := [2, 3, 7, 2759909561]},.lucas {root := 3, primeFactors := [2, 5, 47, 67, 21911]},.lucas {root := 13, primeFactors := [2, 5, 7, 313]}])
private theorem part33 (prev : WindowThrough 4294967296 1141310920589313) : WindowThrough 4294967296 1141315215556595 :=
  single_window_step p33 ⟨570655460294649,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(17006920,3),(17006983,3),(17007034,3),(17007078,5),(17007120,7),(17007160,3),(17007213,5),(17007262,3),(17007309,5),(17007372,7),(17007427,3),(17007468,5),(17007507,13),(17007559,3),(17007619,3),(17007675,11),(17007729,5),(17007780,13),(17007823,3)]
private theorem part34 (prev : WindowThrough 4294967296 1141315215556595) : WindowThrough 4294967296 1141379975610369 :=
  gridWindow_sound (e:=25) data34 1141315215556595 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1141379975610353 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 857, 4721, 17631751]},.lucas {root := 6, primeFactors := [2, 5, 59]},.lucas {root := 3, primeFactors := [2, 3, 5, 23509]},.lucas {root := 2, primeFactors := [2, 3, 653]}])
private theorem part35 (prev : WindowThrough 4294967296 1141379975610369) : WindowThrough 4294967296 1141384270577649 :=
  single_window_step p35 ⟨570689987805176,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(17007949,3),(17008012,3),(17008075,3),(17008138,3),(17008200,13),(17008237,3),(17008299,5),(17008362,11),(17008425,11),(17008483,3),(17008522,3),(17008567,3),(17008627,3),(17008687,3),(17008749,5),(17008782,13),(17008845,13),(17008905,7),(17008957,3),(17008984,3),(17009044,3),(17009104,3),(17009149,3),(17009187,11),(17009232,17),(17009293,3),(17009349,5)]
private theorem part36 (prev : WindowThrough 4294967296 1141384270577649) : WindowThrough 4294967296 1141482383736833 :=
  gridWindow_sound (e:=25) data36 1141384270577649 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1141482383736823 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 379, 643, 28913723]},.lucas {root := 2, primeFactors := [2, 14456861]},.lucas {root := 2, primeFactors := [2, 5, 11, 65713]},.lucas {root := 10, primeFactors := [2, 3, 37]}])
private theorem part37 (prev : WindowThrough 4294967296 1141482383736833) : WindowThrough 4294967296 1141486678704119 :=
  single_window_step p37 ⟨570741191868411,by decide⟩ (by decide) prev
private def data38 : List (ℕ × ℕ) := [(17009469,5),(17009532,7),(17009595,7),(17009608,3),(17009659,3),(17009703,5),(17009758,3),(17009793,5),(17009842,3),(17009883,5)]
private theorem part38 (prev : WindowThrough 4294967296 1141486678704119) : WindowThrough 4294967296 1141518219870209 :=
  gridWindow_sound (e:=25) data38 1141486678704119 prev (by decide +kernel)
private theorem p39 : Nat.Prime 1141518219870191 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 114151821987019]},.lucas {root := 11, primeFactors := [2, 3, 1013, 18781148731]},.lucas {root := 31, primeFactors := [2, 3, 5, 73, 97, 88411]},.lucas {root := 2, primeFactors := [2, 3, 5, 7, 421]}])
private theorem part39 (prev : WindowThrough 4294967296 1141518219870209) : WindowThrough 4294967296 1141522514837487 :=
  single_window_step p39 ⟨570759109935095,by decide⟩ (by decide) prev
private def data40 : List (ℕ × ℕ) := [(17009992,3),(17010052,3),(17010114,5),(17010177,11),(17010240,11),(17010283,3),(17010343,3),(17010402,7),(17010454,3)]
private theorem part40 (prev : WindowThrough 4294967296 1141522514837487) : WindowThrough 4294967296 1141556539031553 :=
  gridWindow_sound (e:=25) data40 1141522514837487 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1141556539031437 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 11, 17, 417959, 1217141]},.lucas {root := 11, primeFactors := [2, 53, 3943]},.lucas {root := 3, primeFactors := [2, 3, 73]},.lucas {root := 2, primeFactors := [2, 5, 19, 3203]},.lucas {root := 2, primeFactors := [2, 1601]},.lucas {root := 3, primeFactors := [2, 5]}])
private theorem part41 (prev : WindowThrough 4294967296 1141556539031553) : WindowThrough 4294967296 1141560833998733 :=
  single_window_step p41 ⟨570778269515718,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(17010573,5),(17010619,3),(17010682,3),(17010745,3),(17010805,3),(17010837,7),(17010897,7),(17010960,7),(17011012,3),(17011024,3),(17011078,3)]
private theorem part42 (prev : WindowThrough 4294967296 1141560833998733) : WindowThrough 4294967296 1141598414962689 :=
  gridWindow_sound (e:=25) data42 1141560833998733 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1141598414962679 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 1747, 326731086137]},.lucas {root := 2, primeFactors := [2, 3, 97]},.lucas {root := 5, primeFactors := [2, 7, 13, 31, 43, 336689]},.lucas {root := 3, primeFactors := [2, 11, 1913]},.lucas {root := 3, primeFactors := [2, 239]}])
private theorem part43 (prev : WindowThrough 4294967296 1141598414962689) : WindowThrough 4294967296 1141602709929975 :=
  single_window_step p43 ⟨570799207481339,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(17011197,11),(17011219,3),(17011278,5),(17011324,3),(17011378,3),(17011402,3),(17011459,3),(17011507,3),(17011554,5),(17011617,19),(17011672,3),(17011722,11),(17011780,3),(17011840,3),(17011882,3),(17011945,3),(17012008,3),(17012058,5),(17012110,3),(17012158,3),(17012220,7),(17012277,13),(17012334,5),(17012383,3),(17012442,13),(17012475,7),(17012514,5),(17012572,3),(17012610,19),(17012653,3),(17012692,3),(17012734,3)]
private theorem part44 (prev : WindowThrough 4294967296 1141602709929975) : WindowThrough 4294967296 1141709547241473 :=
  gridWindow_sound (e:=25) data44 1141602709929975 prev (by decide +kernel)
private theorem p45 : Nat.Prime 1141709547241349 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 499, 33646986539]},.lucas {root := 2, primeFactors := [2, 11, 79, 19359601]},.lucas {root := 33, primeFactors := [2, 3, 5, 13, 17, 73]}])
private theorem part45 (prev : WindowThrough 4294967296 1141709547241473) : WindowThrough 4294967296 1141713842208645 :=
  single_window_step p45 ⟨570854773620674,by decide⟩ (by decide) prev
private def data46 : List (ℕ × ℕ) := [(17012838,5),(17012899,3),(17012943,5),(17012988,5),(17013045,11)]
private theorem part46 (prev : WindowThrough 4294967296 1141713842208645) : WindowThrough 4294967296 1141730418098177 :=
  gridWindow_sound (e:=25) data46 1141713842208645 prev (by decide +kernel)
private theorem p47 : Nat.Prime 1141730418098119 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 71, 2680118352343]},.lucas {root := 3, primeFactors := [2, 3, 17, 8758556707]},.lucas {root := 2, primeFactors := [2, 3, 17, 4363, 19681]},.lucas {root := 2, primeFactors := [2, 3, 727]},.lucas {root := 11, primeFactors := [2, 3, 5, 41]}])
private theorem part47 (prev : WindowThrough 4294967296 1141730418098177) : WindowThrough 4294967296 1141734713065415 :=
  single_window_step p47 ⟨570865209049059,by decide⟩ (by decide) prev
private def data48 : List (ℕ × ℕ) := [(17013144,5),(17013199,3),(17013258,5),(17013312,7),(17013348,5),(17013399,5),(17013460,3),(17013510,7),(17013565,3),(17013595,3)]
private theorem part48 (prev : WindowThrough 4294967296 1141734713065415) : WindowThrough 4294967296 1141767327973377 :=
  gridWindow_sound (e:=25) data48 1141734713065415 prev (by decide +kernel)
private theorem p49 : Nat.Prime 1141767327973373 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 229, 546947, 2278961]},.lucas {root := 2, primeFactors := [2, 273473]},.lucas {root := 3, primeFactors := [2, 4273]},.lucas {root := 5, primeFactors := [2, 3, 89]},.lucas {root := 3, primeFactors := [2, 5, 61, 467]}])
private theorem part49 (prev : WindowThrough 4294967296 1141767327973377) : WindowThrough 4294967296 1141771622940669 :=
  single_window_step p49 ⟨570883663986686,by decide⟩ (by decide) prev
private def data50 : List (ℕ × ℕ) := [(17013700,3),(17013732,7),(17013775,3),(17013835,3),(17013898,3),(17013940,3),(17013982,3),(17014042,3),(17014098,5),(17014159,3),(17014222,3),(17014264,3),(17014320,7),(17014374,5),(17014414,3),(17014449,5),(17014504,3),(17014525,3)]
private theorem part50 (prev : WindowThrough 4294967296 1141771622940669) : WindowThrough 4294967296 1141829739216897 :=
  gridWindow_sound (e:=25) data50 1141771622940669 prev (by decide +kernel)
private theorem p51 : Nat.Prime 1141829739216857 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 881, 65147, 2486801]},.lucas {root := 2, primeFactors := [2, 32573]},.lucas {root := 2, primeFactors := [2, 17, 479]},.lucas {root := 3, primeFactors := [2, 5, 6217]},.lucas {root := 5, primeFactors := [2, 3, 7, 37]}])
private theorem part51 (prev : WindowThrough 4294967296 1141829739216897) : WindowThrough 4294967296 1141834034184153 :=
  single_window_step p51 ⟨570914869608428,by decide⟩ (by decide) prev
private def data52 : List (ℕ × ℕ) := [(17014645,3),(17014705,3),(17014759,3),(17014822,3),(17014875,7),(17014935,11),(17014987,3),(17015043,5),(17015104,3),(17015154,5),(17015200,3),(17015238,5)]
private theorem part52 (prev : WindowThrough 4294967296 1141834034184153) : WindowThrough 4294967296 1141877587836929 :=
  gridWindow_sound (e:=25) data52 1141834034184153 prev (by decide +kernel)
private theorem p53 : Nat.Prime 1141877587836919 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 61, 157999, 19746227]},.lucas {root := 3, primeFactors := [2, 3, 17, 1549]},.lucas {root := 2, primeFactors := [2, 3, 43]},.lucas {root := 2, primeFactors := [2, 9873113]},.lucas {root := 3, primeFactors := [2, 211, 5849]},.lucas {root := 3, primeFactors := [2, 17, 43]}])
private theorem part53 (prev : WindowThrough 4294967296 1141877587836929) : WindowThrough 4294967296 1141881882804215 :=
  single_window_step p53 ⟨570938793918459,by decide⟩ (by decide) prev
private def data54 : List (ℕ × ℕ) := [(17015322,11),(17015379,5),(17015442,7),(17015505,7),(17015553,5),(17015613,5),(17015670,11)]
private theorem part54 (prev : WindowThrough 4294967296 1141881882804215) : WindowThrough 4294967296 1141906578866177 :=
  gridWindow_sound (e:=25) data54 1141881882804215 prev (by decide +kernel)
private theorem p55 : Nat.Prime 1141906578866017 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 332513, 35772617]},.lucas {root := 3, primeFactors := [2, 10391]},.lucas {root := 19, primeFactors := [2, 5, 1039]},.lucas {root := 3, primeFactors := [2, 3, 173]},.lucas {root := 3, primeFactors := [2, 11, 406507]},.lucas {root := 3, primeFactors := [2, 3, 67751]},.lucas {root := 13, primeFactors := [2, 5, 271]}])
private theorem part55 (prev : WindowThrough 4294967296 1141906578866177) : WindowThrough 4294967296 1141910873833313 :=
  single_window_step p55 ⟨570953289433008,by decide⟩ (by decide) prev
private def data56 : List (ℕ × ℕ) := [(17015788,3),(17015839,3),(17015902,3),(17015944,3),(17015998,3),(17016057,11),(17016087,7)]
private theorem part56 (prev : WindowThrough 4294967296 1141910873833313) : WindowThrough 4294967296 1141934563262465 :=
  gridWindow_sound (e:=25) data56 1141910873833313 prev (by decide +kernel)
private theorem p57 : Nat.Prime 1141934563262461 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 11, 17, 101776699043]},.lucas {root := 2, primeFactors := [2, 50888349521]},.lucas {root := 3, primeFactors := [2, 5, 97, 6557777]},.lucas {root := 3, primeFactors := [2, 409861]},.lucas {root := 14, primeFactors := [2, 3, 5, 11, 23]}])
private theorem part57 (prev : WindowThrough 4294967296 1141934563262465) : WindowThrough 4294967296 1141938858229757 :=
  single_window_step p57 ⟨570967281631230,by decide⟩ (by decide) prev
private def data58 : List (ℕ × ℕ) := [(17016195,13)]
private theorem part58 (prev : WindowThrough 4294967296 1141938858229757) : WindowThrough 4294967296 1141941811019777 :=
  gridWindow_sound (e:=25) data58 1141938858229757 prev (by decide +kernel)
private theorem p59 : Nat.Prime 1141941811019767 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 18959, 10038695879]},.lucas {root := 13, primeFactors := [2, 9479]},.lucas {root := 7, primeFactors := [2, 7, 677]},.lucas {root := 7, primeFactors := [2, 47, 106794637]},.lucas {root := 2, primeFactors := [2, 3, 13, 684581]},.lucas {root := 2, primeFactors := [2, 5, 13, 2633]},.lucas {root := 3, primeFactors := [2, 7, 47]}])
private theorem part59 (prev : WindowThrough 4294967296 1141941811019777) : WindowThrough 4294967296 1141946105987063 :=
  single_window_step p59 ⟨570970905509883,by decide⟩ (by decide) prev
private def data60 : List (ℕ × ℕ) := [(17016304,3)]
private theorem part60 (prev : WindowThrough 4294967296 1141946105987063) : WindowThrough 4294967296 1141949125885953 :=
  gridWindow_sound (e:=25) data60 1141946105987063 prev (by decide +kernel)
private theorem p61 : Nat.Prime 1141949125885901 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 11419491258859]},.lucas {root := 3, primeFactors := [2, 3, 1903248543143]},.lucas {root := 5, primeFactors := [2, 563, 5743, 294319]},.lucas {root := 10, primeFactors := [2, 3, 11, 29]},.lucas {root := 3, primeFactors := [2, 3, 83, 197]}])
private theorem part61 (prev : WindowThrough 4294967296 1141949125885953) : WindowThrough 4294967296 1141953420853197 :=
  single_window_step p61 ⟨570974562942950,by decide⟩ (by decide) prev
private def data62 : List (ℕ × ℕ) := [(17016414,5),(17016474,5),(17016523,3),(17016582,13),(17016633,5),(17016685,3),(17016733,3),(17016789,5),(17016849,5),(17016909,5),(17016930,13)]
private theorem part62 (prev : WindowThrough 4294967296 1141953420853197) : WindowThrough 4294967296 1141991136034817 :=
  gridWindow_sound (e:=25) data62 1141953420853197 prev (by decide +kernel)
private theorem p63 : Nat.Prime 1141991136034781 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 14779, 19009, 203249]},.lucas {root := 3, primeFactors := [2, 3, 821]},.lucas {root := 23, primeFactors := [2, 3, 11]},.lucas {root := 3, primeFactors := [2, 12703]},.lucas {root := 3, primeFactors := [2, 3, 29, 73]}])
private theorem part63 (prev : WindowThrough 4294967296 1141991136034817) : WindowThrough 4294967296 1141995431002077 :=
  single_window_step p63 ⟨570995568017390,by decide⟩ (by decide) prev
private def data64 : List (ℕ × ℕ) := [(17017057,3),(17017113,5),(17017165,3),(17017213,3),(17017275,19),(17017329,5),(17017360,3),(17017423,3),(17017482,13),(17017543,3),(17017587,17),(17017638,5),(17017690,3),(17017737,13),(17017795,3),(17017843,3),(17017902,13)]
private theorem part64 (prev : WindowThrough 4294967296 1141995431002077) : WindowThrough 4294967296 1142056365850625 :=
  gridWindow_sound (e:=25) data64 1141995431002077 prev (by decide +kernel)
private theorem p65 : Nat.Prime 1142056365850607 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 4481, 30047, 4241129]},.lucas {root := 3, primeFactors := [2, 5, 7]},.lucas {root := 5, primeFactors := [2, 83, 181]},.lucas {root := 3, primeFactors := [2, 103, 5147]},.lucas {root := 2, primeFactors := [2, 31, 83]}])
private theorem part65 (prev : WindowThrough 4294967296 1142056365850625) : WindowThrough 4294967296 1142060660817903 :=
  single_window_step p65 ⟨571028182925303,by decide⟩ (by decide) prev
private def data66 : List (ℕ × ℕ) := [(17018028,5),(17018059,3)]
private theorem part66 (prev : WindowThrough 4294967296 1142060660817903) : WindowThrough 4294967296 1142066901942273 :=
  gridWindow_sound (e:=25) data66 1142060660817903 prev (by decide +kernel)
private theorem p67 : Nat.Prime 1142066901942233 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 7, 20394051820397]},.lucas {root := 2, primeFactors := [2, 5098512955099]},.lucas {root := 2, primeFactors := [2, 3, 4049, 209867167]},.lucas {root := 3, primeFactors := [2, 11, 23]},.lucas {root := 3, primeFactors := [2, 3, 3886429]},.lucas {root := 10, primeFactors := [2, 3, 7, 13, 3559]},.lucas {root := 3, primeFactors := [2, 3, 593]}])
private theorem part67 (prev : WindowThrough 4294967296 1142066901942273) : WindowThrough 4294967296 1142071196909529 :=
  single_window_step p67 ⟨571033450971116,by decide⟩ (by decide) prev
private def data68 : List (ℕ × ℕ) := [(17018175,13),(17018187,7),(17018242,3),(17018295,11),(17018325,11),(17018379,5),(17018437,3),(17018497,3),(17018560,3),(17018593,3)]
private theorem part68 (prev : WindowThrough 4294967296 1142071196909529) : WindowThrough 4294967296 1142102738075649 :=
  gridWindow_sound (e:=25) data68 1142071196909529 prev (by decide +kernel)
private theorem p69 : Nat.Prime 1142102738075603 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 257, 2221989762793]},.lucas {root := 5, primeFactors := [2, 3, 29, 151, 21142477]},.lucas {root := 2, primeFactors := [2, 3, 307, 1913]},.lucas {root := 3, primeFactors := [2, 239]}])
private theorem part69 (prev : WindowThrough 4294967296 1142102738075649) : WindowThrough 4294967296 1142107033042899 :=
  single_window_step p69 ⟨571051369037801,by decide⟩ (by decide) prev
private def data70 : List (ℕ × ℕ) := [(17018683,3),(17018743,3),(17018803,3),(17018859,5)]
private theorem part70 (prev : WindowThrough 4294967296 1142107033042899) : WindowThrough 4294967296 1142120589033473 :=
  gridWindow_sound (e:=25) data70 1142107033042899 prev (by decide +kernel)
private theorem p71 : Nat.Prime 1142120589033439 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 7, 73, 157, 167, 10739]},.lucas {root := 6, primeFactors := [2, 7, 13, 59]}])
private theorem part71 (prev : WindowThrough 4294967296 1142120589033473) : WindowThrough 4294967296 1142124884000735 :=
  single_window_step p71 ⟨571060294516719,by decide⟩ (by decide) prev
private def data72 : List (ℕ × ℕ) := [(17018983,3),(17018995,3)]
private theorem part72 (prev : WindowThrough 4294967296 1142124884000735) : WindowThrough 4294967296 1142129715838977 :=
  gridWindow_sound (e:=25) data72 1142124884000735 prev (by decide +kernel)
private theorem p73 : Nat.Prime 1142129715838961 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 5, 313, 2357, 19351807]},.lucas {root := 2, primeFactors := [2, 19, 31]},.lucas {root := 3, primeFactors := [2, 3, 43, 107, 701]}])
private theorem part73 (prev : WindowThrough 4294967296 1142129715838977) : WindowThrough 4294967296 1142134010806257 :=
  single_window_step p73 ⟨571064857919480,by decide⟩ (by decide) prev
private def data74 : List (ℕ × ℕ) := [(17019099,5),(17019153,5)]
private theorem part74 (prev : WindowThrough 4294967296 1142134010806257) : WindowThrough 4294967296 1142140319039489 :=
  gridWindow_sound (e:=25) data74 1142134010806257 prev (by decide +kernel)
private theorem p75 : Nat.Prime 1142140319039483 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 4729, 17251311347]},.lucas {root := 17, primeFactors := [2, 3, 197]},.lucas {root := 2, primeFactors := [2, 37, 233125829]},.lucas {root := 2, primeFactors := [2, 13, 17, 31, 47, 181]}])
private theorem part75 (prev : WindowThrough 4294967296 1142140319039489) : WindowThrough 4294967296 1142144614006779 :=
  single_window_step p75 ⟨571070159519741,by decide⟩ (by decide) prev
private def data76 : List (ℕ × ℕ) := [(17019270,13),(17019303,5),(17019337,3),(17019394,3),(17019424,3),(17019475,3),(17019529,3),(17019592,3),(17019648,5),(17019709,3),(17019768,5),(17019823,3),(17019874,3),(17019933,5),(17019978,5),(17020039,3),(17020087,3),(17020140,7),(17020168,3),(17020230,7),(17020293,5)]
private theorem part76 (prev : WindowThrough 4294967296 1142144614006779) : WindowThrough 4294967296 1142216823144449 :=
  gridWindow_sound (e:=25) data76 1142144614006779 prev (by decide +kernel)
private theorem p77 : Nat.Prime 1142216823144409 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 11, 106261, 40716527]},.lucas {root := 2, primeFactors := [2, 3, 5, 7, 11, 23]},.lucas {root := 5, primeFactors := [2, 41, 97, 5119]},.lucas {root := 3, primeFactors := [2, 3, 853]}])
private theorem part77 (prev : WindowThrough 4294967296 1142216823144449) : WindowThrough 4294967296 1142221118111705 :=
  single_window_step p77 ⟨571108411572204,by decide⟩ (by decide) prev
private def data78 : List (ℕ × ℕ) := [(17020413,5),(17020465,3),(17020492,3),(17020549,3),(17020599,5),(17020632,11),(17020692,7),(17020719,5),(17020770,7),(17020833,5),(17020888,3),(17020935,7),(17020992,13),(17021014,3),(17021064,5),(17021119,3),(17021182,3),(17021242,3),(17021302,3),(17021337,7),(17021379,5),(17021427,7),(17021473,3),(17021518,3),(17021542,3),(17021602,3),(17021652,7),(17021715,7),(17021775,7),(17021830,3),(17021889,5),(17021938,3),(17021983,3),(17022037,3),(17022100,3),(17022162,7),(17022210,13),(17022267,7),(17022327,11),(17022348,5),(17022408,5),(17022468,5),(17022525,11),(17022582,7),(17022630,13),(17022685,3),(17022727,3),(17022769,3),(17022832,3),(17022895,3),(17022942,11),(17023003,3),(17023047,11),(17023098,5),(17023140,7),(17023198,3),(17023255,3)]
private theorem part78 (prev : WindowThrough 4294967296 1142221118111705) : WindowThrough 4294967296 1142415599599617 :=
  gridWindow_sound (e:=25) data78 1142221118111705 prev (by decide +kernel)
private theorem p79 : Nat.Prime 1142415599599613 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 37, 207721, 2858503]},.lucas {root := 7, primeFactors := [2, 3, 5, 577]},.lucas {root := 3, primeFactors := [2, 3, 53, 89, 101]}])
private theorem part79 (prev : WindowThrough 4294967296 1142415599599617) : WindowThrough 4294967296 1142419894566909 :=
  single_window_step p79 ⟨571207799799806,by decide⟩ (by decide) prev
private def data80 : List (ℕ × ℕ) := [(17023378,3),(17023435,3),(17023482,11),(17023537,3),(17023597,3),(17023630,3),(17023687,3),(17023729,3)]
private theorem part80 (prev : WindowThrough 4294967296 1142419894566909) : WindowThrough 4294967296 1142447409201153 :=
  gridWindow_sound (e:=25) data80 1142419894566909 prev (by decide +kernel)
private theorem p81 : Nat.Prime 1142447409201103 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 167, 463, 4493, 548089]},.lucas {root := 2, primeFactors := [2, 1123]},.lucas {root := 2, primeFactors := [2, 3, 11, 17]},.lucas {root := 7, primeFactors := [2, 3, 41, 557]}])
private theorem part81 (prev : WindowThrough 4294967296 1142447409201153) : WindowThrough 4294967296 1142451704168399 :=
  single_window_step p81 ⟨571223704600551,by decide⟩ (by decide) prev
private def data82 : List (ℕ × ℕ) := [(17023852,3),(17023915,3)]
private theorem part82 (prev : WindowThrough 4294967296 1142451704168399) : WindowThrough 4294967296 1142459891449857 :=
  gridWindow_sound (e:=25) data82 1142451704168399 prev (by decide +kernel)
private theorem p83 : Nat.Prime 1142459891449843 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 27201425986901]},.lucas {root := 2, primeFactors := [2, 5, 11, 24728569079]},.lucas {root := 7, primeFactors := [2, 94291, 131129]},.lucas {root := 2, primeFactors := [2, 3, 5, 7, 449]},.lucas {root := 3, primeFactors := [2, 37, 443]}])
private theorem part83 (prev : WindowThrough 4294967296 1142459891449857) : WindowThrough 4294967296 1142464186417139 :=
  single_window_step p83 ⟨571229945724921,by decide⟩ (by decide) prev
private def data84 : List (ℕ × ℕ) := [(17024032,3),(17024085,7),(17024133,5),(17024190,7),(17024224,3),(17024275,3),(17024338,3),(17024389,3),(17024434,3),(17024494,3),(17024554,3),(17024605,3),(17024665,3),(17024700,17),(17024760,7),(17024809,3),(17024847,13),(17024890,3),(17024935,3),(17024988,5),(17025040,3),(17025088,3),(17025144,5),(17025207,7),(17025255,11),(17025318,5),(17025379,3),(17025435,13),(17025495,7),(17025540,19),(17025595,3)]
private theorem part84 (prev : WindowThrough 4294967296 1142464186417139) : WindowThrough 4294967296 1142572634341377 :=
  gridWindow_sound (e:=25) data84 1142464186417139 prev (by decide +kernel)
private theorem p85 : Nat.Prime 1142572634341343 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 29, 79, 144073, 1730797]},.lucas {root := 5, primeFactors := [2, 3, 23, 29]},.lucas {root := 5, primeFactors := [2, 3, 23, 6271]},.lucas {root := 11, primeFactors := [2, 3, 5, 11, 19]}])
private theorem part85 (prev : WindowThrough 4294967296 1142572634341377) : WindowThrough 4294967296 1142576929308639 :=
  single_window_step p85 ⟨571286317170671,by decide⟩ (by decide) prev
private def data86 : List (ℕ × ℕ) := [(17025688,3),(17025735,11),(17025798,5),(17025849,5),(17025907,3),(17025943,3),(17026003,3),(17026032,11),(17026089,5),(17026137,13),(17026200,13),(17026260,23),(17026309,3),(17026368,5),(17026423,3),(17026468,3),(17026530,7),(17026552,3)]
private theorem part86 (prev : WindowThrough 4294967296 1142576929308639) : WindowThrough 4294967296 1142636857524225 :=
  gridWindow_sound (e:=25) data86 1142576929308639 prev (by decide +kernel)
private theorem p87 : Nat.Prime 1142636857524209 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 37, 103, 51071, 366923]},.lucas {root := 11, primeFactors := [2, 5, 5107]},.lucas {root := 2, primeFactors := [2, 3, 23, 37]},.lucas {root := 2, primeFactors := [2, 183461]},.lucas {root := 7, primeFactors := [2, 5, 9173]},.lucas {root := 2, primeFactors := [2, 2293]},.lucas {root := 2, primeFactors := [2, 3, 191]}])
private theorem part87 (prev : WindowThrough 4294967296 1142636857524225) : WindowThrough 4294967296 1142641152491505 :=
  single_window_step p87 ⟨571318428762104,by decide⟩ (by decide) prev
private def data88 : List (ℕ × ℕ) := [(17026669,3),(17026722,13),(17026750,3)]
private theorem part88 (prev : WindowThrough 4294967296 1142641152491505) : WindowThrough 4294967296 1142650145079297 :=
  gridWindow_sound (e:=25) data88 1142641152491505 prev (by decide +kernel)
private theorem p89 : Nat.Prime 1142650145079253 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 251, 911, 46269779]},.lucas {root := 2, primeFactors := [2, 23134889]},.lucas {root := 3, primeFactors := [2, 7, 97, 4259]},.lucas {root := 2, primeFactors := [2, 2129]},.lucas {root := 3, primeFactors := [2, 7, 19]}])
private theorem part89 (prev : WindowThrough 4294967296 1142650145079297) : WindowThrough 4294967296 1142654440046549 :=
  single_window_step p89 ⟨571325072539626,by decide⟩ (by decide) prev
private def data90 : List (ℕ × ℕ) := [(17026867,3),(17026929,5),(17026984,3),(17027035,3),(17027089,3),(17027142,17),(17027185,3),(17027245,3),(17027304,5),(17027353,3),(17027415,17),(17027472,19),(17027515,3),(17027565,11),(17027628,5),(17027683,3),(17027730,11),(17027787,13),(17027805,7),(17027854,3),(17027908,3),(17027970,7),(17028033,5),(17028045,11)]
private theorem part90 (prev : WindowThrough 4294967296 1142654440046549) : WindowThrough 4294967296 1142737051058177 :=
  gridWindow_sound (e:=25) data90 1142654440046549 prev (by decide +kernel)
private theorem p91 : Nat.Prime 1142737051058171 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 5, 1109, 43331, 2378023]},.lucas {root := 2, primeFactors := [2, 277]},.lucas {root := 2, primeFactors := [2, 5, 7, 619]},.lucas {root := 5, primeFactors := [2, 3, 307, 1291]},.lucas {root := 2, primeFactors := [2, 3, 5, 43]}])
private theorem part91 (prev : WindowThrough 4294967296 1142737051058177) : WindowThrough 4294967296 1142741346025467 :=
  single_window_step p91 ⟨571368525529085,by decide⟩ (by decide) prev
private def data92 : List (ℕ × ℕ) := [(17028172,3)]
private theorem part92 (prev : WindowThrough 4294967296 1142741346025467) : WindowThrough 4294967296 1142745573883905 :=
  gridWindow_sound (e:=25) data92 1142741346025467 prev (by decide +kernel)
private theorem p93 : Nat.Prime 1142745573883853 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 1753, 162969990571]},.lucas {root := 7, primeFactors := [2, 3, 73]},.lucas {root := 12, primeFactors := [2, 3, 5, 31, 59, 990037]},.lucas {root := 2, primeFactors := [2, 3, 89, 103]}])
private theorem part93 (prev : WindowThrough 4294967296 1142745573883905) : WindowThrough 4294967296 1142749868851149 :=
  single_window_step p93 ⟨571372786941926,by decide⟩ (by decide) prev
private def data94 : List (ℕ × ℕ) := [(17028298,3),(17028348,5),(17028409,3),(17028465,11),(17028528,5),(17028568,3),(17028627,13),(17028679,3),(17028739,3),(17028777,7),(17028832,3),(17028850,3),(17028900,13),(17028943,3),(17028993,5),(17029053,5),(17029104,5),(17029162,3),(17029224,5),(17029285,3),(17029345,3),(17029390,3),(17029453,3),(17029495,3),(17029540,3),(17029599,5),(17029627,3),(17029677,11),(17029698,5)]
private theorem part94 (prev : WindowThrough 4294967296 1142749868851149) : WindowThrough 4294967296 1142847982010369 :=
  gridWindow_sound (e:=25) data94 1142749868851149 prev (by decide +kernel)
private theorem p95 : Nat.Prime 1142847982010347 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 23, 89, 733, 1151, 110291]},.lucas {root := 17, primeFactors := [2, 5, 23]},.lucas {root := 2, primeFactors := [2, 5, 41, 269]}])
private theorem part95 (prev : WindowThrough 4294967296 1142847982010369) : WindowThrough 4294967296 1142852276977643 :=
  single_window_step p95 ⟨571423991005173,by decide⟩ (by decide) prev
private def data96 : List (ℕ × ℕ) := [(17029819,3),(17029879,3)]
private theorem part96 (prev : WindowThrough 4294967296 1142852276977643) : WindowThrough 4294967296 1142860128714753 :=
  gridWindow_sound (e:=25) data96 1142852276977643 prev (by decide +kernel)
private theorem p97 : Nat.Prime 1142860128714697 := by primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2, 3, 7, 53117, 128070841]},.lucas {root := 2, primeFactors := [2, 7, 271]},.lucas {root := 21, primeFactors := [2, 3, 5, 131, 8147]},.lucas {root := 2, primeFactors := [2, 4073]},.lucas {root := 3, primeFactors := [2, 509]}])
private theorem part97 (prev : WindowThrough 4294967296 1142860128714753) : WindowThrough 4294967296 1142864423681993 :=
  single_window_step p97 ⟨571430064357348,by decide⟩ (by decide) prev
private def data98 : List (ℕ × ℕ) := [(17030005,3),(17030062,3),(17030124,5),(17030182,3),(17030244,5),(17030280,7),(17030320,3),(17030379,5),(17030433,5),(17030493,5),(17030532,7)]
private theorem part98 (prev : WindowThrough 4294967296 1142864423681993) : WindowThrough 4294967296 1142903950802945 :=
  gridWindow_sound (e:=25) data98 1142864423681993 prev (by decide +kernel)
private theorem p99 : Nat.Prime 1142903950802921 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 5, 212117, 134702069]},.lucas {root := 3, primeFactors := [2, 19, 2791]},.lucas {root := 6, primeFactors := [2, 3, 5, 31]},.lucas {root := 2, primeFactors := [2, 31, 1086307]},.lucas {root := 2, primeFactors := [2, 3, 13, 19, 733]}])
private theorem part99 (prev : WindowThrough 4294967296 1142903950802945) : WindowThrough 4294967296 1142908245770217 :=
  single_window_step p99 ⟨571451975401460,by decide⟩ (by decide) prev
private def data100 : List (ℕ × ℕ) := [(17030658,5),(17030715,23),(17030730,7)]
private theorem part100 (prev : WindowThrough 4294967296 1142908245770217) : WindowThrough 4294967296 1142917238358017 :=
  gridWindow_sound (e:=25) data100 1142908245770217 prev (by decide +kernel)
private theorem p101 : Nat.Prime 1142917238357963 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 23251, 77023, 319097]},.lucas {root := 2, primeFactors := [2, 3, 5, 31]},.lucas {root := 3, primeFactors := [2, 3, 11, 389]},.lucas {root := 3, primeFactors := [2, 39887]},.lucas {root := 7, primeFactors := [2, 7, 11, 37]}])
private theorem part101 (prev : WindowThrough 4294967296 1142917238358017) : WindowThrough 4294967296 1142921533325259 :=
  single_window_step p101 ⟨571458619178981,by decide⟩ (by decide) prev
private def data102 : List (ℕ × ℕ) := [(17030818,3),(17030868,5),(17030929,3),(17030985,13),(17031045,7),(17031099,5),(17031154,3),(17031213,5),(17031253,3),(17031315,17),(17031378,5)]
private theorem part102 (prev : WindowThrough 4294967296 1142921533325259) : WindowThrough 4294967296 1142960724901889 :=
  gridWindow_sound (e:=25) data102 1142921533325259 prev (by decide +kernel)
private theorem p103 : Nat.Prime 1142960724901871 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 5, 7, 4013, 15913, 36527]},.lucas {root := 2, primeFactors := [2, 17, 59]},.lucas {root := 5, primeFactors := [2, 3, 13, 17]},.lucas {root := 5, primeFactors := [2, 7, 2609]},.lucas {root := 3, primeFactors := [2, 163]}])
private theorem part103 (prev : WindowThrough 4294967296 1142960724901889) : WindowThrough 4294967296 1142965019869167 :=
  single_window_step p103 ⟨571480362450935,by decide⟩ (by decide) prev
private def data104 : List (ℕ × ℕ) := [(17031490,3),(17031553,3),(17031613,3),(17031673,3),(17031718,3),(17031748,3),(17031798,5),(17031858,5),(17031910,3),(17031969,5),(17032017,11),(17032060,3),(17032110,7),(17032162,3),(17032225,3),(17032288,3),(17032323,5),(17032360,3),(17032402,3),(17032462,3),(17032513,3),(17032575,13),(17032638,5),(17032674,5),(17032710,11),(17032773,5),(17032834,3),(17032873,3),(17032927,3),(17032987,3),(17033025,13),(17033083,3),(17033142,11),(17033200,3)]
private theorem part104 (prev : WindowThrough 4294967296 1142965019869167) : WindowThrough 4294967296 1143082997252097 :=
  gridWindow_sound (e:=25) data104 1142965019869167 prev (by decide +kernel)
private theorem p105 : Nat.Prime 1143082997252089 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 31, 53173, 28894399]},.lucas {root := 18, primeFactors := [2, 3, 7, 211]},.lucas {root := 3, primeFactors := [2, 3, 13, 370441]},.lucas {root := 26, primeFactors := [2, 3, 5, 7]}])
private theorem part105 (prev : WindowThrough 4294967296 1143082997252097) : WindowThrough 4294967296 1143087292219385 :=
  single_window_step p105 ⟨571541498626044,by decide⟩ (by decide) prev
private def data106 : List (ℕ × ℕ) := [(17033325,7),(17033379,5),(17033439,5),(17033479,3),(17033535,7),(17033598,5),(17033652,17),(17033703,5),(17033757,19),(17033815,3),(17033859,5),(17033884,3),(17033947,3),(17034010,3),(17034028,3),(17034087,13),(17034097,3),(17034159,5),(17034192,23),(17034250,3),(17034312,7),(17034369,5)]
private theorem part106 (prev : WindowThrough 4294967296 1143087292219385) : WindowThrough 4294967296 1143161447514113 :=
  gridWindow_sound (e:=25) data106 1143087292219385 prev (by decide +kernel)
private theorem p107 : Nat.Prime 1143161447514071 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 5, 131581, 868789147]},.lucas {root := 6, primeFactors := [2, 3, 5, 17, 43]},.lucas {root := 3, primeFactors := [2, 3, 7499, 19309]},.lucas {root := 2, primeFactors := [2, 23, 163]},.lucas {root := 6, primeFactors := [2, 3, 1609]},.lucas {root := 7, primeFactors := [2, 3, 67]}])
private theorem part107 (prev : WindowThrough 4294967296 1143161447514113) : WindowThrough 4294967296 1143165742481367 :=
  single_window_step p107 ⟨571580723757035,by decide⟩ (by decide) prev
private def data108 : List (ℕ × ℕ) := [(17034495,11),(17034552,7),(17034609,5),(17034640,3),(17034690,7),(17034742,3),(17034805,3),(17034850,3),(17034910,3),(17034970,3),(17035027,3),(17035080,13),(17035122,11),(17035159,3),(17035218,5),(17035272,11),(17035327,3),(17035389,5),(17035447,3),(17035503,5),(17035560,7),(17035623,5),(17035659,5),(17035714,3),(17035768,3),(17035830,17),(17035890,7),(17035923,5),(17035980,7),(17036023,3),(17036085,7),(17036142,7),(17036187,11),(17036247,7),(17036302,3),(17036359,3),(17036415,7),(17036449,3),(17036505,7),(17036550,11),(17036595,17),(17036649,5),(17036712,17),(17036728,3),(17036779,3),(17036835,7),(17036898,5),(17036944,3),(17036989,3),(17037052,3),(17037100,3),(17037162,19),(17037187,3),(17037240,7),(17037280,3),(17037343,3),(17037390,17),(17037453,5),(17037505,3),(17037552,17),(17037600,11),(17037643,3),(17037694,3),(17037745,3)]
private theorem part108 (prev : WindowThrough 4294967296 1143165742481367) : WindowThrough 4294967296 1143388007038977 :=
  gridWindow_sound (e:=25) data108 1143165742481367 prev (by decide +kernel)
private def data109 : List (ℕ × ℕ) := [(17037787,3),(17037838,3),(17037898,3),(17037915,13)]
private theorem part109 (prev : WindowThrough 4294967296 1143388007038977) : WindowThrough 4294967296 1143399415545857 :=
  gridWindow_sound (e:=25) data109 1143388007038977 prev (by decide +kernel)
private theorem p110 : Nat.Prime 1143399415545847 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 127, 2741, 60826307]},.lucas {root := 2, primeFactors := [2, 5, 137]},.lucas {root := 2, primeFactors := [2, 17, 23, 77783]},.lucas {root := 5, primeFactors := [2, 38891]},.lucas {root := 2, primeFactors := [2, 5, 3889]},.lucas {root := 11, primeFactors := [2, 3]}])
private theorem part110 (prev : WindowThrough 4294967296 1143399415545857) : WindowThrough 4294967296 1143403710513143 :=
  single_window_step p110 ⟨571699707772923,by decide⟩ (by decide) prev
private def data111 : List (ℕ × ℕ) := [(17038030,3),(17038092,7),(17038155,7),(17038207,3),(17038267,3),(17038312,3),(17038374,5),(17038419,5),(17038464,5),(17038513,3),(17038564,3),(17038615,3),(17038633,3),(17038692,13),(17038729,3),(17038788,5),(17038839,5),(17038890,7),(17038944,5),(17038989,5),(17039043,5),(17039095,3),(17039158,3),(17039187,7),(17039245,3),(17039290,3),(17039310,7),(17039365,3),(17039407,3),(17039470,3),(17039518,3),(17039553,5),(17039602,3),(17039647,3),(17039697,7),(17039752,3),(17039802,7),(17039863,3),(17039892,11),(17039947,3),(17040004,3),(17040054,5),(17040109,3),(17040144,5)]
private theorem part111 (prev : WindowThrough 4294967296 1143403710513143) : WindowThrough 4294967296 1143549001203713 :=
  gridWindow_sound (e:=25) data111 1143403710513143 prev (by decide +kernel)
private theorem p112 : Nat.Prime 1143549001203671 := by primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2, 5, 43, 2659416281869]},.lucas {root := 2, primeFactors := [2, 3, 43, 127, 40581949]},.lucas {root := 6, primeFactors := [2, 3, 11, 19, 1471]},.lucas {root := 6, primeFactors := [2, 3, 5, 7]}])
private theorem part112 (prev : WindowThrough 4294967296 1143549001203713) : WindowThrough 4294967296 1143553296170967 :=
  single_window_step p112 ⟨571774500601835,by decide⟩ (by decide) prev
private def data113 : List (ℕ × ℕ) := [(17040255,7),(17040303,5),(17040358,3),(17040417,19),(17040474,5),(17040519,5),(17040580,3),(17040625,3),(17040670,3),(17040708,5),(17040765,11),(17040790,3),(17040850,3),(17040907,3),(17040970,3),(17041023,5),(17041084,3),(17041137,7),(17041152,13),(17041210,3),(17041257,11),(17041317,17),(17041380,13),(17041438,3),(17041500,11),(17041563,5),(17041609,3),(17041663,3),(17041720,3),(17041783,3),(17041828,3),(17041878,5),(17041927,3),(17041972,3),(17042032,3),(17042089,3),(17042137,3),(17042200,3),(17042259,5),(17042308,3),(17042370,19),(17042433,5),(17042494,3),(17042533,3),(17042593,3),(17042655,11),(17042707,3),(17042760,29),(17042815,3),(17042875,3),(17042935,3),(17042998,3),(17043049,3)]
private theorem part113 (prev : WindowThrough 4294967296 1143553296170967) : WindowThrough 4294967296 1143743952453633 :=
  gridWindow_sound (e:=25) data113 1143553296170967 prev (by decide +kernel)
private theorem p114 : Nat.Prime 1143743952453629 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 29, 71, 1093, 7473833]},.lucas {root := 5, primeFactors := [2, 3, 7, 13]},.lucas {root := 3, primeFactors := [2, 934229]},.lucas {root := 2, primeFactors := [2, 233557]},.lucas {root := 2, primeFactors := [2, 3, 19463]},.lucas {root := 5, primeFactors := [2, 37, 263]}])
private theorem part114 (prev : WindowThrough 4294967296 1143743952453633) : WindowThrough 4294967296 1143748247420925 :=
  single_window_step p114 ⟨571871976226814,by decide⟩ (by decide) prev
private def data115 : List (ℕ × ℕ) := [(17043165,13),(17043225,7),(17043229,3)]
private theorem part115 (prev : WindowThrough 4294967296 1143748247420925) : WindowThrough 4294967296 1143756032049153 :=
  gridWindow_sound (e:=25) data115 1143748247420925 prev (by decide +kernel)
private theorem p116 : Nat.Prime 1143756032049119 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 19, 229, 131435995409]},.lucas {root := 3, primeFactors := [2, 23, 43, 8306117]},.lucas {root := 3, primeFactors := [2, 7, 13, 19, 1201]},.lucas {root := 11, primeFactors := [2, 3, 5]}])
private theorem part116 (prev : WindowThrough 4294967296 1143756032049153) : WindowThrough 4294967296 1143760327016415 :=
  single_window_step p116 ⟨571878016024559,by decide⟩ (by decide) prev
private def data117 : List (ℕ × ℕ) := [(17043349,3),(17043385,3),(17043427,3),(17043489,5),(17043540,7),(17043595,3),(17043649,3),(17043712,3),(17043774,5),(17043837,11),(17043889,3),(17043937,3),(17043984,5),(17044042,3),(17044092,17),(17044155,13),(17044203,5),(17044227,7),(17044288,3),(17044320,17),(17044383,5),(17044423,3),(17044447,3),(17044509,5),(17044569,5),(17044608,5),(17044657,3),(17044720,3),(17044777,3),(17044834,3),(17044897,3),(17044945,3),(17045008,3),(17045053,3),(17045095,3),(17045157,7),(17045175,31)]
private theorem part117 (prev : WindowThrough 4294967296 1143760327016415) : WindowThrough 4294967296 1143886625898497 :=
  gridWindow_sound (e:=25) data117 1143760327016415 prev (by decide +kernel)
private theorem p118 : Nat.Prime 1143886625898493 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 443, 30739724441]},.lucas {root := 3, primeFactors := [2, 5, 768493111]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 11, 53, 6277]},.lucas {root := 2, primeFactors := [2, 3, 523]}])
private theorem part118 (prev : WindowThrough 4294967296 1143886625898497) : WindowThrough 4294967296 1143890920865789 :=
  single_window_step p118 ⟨571943312949246,by decide⟩ (by decide) prev
private def data119 : List (ℕ × ℕ) := [(17045289,5),(17045349,5),(17045412,23),(17045475,13),(17045515,3),(17045575,3),(17045634,5),(17045692,3),(17045742,29),(17045794,3),(17045847,11)]
private theorem part119 (prev : WindowThrough 4294967296 1143890920865789) : WindowThrough 4294967296 1143931723055105 :=
  gridWindow_sound (e:=25) data119 1143890920865789 prev (by decide +kernel)
private theorem p120 : Nat.Prime 1143931723055101 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 5, 7, 557, 16763, 19447]},.lucas {root := 2, primeFactors := [2, 17, 29]},.lucas {root := 3, primeFactors := [2, 3, 7, 463]}])
private theorem part120 (prev : WindowThrough 4294967296 1143931723055105) : WindowThrough 4294967296 1143936018022397 :=
  single_window_step p120 ⟨571965861527550,by decide⟩ (by decide) prev
private def data121 : List (ℕ × ℕ) := [(17045968,3),(17045995,3),(17046054,5),(17046088,3),(17046144,5),(17046199,3),(17046250,3),(17046297,13),(17046360,11),(17046423,5),(17046477,11),(17046537,7),(17046600,7),(17046648,5)]
private theorem part121 (prev : WindowThrough 4294967296 1143936018022397) : WindowThrough 4294967296 1143985477255169 :=
  gridWindow_sound (e:=25) data121 1143936018022397 prev (by decide +kernel)
private theorem p122 : Nat.Prime 1143985477255147 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 73, 103, 4567, 1850789]},.lucas {root := 3, primeFactors := [2, 3, 761]},.lucas {root := 2, primeFactors := [2, 462697]},.lucas {root := 5, primeFactors := [2, 3, 13, 1483]},.lucas {root := 2, primeFactors := [2, 3, 13, 19]}])
private theorem part122 (prev : WindowThrough 4294967296 1143985477255169) : WindowThrough 4294967296 1143989772222443 :=
  single_window_step p122 ⟨571992738627573,by decide⟩ (by decide) prev
private def data123 : List (ℕ × ℕ) := [(17046774,5),(17046835,3),(17046865,3),(17046928,3),(17046982,3),(17047044,5),(17047093,3),(17047143,5),(17047188,5),(17047233,5),(17047284,5),(17047347,13),(17047404,5),(17047425,7),(17047479,5),(17047507,3),(17047554,5),(17047584,5),(17047639,3),(17047669,3),(17047705,3),(17047758,5),(17047789,3),(17047848,5),(17047900,3),(17047962,7),(17048025,7),(17048088,5),(17048143,3),(17048173,3),(17048230,3),(17048289,5),(17048350,3),(17048409,5),(17048452,3),(17048500,3)]
private theorem part123 (prev : WindowThrough 4294967296 1143989772222443) : WindowThrough 4294967296 1144109762871297 :=
  gridWindow_sound (e:=25) data123 1143989772222443 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1140549838962689) : WindowThrough 4294967296 1144109762871297 := part123 (part122 (part121 (part120 (part119 (part118 (part117 (part116 (part115 (part114 (part113 (part112 (part111 (part110 (part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors037
