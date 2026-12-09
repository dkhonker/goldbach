import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors052
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(17778319,3),(17778379,3)]
private theorem part0 (prev : WindowThrough 4294967296 1193085811818497) : WindowThrough 4294967296 1193091113418753 :=
  gridWindow_sound (e:=25) data0 1193085811818497 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1193091113418739 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 19, 37, 953, 1697, 174901]},.lucas {root := 3, primeFactors := [2, 53]},.lucas {root := 6, primeFactors := [2, 3, 5, 11, 53]}])
private theorem part1 (prev : WindowThrough 4294967296 1193091113418753) : WindowThrough 4294967296 1193095408386035 :=
  single_window_step p1 ⟨596545556709369,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(17778463,3),(17778520,3),(17778567,13),(17778628,3),(17778685,3),(17778744,5),(17778804,5),(17778837,13),(17778889,3),(17778945,11),(17779003,3),(17779038,5),(17779093,3),(17779155,17),(17779210,3),(17779269,5),(17779327,3),(17779390,3),(17779435,3),(17779468,3),(17779525,3),(17779587,11),(17779645,3),(17779698,5),(17779737,7),(17779783,3)]
private theorem part2 (prev : WindowThrough 4294967296 1193095408386035) : WindowThrough 4294967296 1193185334263809 :=
  gridWindow_sound (e:=25) data2 1193095408386035 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1193185334263789 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 73, 454027904971]},.lucas {root := 2, primeFactors := [2, 3, 5, 131, 115528729]},.lucas {root := 11, primeFactors := [2, 3, 7, 293, 2347]},.lucas {root := 3, primeFactors := [2, 3, 17, 23]}])
private theorem part3 (prev : WindowThrough 4294967296 1193185334263809) : WindowThrough 4294967296 1193189629231085 :=
  single_window_step p3 ⟨596592667131894,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(17779903,3),(17779950,11),(17780013,5),(17780067,7),(17780125,3),(17780182,3),(17780242,3),(17780295,7),(17780347,3),(17780407,3),(17780469,5),(17780524,3),(17780569,3),(17780605,3),(17780652,7),(17780674,3),(17780718,5),(17780770,3),(17780833,3),(17780878,3),(17780898,5),(17780952,11),(17781009,5),(17781072,7),(17781129,5),(17781189,5),(17781229,3),(17781282,7),(17781339,5),(17781373,3),(17781432,7),(17781493,3),(17781547,3)]
private theorem part4 (prev : WindowThrough 4294967296 1193189629231085) : WindowThrough 4294967296 1193303714299905 :=
  gridWindow_sound (e:=25) data4 1193189629231085 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1193303714299729 := by primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2, 3, 2309, 7369, 1461091]},.lucas {root := 2, primeFactors := [2, 577]},.lucas {root := 7, primeFactors := [2, 3, 307]},.lucas {root := 3, primeFactors := [2, 3, 5, 113, 431]}])
private theorem part5 (prev : WindowThrough 4294967296 1193303714299905) : WindowThrough 4294967296 1193308009267025 :=
  single_window_step p5 ⟨596651857149864,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(17781673,3),(17781733,3),(17781777,11),(17781840,13),(17781898,3),(17781948,5),(17782008,5),(17782054,3),(17782110,7),(17782120,3)]
private theorem part6 (prev : WindowThrough 4294967296 1193308009267025) : WindowThrough 4294967296 1193342167678977 :=
  gridWindow_sound (e:=25) data6 1193308009267025 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1193342167678943 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 19, 43, 47, 709, 21916381]},.lucas {root := 6, primeFactors := [2, 3, 5, 31, 11783]},.lucas {root := 5, primeFactors := [2, 43, 137]}])
private theorem part7 (prev : WindowThrough 4294967296 1193342167678977) : WindowThrough 4294967296 1193346462646239 :=
  single_window_step p7 ⟨596671083839471,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(17782228,3),(17782272,7)]
private theorem part8 (prev : WindowThrough 4294967296 1193346462646239) : WindowThrough 4294967296 1193352368226305 :=
  gridWindow_sound (e:=25) data8 1193346462646239 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1193352368226257 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 7, 7687, 1386097549]},.lucas {root := 6, primeFactors := [2, 3, 7, 61]},.lucas {root := 2, primeFactors := [2, 3, 11, 10500739]},.lucas {root := 3, primeFactors := [2, 3, 1750123]},.lucas {root := 2, primeFactors := [2, 3, 11, 8839]},.lucas {root := 3, primeFactors := [2, 3, 491]}])
private theorem part9 (prev : WindowThrough 4294967296 1193352368226305) : WindowThrough 4294967296 1193356663193553 :=
  single_window_step p9 ⟨596676184113128,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(17782393,3),(17782453,3),(17782515,11),(17782569,5),(17782627,3),(17782635,7),(17782698,5),(17782750,3),(17782813,3),(17782869,5)]
private theorem part10 (prev : WindowThrough 4294967296 1193356663193553) : WindowThrough 4294967296 1193392432218113 :=
  gridWindow_sound (e:=25) data10 1193356663193553 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1193392432218083 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 73, 430206356243]},.lucas {root := 2, primeFactors := [2, 13, 16546398317]},.lucas {root := 3, primeFactors := [2, 7, 17, 47, 739603]},.lucas {root := 2, primeFactors := [2, 3, 17, 2417]},.lucas {root := 3, primeFactors := [2, 151]}])
private theorem part11 (prev : WindowThrough 4294967296 1193392432218113) : WindowThrough 4294967296 1193396727185379 :=
  single_window_step p11 ⟨596696216109041,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(17782992,7),(17783037,11),(17783074,3),(17783125,3),(17783187,17),(17783247,13),(17783304,5),(17783350,3),(17783410,3),(17783467,3),(17783524,3),(17783577,19),(17783625,11),(17783688,5),(17783749,3),(17783767,3),(17783824,3),(17783887,3),(17783949,5),(17784004,3),(17784063,5),(17784123,5),(17784175,3),(17784220,3),(17784274,3),(17784337,3),(17784400,3),(17784453,5),(17784514,3),(17784577,3),(17784612,13),(17784669,5)]
private theorem part12 (prev : WindowThrough 4294967296 1193396727185379) : WindowThrough 4294967296 1193513228173313 :=
  gridWindow_sound (e:=25) data12 1193396727185379 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1193513228173309 := by primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2, 3, 7, 19, 23, 31, 1048829321]},.lucas {root := 3, primeFactors := [2, 5, 7, 11, 48647]},.lucas {root := 5, primeFactors := [2, 13, 1871]},.lucas {root := 14, primeFactors := [2, 5, 11, 17]}])
private theorem part13 (prev : WindowThrough 4294967296 1193513228173313) : WindowThrough 4294967296 1193517523140605 :=
  single_window_step p13 ⟨596756614086654,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(17784778,3),(17784837,13),(17784889,3),(17784934,3),(17784997,3),(17785060,3),(17785099,3),(17785152,13),(17785198,3),(17785260,7),(17785309,3),(17785369,3),(17785413,5),(17785474,3),(17785530,13),(17785590,7),(17785644,5),(17785672,3),(17785729,3),(17785792,3),(17785848,5),(17785890,7),(17785947,7),(17785977,13),(17786034,5),(17786064,5),(17786127,13),(17786184,5),(17786233,3),(17786295,17),(17786353,3),(17786409,5),(17786470,3),(17786505,13),(17786568,5),(17786614,3),(17786650,3),(17786703,5),(17786754,5),(17786782,3),(17786818,3),(17786847,7),(17786887,3),(17786944,3),(17787007,3),(17787063,5),(17787079,3),(17787130,3),(17787184,3),(17787205,3),(17787265,3),(17787315,17),(17787375,7),(17787423,5),(17787469,3),(17787507,7),(17787553,3),(17787609,5),(17787654,5),(17787717,7),(17787769,3),(17787832,3),(17787889,3),(17787945,19)]
private theorem part14 (prev : WindowThrough 4294967296 1193517523140605) : WindowThrough 4294967296 1193733076811777 :=
  gridWindow_sound (e:=25) data14 1193517523140605 prev (by decide +kernel)
private def data15 : List (ℕ × ℕ) := [(17787993,5),(17788047,7),(17788110,7),(17788147,3),(17788204,3),(17788264,3),(17788323,5),(17788350,11),(17788407,17),(17788437,17),(17788495,3),(17788548,5),(17788593,5),(17788627,3),(17788665,13),(17788723,3),(17788750,3)]
private theorem part15 (prev : WindowThrough 4294967296 1193733076811777) : WindowThrough 4294967296 1193787099447297 :=
  gridWindow_sound (e:=25) data15 1193733076811777 prev (by decide +kernel)
private theorem p16 : Nat.Prime 1193787099447287 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 29, 37, 3853, 144377047]},.lucas {root := 2, primeFactors := [2, 3, 107]},.lucas {root := 10, primeFactors := [2, 3, 11, 89, 2731]},.lucas {root := 3, primeFactors := [2, 3, 5, 7, 13]}])
private theorem part16 (prev : WindowThrough 4294967296 1193787099447297) : WindowThrough 4294967296 1193791394414583 :=
  single_window_step p16 ⟨596893549723643,by decide⟩ (by decide) prev
private def data17 : List (ℕ × ℕ) := [(17788870,3),(17788929,5),(17788990,3),(17789029,3),(17789067,13),(17789122,3),(17789185,3),(17789220,7),(17789278,3),(17789335,3),(17789395,3),(17789425,3),(17789488,3),(17789527,3),(17789572,3),(17789617,3),(17789673,5),(17789724,5),(17789787,7),(17789848,3),(17789884,3),(17789947,3),(17790000,7),(17790055,3),(17790118,3),(17790159,5),(17790213,5),(17790258,5),(17790318,5),(17790375,7),(17790420,7),(17790480,7),(17790523,3),(17790565,3),(17790619,3),(17790678,5),(17790714,5),(17790765,11),(17790807,11),(17790840,7),(17790894,5),(17790954,5),(17790990,11),(17791042,3),(17791059,5),(17791110,7),(17791159,3),(17791209,5),(17791255,3),(17791297,3),(17791342,3),(17791389,5),(17791444,3),(17791500,11),(17791537,3),(17791600,3),(17791654,3),(17791717,3),(17791770,7),(17791819,3),(17791882,3),(17791935,13),(17791993,3),(17792053,3)]
private theorem part17 (prev : WindowThrough 4294967296 1193791394414583) : WindowThrough 4294967296 1194008760025089 :=
  gridWindow_sound (e:=25) data17 1193791394414583 prev (by decide +kernel)
private def data18 : List (ℕ × ℕ) := [(17792113,3),(17792175,11),(17792214,5),(17792277,11),(17792329,3),(17792377,3),(17792413,3),(17792467,3),(17792530,3),(17792538,5),(17792599,3),(17792650,3),(17792709,5),(17792769,5),(17792832,7),(17792890,3),(17792937,7),(17792995,3),(17793057,13),(17793075,11)]
private theorem part18 (prev : WindowThrough 4294967296 1194008760025089) : WindowThrough 4294967296 1194077345284097 :=
  gridWindow_sound (e:=25) data18 1194008760025089 prev (by decide +kernel)
private theorem p19 : Nat.Prime 1194077345284081 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 17, 61, 881, 1815287]},.lucas {root := 5, primeFactors := [2, 11, 109, 757]}])
private theorem part19 (prev : WindowThrough 4294967296 1194077345284097) : WindowThrough 4294967296 1194081640251377 :=
  single_window_step p19 ⟨597038672642040,by decide⟩ (by decide) prev
private def data20 : List (ℕ × ℕ) := [(17793180,17),(17793229,3),(17793264,5),(17793322,3),(17793345,7),(17793399,5),(17793448,3),(17793505,3)]
private theorem part20 (prev : WindowThrough 4294967296 1194081640251377) : WindowThrough 4294967296 1194106202095617 :=
  gridWindow_sound (e:=25) data20 1194081640251377 prev (by decide +kernel)
private theorem p21 : Nat.Prime 1194106202095567 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 41, 149, 6473, 122753]},.lucas {root := 3, primeFactors := [2, 809]},.lucas {root := 3, primeFactors := [2, 7, 137]}])
private theorem part21 (prev : WindowThrough 4294967296 1194106202095617) : WindowThrough 4294967296 1194110497062863 :=
  single_window_step p21 ⟨597053101047783,by decide⟩ (by decide) prev
private def data22 : List (ℕ × ℕ) := [(17793624,5),(17793667,3),(17793702,7),(17793765,7),(17793814,3),(17793873,5),(17793927,7),(17793964,3),(17794003,3),(17794042,3),(17794099,3),(17794137,7),(17794198,3),(17794245,13),(17794297,3),(17794333,3),(17794393,3),(17794450,3),(17794473,5),(17794522,3),(17794582,3),(17794612,3),(17794674,5),(17794735,3),(17794798,3),(17794842,17),(17794902,13),(17794960,3),(17795019,5),(17795067,7),(17795115,11),(17795143,3),(17795185,3),(17795233,3),(17795284,3),(17795329,3),(17795389,3),(17795448,5),(17795494,3),(17795530,3),(17795568,5),(17795623,3),(17795682,11),(17795739,5),(17795767,3),(17795829,5),(17795878,3),(17795935,3),(17795994,5),(17796052,3),(17796109,3),(17796163,3),(17796225,13)]
private theorem part22 (prev : WindowThrough 4294967296 1194110497062863) : WindowThrough 4294967296 1194288738205697 :=
  gridWindow_sound (e:=25) data22 1194110497062863 prev (by decide +kernel)
private theorem p23 : Nat.Prime 1194288738205663 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 11, 389, 15505813121]},.lucas {root := 15, primeFactors := [2, 5, 7, 31, 311, 359]}])
private theorem part23 (prev : WindowThrough 4294967296 1194288738205697) : WindowThrough 4294967296 1194293033172959 :=
  single_window_step p23 ⟨597144369102831,by decide⟩ (by decide) prev
private def data24 : List (ℕ × ℕ) := [(17796330,11),(17796384,5),(17796430,3),(17796472,3),(17796529,3),(17796570,7),(17796625,3),(17796660,11),(17796702,13),(17796762,7),(17796822,7),(17796885,7),(17796940,3),(17797002,11),(17797018,3),(17797077,7),(17797119,5),(17797147,3),(17797210,3),(17797273,3),(17797329,5),(17797362,13),(17797422,11),(17797462,3),(17797513,3),(17797569,5),(17797608,5),(17797668,5),(17797717,3),(17797773,5),(17797810,3),(17797873,3),(17797920,11),(17797975,3),(17798038,3),(17798089,3),(17798152,3),(17798202,17),(17798257,3),(17798313,5)]
private theorem part24 (prev : WindowThrough 4294967296 1194293033172959) : WindowThrough 4294967296 1194428861513729 :=
  gridWindow_sound (e:=25) data24 1194293033172959 prev (by decide +kernel)
private theorem p25 : Nat.Prime 1194428861513689 := by primality (cert := .witnesses [.lucas {root := 43, primeFactors := [2, 3, 15803, 3149267179]},.lucas {root := 2, primeFactors := [2, 7901]},.lucas {root := 2, primeFactors := [2, 5, 79]},.lucas {root := 3, primeFactors := [2, 3, 524877863]},.lucas {root := 5, primeFactors := [2, 1409, 186259]},.lucas {root := 3, primeFactors := [2, 11]},.lucas {root := 3, primeFactors := [2, 3, 37, 839]}])
private theorem part25 (prev : WindowThrough 4294967296 1194428861513729) : WindowThrough 4294967296 1194433156480985 :=
  single_window_step p25 ⟨597214430756844,by decide⟩ (by decide) prev
private def data26 : List (ℕ × ℕ) := [(17798440,3),(17798502,7),(17798508,5)]
private theorem part26 (prev : WindowThrough 4294967296 1194433156480985) : WindowThrough 4294967296 1194441947742209 :=
  gridWindow_sound (e:=25) data26 1194433156480985 prev (by decide +kernel)
private theorem p27 : Nat.Prime 1194441947742163 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 7, 43, 1873, 2963, 119173]},.lucas {root := 10, primeFactors := [2, 3, 13]},.lucas {root := 2, primeFactors := [2, 1481]},.lucas {root := 3, primeFactors := [2, 5, 37]},.lucas {root := 2, primeFactors := [2, 3, 9931]},.lucas {root := 10, primeFactors := [2, 3, 5, 331]}])
private theorem part27 (prev : WindowThrough 4294967296 1194441947742209) : WindowThrough 4294967296 1194446242709459 :=
  single_window_step p27 ⟨597220973871081,by decide⟩ (by decide) prev
private def data28 : List (ℕ × ℕ) := [(17798605,3),(17798668,3),(17798697,19),(17798757,7),(17798818,3),(17798850,11),(17798907,11),(17798964,5),(17799025,3),(17799085,3),(17799120,7),(17799169,3),(17799229,3),(17799247,3),(17799307,3),(17799345,7),(17799394,3),(17799445,3),(17799504,5),(17799559,3),(17799613,3),(17799648,5),(17799708,5),(17799762,7),(17799792,7),(17799853,3),(17799907,3),(17799970,3),(17800012,3),(17800059,5),(17800098,5),(17800150,3),(17800192,3),(17800237,3),(17800300,3),(17800348,3),(17800407,13),(17800419,5),(17800479,5),(17800542,7),(17800597,3),(17800659,5),(17800710,7),(17800764,5),(17800807,3),(17800870,3),(17800930,3),(17800989,5)]
private theorem part28 (prev : WindowThrough 4294967296 1194446242709459) : WindowThrough 4294967296 1194608444833793 :=
  gridWindow_sound (e:=25) data28 1194446242709459 prev (by decide +kernel)
private theorem p29 : Nat.Prime 1194608444833781 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 937, 16217, 3930841]},.lucas {root := 3, primeFactors := [2, 2027]},.lucas {root := 2, primeFactors := [2, 1013]},.lucas {root := 7, primeFactors := [2, 3, 5, 61, 179]}])
private theorem part29 (prev : WindowThrough 4294967296 1194608444833793) : WindowThrough 4294967296 1194612739801077 :=
  single_window_step p29 ⟨597304222416890,by decide⟩ (by decide) prev
private def data30 : List (ℕ × ℕ) := [(17801104,3),(17801127,7),(17801188,3),(17801220,7),(17801272,3),(17801322,17),(17801382,7),(17801440,3),(17801500,3),(17801542,3),(17801569,3),(17801629,3),(17801668,3),(17801715,7),(17801752,3),(17801802,7),(17801863,3),(17801905,3),(17801934,5),(17801983,3),(17802045,11),(17802105,11),(17802165,7),(17802228,5),(17802270,7),(17802304,3),(17802345,7),(17802402,11),(17802445,3),(17802484,3),(17802532,3),(17802592,3),(17802634,3)]
private theorem part30 (prev : WindowThrough 4294967296 1194612739801077) : WindowThrough 4294967296 1194718838915073 :=
  gridWindow_sound (e:=25) data30 1194612739801077 prev (by decide +kernel)
private theorem p31 : Nat.Prime 1194718838915039 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 201823, 2959818353]},.lucas {root := 3, primeFactors := [2, 3, 33637]},.lucas {root := 2, primeFactors := [2, 3, 2803]},.lucas {root := 2, primeFactors := [2, 3, 467]},.lucas {root := 3, primeFactors := [2, 1259, 146933]},.lucas {root := 2, primeFactors := [2, 17, 37]},.lucas {root := 2, primeFactors := [2, 109, 337]}])
private theorem part31 (prev : WindowThrough 4294967296 1194718838915073) : WindowThrough 4294967296 1194723133882335 :=
  single_window_step p31 ⟨597359419457519,by decide⟩ (by decide) prev
private def data32 : List (ℕ × ℕ) := [(17802750,17),(17802789,5),(17802852,7),(17802885,11),(17802940,3),(17802997,3),(17803060,3),(17803095,11),(17803155,17),(17803197,11),(17803255,3),(17803309,3),(17803353,5),(17803414,3),(17803419,5),(17803480,3),(17803533,5),(17803585,3)]
private theorem part32 (prev : WindowThrough 4294967296 1194723133882335) : WindowThrough 4294967296 1194782659444737 :=
  gridWindow_sound (e:=25) data32 1194723133882335 prev (by decide +kernel)
private theorem p33 : Nat.Prime 1194782659444723 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 29, 6866567008303]},.lucas {root := 3, primeFactors := [2, 3, 1144427834717]},.lucas {root := 2, primeFactors := [2, 2029, 141008851]},.lucas {root := 2, primeFactors := [2, 3, 13]},.lucas {root := 2, primeFactors := [2, 3, 5, 37, 941]}])
private theorem part33 (prev : WindowThrough 4294967296 1194782659444737) : WindowThrough 4294967296 1194786954412019 :=
  single_window_step p33 ⟨597391329722361,by decide⟩ (by decide) prev
private def data34 : List (ℕ × ℕ) := [(17803702,3),(17803753,3),(17803767,11)]
private theorem part34 (prev : WindowThrough 4294967296 1194786954412019) : WindowThrough 4294967296 1194794873257985 :=
  gridWindow_sound (e:=25) data34 1194786954412019 prev (by decide +kernel)
private theorem p35 : Nat.Prime 1194794873257981 := by primality (cert := .witnesses [.lucas {root := 34, primeFactors := [2, 3, 5, 278689, 71453297]},.lucas {root := 13, primeFactors := [2, 3, 2903]},.lucas {root := 5, primeFactors := [2, 1451]},.lucas {root := 2, primeFactors := [2, 5, 29]},.lucas {root := 3, primeFactors := [2, 4465831]},.lucas {root := 6, primeFactors := [2, 3, 5, 148861]},.lucas {root := 6, primeFactors := [2, 3, 5, 827]}])
private theorem part35 (prev : WindowThrough 4294967296 1194794873257985) : WindowThrough 4294967296 1194799168225277 :=
  single_window_step p35 ⟨597397436628990,by decide⟩ (by decide) prev
private def data36 : List (ℕ × ℕ) := [(17803843,3)]
private theorem part36 (prev : WindowThrough 4294967296 1194799168225277) : WindowThrough 4294967296 1194799973531649 :=
  gridWindow_sound (e:=25) data36 1194799168225277 prev (by decide +kernel)
private theorem p37 : Nat.Prime 1194799973531641 := by primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2, 3, 5, 7, 390751, 3640121]},.lucas {root := 3, primeFactors := [2, 3, 5, 521]},.lucas {root := 3, primeFactors := [2, 5, 11, 8273]},.lucas {root := 3, primeFactors := [2, 11, 47]}])
private theorem part37 (prev : WindowThrough 4294967296 1194799973531649) : WindowThrough 4294967296 1194804268498937 :=
  single_window_step p37 ⟨597399986765820,by decide⟩ (by decide) prev
private def data38 : List (ℕ × ℕ) := [(17803947,13),(17803993,3),(17804044,3),(17804095,3),(17804154,5),(17804212,3),(17804268,5),(17804317,3),(17804347,3),(17804385,7)]
private theorem part38 (prev : WindowThrough 4294967296 1194804268498937) : WindowThrough 4294967296 1194836346535937 :=
  gridWindow_sound (e:=25) data38 1194804268498937 prev (by decide +kernel)
private theorem p39 : Nat.Prime 1194836346535927 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 2339, 85138687939]},.lucas {root := 2, primeFactors := [2, 7, 167]},.lucas {root := 7, primeFactors := [2, 3, 17, 834693019]},.lucas {root := 2, primeFactors := [2, 3, 1693, 82171]},.lucas {root := 2, primeFactors := [2, 3, 47]},.lucas {root := 2, primeFactors := [2, 3, 5, 11, 83]}])
private theorem part39 (prev : WindowThrough 4294967296 1194836346535937) : WindowThrough 4294967296 1194840641503223 :=
  single_window_step p39 ⟨597418173267963,by decide⟩ (by decide) prev
private def data40 : List (ℕ × ℕ) := [(17804508,5),(17804548,3),(17804599,3),(17804653,3),(17804713,3),(17804773,3),(17804824,3),(17804884,3),(17804934,5),(17804968,3)]
private theorem part40 (prev : WindowThrough 4294967296 1194840641503223) : WindowThrough 4294967296 1194875471003649 :=
  gridWindow_sound (e:=25) data40 1194840641503223 prev (by decide +kernel)
private theorem p41 : Nat.Prime 1194875471003587 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 71, 239, 401, 29266499]},.lucas {root := 2, primeFactors := [2, 19, 79, 9749]},.lucas {root := 2, primeFactors := [2, 2437]},.lucas {root := 2, primeFactors := [2, 3, 7, 29]}])
private theorem part41 (prev : WindowThrough 4294967296 1194875471003649) : WindowThrough 4294967296 1194879765970883 :=
  single_window_step p41 ⟨597437735501793,by decide⟩ (by decide) prev
private def data42 : List (ℕ × ℕ) := [(17805075,7),(17805109,3),(17805148,3),(17805210,7),(17805229,3),(17805280,3),(17805342,11),(17805403,3),(17805435,7),(17805487,3),(17805502,3)]
private theorem part42 (prev : WindowThrough 4294967296 1194879765970883) : WindowThrough 4294967296 1194911307137025 :=
  gridWindow_sound (e:=25) data42 1194879765970883 prev (by decide +kernel)
private theorem p43 : Nat.Prime 1194911307136997 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 19, 523, 46301, 649277]},.lucas {root := 2, primeFactors := [2, 5, 463]},.lucas {root := 2, primeFactors := [2, 37, 41, 107]}])
private theorem part43 (prev : WindowThrough 4294967296 1194911307137025) : WindowThrough 4294967296 1194915602104293 :=
  single_window_step p43 ⟨597455653568498,by decide⟩ (by decide) prev
private def data44 : List (ℕ × ℕ) := [(17805603,5),(17805645,7),(17805705,7),(17805768,5),(17805829,3),(17805885,19),(17805942,13),(17805993,5),(17806044,5),(17806092,7),(17806140,13),(17806189,3),(17806243,3),(17806279,3),(17806323,5),(17806362,11)]
private theorem part44 (prev : WindowThrough 4294967296 1194915602104293) : WindowThrough 4294967296 1194969020760065 :=
  gridWindow_sound (e:=25) data44 1194915602104293 prev (by decide +kernel)
private theorem p45 : Nat.Prime 1194969020759963 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 7, 4224383, 20205301]},.lucas {root := 5, primeFactors := [2, 2112191]},.lucas {root := 7, primeFactors := [2, 5, 211219]},.lucas {root := 2, primeFactors := [2, 3, 7, 47, 107]},.lucas {root := 14, primeFactors := [2, 3, 5, 47, 1433]},.lucas {root := 3, primeFactors := [2, 179]}])
private theorem part45 (prev : WindowThrough 4294967296 1194969020760065) : WindowThrough 4294967296 1194973315727259 :=
  single_window_step p45 ⟨597484510379981,by decide⟩ (by decide) prev
private def data46 : List (ℕ × ℕ) := [(17806459,3),(17806512,7),(17806567,3),(17806618,3),(17806672,3),(17806734,5),(17806777,3),(17806830,11),(17806845,11),(17806900,3),(17806929,5)]
private theorem part46 (prev : WindowThrough 4294967296 1194973315727259) : WindowThrough 4294967296 1195007071485953 :=
  gridWindow_sound (e:=25) data46 1194973315727259 prev (by decide +kernel)
private theorem p47 : Nat.Prime 1195007071485917 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 211, 383, 1129, 251879]},.lucas {root := 11, primeFactors := [2, 3, 47]},.lucas {root := 11, primeFactors := [2, 11, 107]}])
private theorem part47 (prev : WindowThrough 4294967296 1195007071485953) : WindowThrough 4294967296 1195011366453213 :=
  single_window_step p47 ⟨597503535742958,by decide⟩ (by decide) prev
private def data48 : List (ℕ × ℕ) := [(17807022,11),(17807085,13),(17807118,5),(17807155,3),(17807217,7),(17807248,3),(17807310,7),(17807362,3),(17807395,3),(17807458,3),(17807514,5),(17807574,5),(17807590,3),(17807643,5),(17807700,7),(17807757,23),(17807803,3),(17807835,7),(17807869,3),(17807925,11),(17807955,7),(17808015,7),(17808045,7),(17808090,11),(17808147,11),(17808210,11),(17808228,5),(17808282,11),(17808343,3),(17808385,3),(17808433,3),(17808487,3),(17808543,5),(17808598,3),(17808655,3),(17808708,5),(17808744,5),(17808805,3),(17808843,5),(17808883,3),(17808939,5),(17808972,11),(17809035,11),(17809092,17),(17809150,3),(17809203,5),(17809245,11),(17809294,3),(17809339,3),(17809399,3),(17809455,13),(17809477,3),(17809530,7),(17809543,3)]
private theorem part48 (prev : WindowThrough 4294967296 1195011366453213) : WindowThrough 4294967296 1195182494056449 :=
  gridWindow_sound (e:=25) data48 1195011366453213 prev (by decide +kernel)
private theorem p49 : Nat.Prime 1195182494056381 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 29, 131, 5243408327]},.lucas {root := 5, primeFactors := [2, 13, 8537, 23623]},.lucas {root := 3, primeFactors := [2, 11, 97]},.lucas {root := 6, primeFactors := [2, 3, 31, 127]}])
private theorem part49 (prev : WindowThrough 4294967296 1195182494056449) : WindowThrough 4294967296 1195186789023677 :=
  single_window_step p49 ⟨597591247028190,by decide⟩ (by decide) prev
private def data50 : List (ℕ × ℕ) := [(17809660,3),(17809695,7),(17809744,3),(17809789,3),(17809827,11),(17809890,17),(17809950,7)]
private theorem part50 (prev : WindowThrough 4294967296 1195186789023677) : WindowThrough 4294967296 1195209807364097 :=
  gridWindow_sound (e:=25) data50 1195186789023677 prev (by decide +kernel)
private theorem p51 : Nat.Prime 1195209807364057 := by primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2, 3, 11, 353, 12825240443]},.lucas {root := 5, primeFactors := [2, 7, 181, 5061263]},.lucas {root := 5, primeFactors := [2, 421, 6011]},.lucas {root := 2, primeFactors := [2, 5, 601]}])
private theorem part51 (prev : WindowThrough 4294967296 1195209807364097) : WindowThrough 4294967296 1195214102331353 :=
  single_window_step p51 ⟨597604903682028,by decide⟩ (by decide) prev
private def data52 : List (ℕ × ℕ) := [(17810059,3),(17810079,5),(17810142,17),(17810169,5),(17810214,5),(17810274,5),(17810323,3),(17810379,5),(17810440,3),(17810500,3),(17810542,3),(17810592,11),(17810655,11),(17810712,7),(17810772,11),(17810829,5),(17810859,5)]
private theorem part52 (prev : WindowThrough 4294967296 1195214102331353) : WindowThrough 4294967296 1195270809321473 :=
  gridWindow_sound (e:=25) data52 1195214102331353 prev (by decide +kernel)
private theorem p53 : Nat.Prime 1195270809321451 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 47, 169541958769]},.lucas {root := 43, primeFactors := [2, 3, 7, 13, 38814551]},.lucas {root := 23, primeFactors := [2, 5, 53, 97, 151]}])
private theorem part53 (prev : WindowThrough 4294967296 1195270809321473) : WindowThrough 4294967296 1195275104288747 :=
  single_window_step p53 ⟨597635404660725,by decide⟩ (by decide) prev
private def data54 : List (ℕ × ℕ) := [(17810985,7),(17811025,3),(17811079,3),(17811139,3),(17811178,3),(17811237,7),(17811297,13),(17811354,5),(17811409,3),(17811454,3),(17811517,3),(17811570,13)]
private theorem part54 (prev : WindowThrough 4294967296 1195275104288747) : WindowThrough 4294967296 1195318523723777 :=
  gridWindow_sound (e:=25) data54 1195275104288747 prev (by decide +kernel)
private theorem p55 : Nat.Prime 1195318523723759 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 7, 449, 190155667153]},.lucas {root := 5, primeFactors := [2, 3, 11, 19, 18954911]},.lucas {root := 19, primeFactors := [2, 5, 13, 145807]},.lucas {root := 3, primeFactors := [2, 3, 19, 1279]},.lucas {root := 3, primeFactors := [2, 3, 71]}])
private theorem part55 (prev : WindowThrough 4294967296 1195318523723777) : WindowThrough 4294967296 1195322818691055 :=
  single_window_step p55 ⟨597659261861879,by decide⟩ (by decide) prev
private def data56 : List (ℕ × ℕ) := [(17811663,5),(17811705,43),(17811765,13)]
private theorem part56 (prev : WindowThrough 4294967296 1195322818691055) : WindowThrough 4294967296 1195331609952257 :=
  gridWindow_sound (e:=25) data56 1195322818691055 prev (by decide +kernel)
private theorem p57 : Nat.Prime 1195331609952241 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 81899, 60813299]},.lucas {root := 2, primeFactors := [2, 40949]},.lucas {root := 2, primeFactors := [2, 29, 353]},.lucas {root := 2, primeFactors := [2, 7, 13, 25703]},.lucas {root := 5, primeFactors := [2, 71, 181]}])
private theorem part57 (prev : WindowThrough 4294967296 1195331609952257) : WindowThrough 4294967296 1195335904919537 :=
  single_window_step p57 ⟨597665804976120,by decide⟩ (by decide) prev
private def data58 : List (ℕ × ℕ) := [(17811885,11),(17811937,3),(17811982,3),(17812045,3),(17812099,3),(17812140,7),(17812194,5),(17812248,5),(17812309,3),(17812357,3),(17812420,3),(17812440,11),(17812489,3),(17812543,3),(17812557,13)]
private theorem part58 (prev : WindowThrough 4294967296 1195335904919537) : WindowThrough 4294967296 1195384760172545 :=
  gridWindow_sound (e:=25) data58 1195335904919537 prev (by decide +kernel)
private theorem p59 : Nat.Prime 1195384760172539 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 13, 19, 14243, 169894489]},.lucas {root := 2, primeFactors := [2, 7121]},.lucas {root := 3, primeFactors := [2, 5, 89]},.lucas {root := 11, primeFactors := [2, 3, 41, 172657]},.lucas {root := 15, primeFactors := [2, 3, 11, 109]}])
private theorem part59 (prev : WindowThrough 4294967296 1195384760172545) : WindowThrough 4294967296 1195389055139835 :=
  single_window_step p59 ⟨597692380086269,by decide⟩ (by decide) prev
private def data60 : List (ℕ × ℕ) := [(17812684,3),(17812719,5)]
private theorem part60 (prev : WindowThrough 4294967296 1195389055139835) : WindowThrough 4294967296 1195395631808513 :=
  gridWindow_sound (e:=25) data60 1195389055139835 prev (by decide +kernel)
private theorem p61 : Nat.Prime 1195395631808347 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 23, 29, 8219, 1346021]},.lucas {root := 2, primeFactors := [2, 7, 587]},.lucas {root := 2, primeFactors := [2, 5, 13, 31, 167]}])
private theorem part61 (prev : WindowThrough 4294967296 1195395631808513) : WindowThrough 4294967296 1195399926775643 :=
  single_window_step p61 ⟨597697815904173,by decide⟩ (by decide) prev
private def data62 : List (ℕ × ℕ) := [(17812833,5),(17812890,7),(17812942,3),(17812960,3)]
private theorem part62 (prev : WindowThrough 4294967296 1195399926775643) : WindowThrough 4294967296 1195411805044737 :=
  gridWindow_sound (e:=25) data62 1195399926775643 prev (by decide +kernel)
private theorem p63 : Nat.Prime 1195411805044733 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 11, 19, 43, 47, 707530147]},.lucas {root := 2, primeFactors := [2, 3, 117921691]},.lucas {root := 21, primeFactors := [2, 3, 5, 17, 23, 1117]},.lucas {root := 2, primeFactors := [2, 3, 31]}])
private theorem part63 (prev : WindowThrough 4294967296 1195411805044737) : WindowThrough 4294967296 1195416100012029 :=
  single_window_step p63 ⟨597705902522366,by decide⟩ (by decide) prev
private def data64 : List (ℕ × ℕ) := [(17813085,7),(17813127,7),(17813190,7),(17813215,3),(17813268,5),(17813310,7)]
private theorem part64 (prev : WindowThrough 4294967296 1195416100012029) : WindowThrough 4294967296 1195435293147137 :=
  gridWindow_sound (e:=25) data64 1195416100012029 prev (by decide +kernel)
private theorem p65 : Nat.Prime 1195435293147127 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 66413071841507]},.lucas {root := 2, primeFactors := [2, 13, 89, 28700549629]},.lucas {root := 2, primeFactors := [2, 3, 12281, 194749]},.lucas {root := 3, primeFactors := [2, 5, 307]},.lucas {root := 2, primeFactors := [2, 3, 16229]},.lucas {root := 2, primeFactors := [2, 4057]},.lucas {root := 5, primeFactors := [2, 3, 13]}])
private theorem part65 (prev : WindowThrough 4294967296 1195435293147137) : WindowThrough 4294967296 1195439588114423 :=
  single_window_step p65 ⟨597717646573563,by decide⟩ (by decide) prev
private def data66 : List (ℕ × ℕ) := [(17813404,3),(17813463,5)]
private theorem part66 (prev : WindowThrough 4294967296 1195439588114423) : WindowThrough 4294967296 1195445560803329 :=
  gridWindow_sound (e:=25) data66 1195439588114423 prev (by decide +kernel)
private theorem p67 : Nat.Prime 1195445560803293 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 17, 1804631, 9741649]},.lucas {root := 11, primeFactors := [2, 5, 180463]},.lucas {root := 3, primeFactors := [2, 3, 19, 1583]},.lucas {root := 5, primeFactors := [2, 7, 113]},.lucas {root := 17, primeFactors := [2, 3, 7, 79, 367]}])
private theorem part67 (prev : WindowThrough 4294967296 1195445560803329) : WindowThrough 4294967296 1195449855770589 :=
  single_window_step p67 ⟨597722780401646,by decide⟩ (by decide) prev
private def data68 : List (ℕ × ℕ) := [(17813559,5),(17813608,3),(17813644,3),(17813704,3),(17813733,5),(17813770,3),(17813817,13),(17813872,3),(17813919,5),(17813980,3),(17814030,7),(17814054,5),(17814097,3),(17814160,3),(17814205,3),(17814268,3),(17814318,5),(17814378,5),(17814427,3),(17814489,5),(17814549,5),(17814582,11),(17814642,13),(17814702,7),(17814720,13),(17814768,5),(17814819,5)]
private theorem part68 (prev : WindowThrough 4294967296 1195449855770589) : WindowThrough 4294967296 1195536560422913 :=
  gridWindow_sound (e:=25) data68 1195449855770589 prev (by decide +kernel)
private theorem p69 : Nat.Prime 1195536560422889 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 29, 47, 541, 202665467]},.lucas {root := 5, primeFactors := [2, 17, 23, 259163]},.lucas {root := 2, primeFactors := [2, 129581]},.lucas {root := 2, primeFactors := [2, 5, 11, 19, 31]}])
private theorem part69 (prev : WindowThrough 4294967296 1195536560422913) : WindowThrough 4294967296 1195540855390185 :=
  single_window_step p69 ⟨597768280211444,by decide⟩ (by decide) prev
private def data70 : List (ℕ × ℕ) := [(17814925,3),(17814985,3),(17815032,7),(17815087,3),(17815149,5),(17815207,3),(17815270,3),(17815284,5)]
private theorem part70 (prev : WindowThrough 4294967296 1195540855390185) : WindowThrough 4294967296 1195567766044673 :=
  gridWindow_sound (e:=25) data70 1195540855390185 prev (by decide +kernel)
private theorem p71 : Nat.Prime 1195567766044657 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 24907661792597]},.lucas {root := 2, primeFactors := [2, 11, 907, 624127037]},.lucas {root := 2, primeFactors := [2, 13, 12002443]},.lucas {root := 2, primeFactors := [2, 3, 17, 117671]},.lucas {root := 11, primeFactors := [2, 5, 7, 41]}])
private theorem part71 (prev : WindowThrough 4294967296 1195567766044673) : WindowThrough 4294967296 1195572061011953 :=
  single_window_step p71 ⟨597783883022328,by decide⟩ (by decide) prev
private def data72 : List (ℕ × ℕ) := [(17815410,7),(17815473,5),(17815524,5),(17815587,13),(17815644,5),(17815692,13),(17815722,7),(17815773,5),(17815807,3),(17815864,3),(17815927,3),(17815989,5),(17816052,11),(17816107,3),(17816137,3),(17816184,5),(17816227,3),(17816287,3),(17816338,3),(17816382,7),(17816430,11),(17816479,3),(17816532,11),(17816584,3),(17816623,3),(17816683,3),(17816722,3),(17816773,3),(17816829,5),(17816883,5),(17816920,3),(17816977,3),(17817040,3),(17817093,5),(17817129,5),(17817165,11),(17817225,11),(17817274,3),(17817298,3)]
private theorem part72 (prev : WindowThrough 4294967296 1195572061011953) : WindowThrough 4294967296 1195702923296769 :=
  gridWindow_sound (e:=25) data72 1195572061011953 prev (by decide +kernel)
private theorem p73 : Nat.Prime 1195702923296753 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 13, 2963, 149239901]},.lucas {root := 2, primeFactors := [2, 1481]},.lucas {root := 3, primeFactors := [2, 5, 37]},.lucas {root := 3, primeFactors := [2, 5, 257, 5807]},.lucas {root := 5, primeFactors := [2, 2903]},.lucas {root := 5, primeFactors := [2, 1451]},.lucas {root := 2, primeFactors := [2, 5, 29]}])
private theorem part73 (prev : WindowThrough 4294967296 1195702923296769) : WindowThrough 4294967296 1195707218264049 :=
  single_window_step p73 ⟨597851461648376,by decide⟩ (by decide) prev
private def data74 : List (ℕ × ℕ) := [(17817414,5),(17817475,3),(17817528,5),(17817570,7)]
private theorem part74 (prev : WindowThrough 4294967296 1195707218264049) : WindowThrough 4294967296 1195721176907777 :=
  gridWindow_sound (e:=25) data74 1195707218264049 prev (by decide +kernel)
private theorem p75 : Nat.Prime 1195721176907723 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 67, 337, 26478612359]},.lucas {root := 11, primeFactors := [2, 11, 83, 14500883]},.lucas {root := 2, primeFactors := [2, 11, 59921]},.lucas {root := 3, primeFactors := [2, 5, 7, 107]}])
private theorem part75 (prev : WindowThrough 4294967296 1195721176907777) : WindowThrough 4294967296 1195725471875019 :=
  single_window_step p75 ⟨597860588453861,by decide⟩ (by decide) prev
private def data76 : List (ℕ × ℕ) := [(17817688,3),(17817703,3)]
private theorem part76 (prev : WindowThrough 4294967296 1195725471875019) : WindowThrough 4294967296 1195730102386689 :=
  gridWindow_sound (e:=25) data76 1195725471875019 prev (by decide +kernel)
private theorem p77 : Nat.Prime 1195730102386663 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 72379, 2753400163]},.lucas {root := 2, primeFactors := [2, 3, 4021]},.lucas {root := 2, primeFactors := [2, 3, 5, 67]},.lucas {root := 3, primeFactors := [2, 3, 19, 24152633]},.lucas {root := 3, primeFactors := [2, 7, 431297]},.lucas {root := 3, primeFactors := [2, 23, 293]}])
private theorem part77 (prev : WindowThrough 4294967296 1195730102386689) : WindowThrough 4294967296 1195734397353959 :=
  single_window_step p77 ⟨597865051193331,by decide⟩ (by decide) prev
private def data78 : List (ℕ × ℕ) := [(17817804,5),(17817867,7),(17817922,3),(17817979,3),(17818033,3),(17818090,3),(17818132,3),(17818189,3),(17818252,3),(17818314,5),(17818377,7),(17818419,5),(17818467,19),(17818507,3),(17818542,11)]
private theorem part78 (prev : WindowThrough 4294967296 1195734397353959) : WindowThrough 4294967296 1195786406723585 :=
  gridWindow_sound (e:=25) data78 1195734397353959 prev (by decide +kernel)
private theorem p79 : Nat.Prime 1195786406723533 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 13, 54833, 139793509]},.lucas {root := 3, primeFactors := [2, 23, 149]},.lucas {root := 2, primeFactors := [2, 3, 31, 229, 547]}])
private theorem part79 (prev : WindowThrough 4294967296 1195786406723585) : WindowThrough 4294967296 1195790701690829 :=
  single_window_step p79 ⟨597893203361766,by decide⟩ (by decide) prev
private def data80 : List (ℕ × ℕ) := [(17818668,5),(17818705,3),(17818762,3),(17818819,3),(17818837,3),(17818888,3),(17818942,3),(17818969,3),(17819020,3),(17819080,3),(17819143,3),(17819202,11),(17819265,11),(17819328,5),(17819382,13),(17819439,5),(17819487,13),(17819550,11),(17819607,7),(17819670,7),(17819689,3),(17819748,5),(17819788,3)]
private theorem part80 (prev : WindowThrough 4294967296 1195790701690829) : WindowThrough 4294967296 1195870024368129 :=
  gridWindow_sound (e:=25) data80 1195790701690829 prev (by decide +kernel)
private theorem p81 : Nat.Prime 1195870024368121 := by primality (cert := .witnesses [.lucas {root := 38, primeFactors := [2, 3, 5, 193, 51635147857]},.lucas {root := 5, primeFactors := [2, 3, 43, 1823, 13723]},.lucas {root := 5, primeFactors := [2, 911]},.lucas {root := 2, primeFactors := [2, 3, 2287]},.lucas {root := 19, primeFactors := [2, 3, 127]}])
private theorem part81 (prev : WindowThrough 4294967296 1195870024368129) : WindowThrough 4294967296 1195874319335417 :=
  single_window_step p81 ⟨597935012184060,by decide⟩ (by decide) prev
private def data82 : List (ℕ × ℕ) := [(17819899,3),(17819958,5),(17820018,5),(17820079,3),(17820139,3),(17820172,3)]
private theorem part82 (prev : WindowThrough 4294967296 1195874319335417) : WindowThrough 4294967296 1195895794171905 :=
  gridWindow_sound (e:=25) data82 1195874319335417 prev (by decide +kernel)
private theorem p83 : Nat.Prime 1195895794171889 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 74743487135743]},.lucas {root := 3, primeFactors := [2, 3, 12457247855957]},.lucas {root := 2, primeFactors := [2, 431, 7225781819]},.lucas {root := 2, primeFactors := [2, 53, 68167753]},.lucas {root := 5, primeFactors := [2, 3, 53, 53591]},.lucas {root := 13, primeFactors := [2, 5, 23, 233]}])
private theorem part83 (prev : WindowThrough 4294967296 1195895794171905) : WindowThrough 4294967296 1195900089139185 :=
  single_window_step p83 ⟨597947897085944,by decide⟩ (by decide) prev
private def data84 : List (ℕ × ℕ) := [(17820282,7),(17820333,5),(17820384,5),(17820432,11),(17820487,3),(17820547,3),(17820592,3)]
private theorem part84 (prev : WindowThrough 4294967296 1195900089139185) : WindowThrough 4294967296 1195923979894785 :=
  gridWindow_sound (e:=25) data84 1195900089139185 prev (by decide +kernel)
private theorem p85 : Nat.Prime 1195923979894771 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 5, 7, 1898292031579]},.lucas {root := 2, primeFactors := [2, 3, 105460668421]},.lucas {root := 17, primeFactors := [2, 3, 5, 1217, 1444271]},.lucas {root := 3, primeFactors := [2, 19]},.lucas {root := 11, primeFactors := [2, 5, 144427]},.lucas {root := 3, primeFactors := [2, 3, 24071]},.lucas {root := 11, primeFactors := [2, 5, 29, 83]}])
private theorem part85 (prev : WindowThrough 4294967296 1195923979894785) : WindowThrough 4294967296 1195928274862067 :=
  single_window_step p85 ⟨597961989947385,by decide⟩ (by decide) prev
private def data86 : List (ℕ × ℕ) := [(17820697,3),(17820735,13),(17820790,3),(17820837,11),(17820874,3),(17820928,3),(17820982,3),(17821030,3),(17821093,3),(17821153,3),(17821180,3),(17821237,3),(17821294,3),(17821332,7),(17821390,3),(17821435,3),(17821497,7),(17821554,5),(17821587,11),(17821633,3),(17821687,3),(17821747,3),(17821789,3),(17821849,3),(17821912,3),(17821939,3)]
private theorem part86 (prev : WindowThrough 4294967296 1195928274862067) : WindowThrough 4294967296 1196014375534593 :=
  gridWindow_sound (e:=25) data86 1195928274862067 prev (by decide +kernel)
private theorem p87 : Nat.Prime 1196014375534493 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 71, 3083, 1365980611]},.lucas {root := 2, primeFactors := [2, 23, 67]},.lucas {root := 12, primeFactors := [2, 3, 5, 5807, 7841]},.lucas {root := 5, primeFactors := [2, 2903]},.lucas {root := 5, primeFactors := [2, 1451]},.lucas {root := 2, primeFactors := [2, 5, 29]},.lucas {root := 12, primeFactors := [2, 5, 7]}])
private theorem part87 (prev : WindowThrough 4294967296 1196014375534593) : WindowThrough 4294967296 1196018670501789 :=
  single_window_step p87 ⟨598007187767246,by decide⟩ (by decide) prev
private def data88 : List (ℕ × ℕ) := [(17822049,5),(17822104,3),(17822157,7),(17822214,5),(17822269,3),(17822322,11),(17822367,7),(17822427,17),(17822487,7),(17822533,3),(17822589,5),(17822650,3),(17822713,3),(17822749,3)]
private theorem part88 (prev : WindowThrough 4294967296 1196018670501789) : WindowThrough 4294967296 1196068733714433 :=
  gridWindow_sound (e:=25) data88 1196018670501789 prev (by decide +kernel)
private theorem p89 : Nat.Prime 1196068733714417 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 41, 263, 653, 10616549]},.lucas {root := 2, primeFactors := [2, 47, 149, 379]}])
private theorem part89 (prev : WindowThrough 4294967296 1196068733714433) : WindowThrough 4294967296 1196073028681713 :=
  single_window_step p89 ⟨598034366857208,by decide⟩ (by decide) prev
private def data90 : List (ℕ × ℕ) := [(17822850,7),(17822890,3),(17822953,3),(17823015,11),(17823070,3),(17823087,13)]
private theorem part90 (prev : WindowThrough 4294967296 1196073028681713) : WindowThrough 4294967296 1196091416510465 :=
  gridWindow_sound (e:=25) data90 1196073028681713 prev (by decide +kernel)
private theorem p91 : Nat.Prime 1196091416510399 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 271, 1019033, 2165593]},.lucas {root := 3, primeFactors := [2, 7, 31, 587]},.lucas {root := 5, primeFactors := [2, 3, 11, 13, 631]}])
private theorem part91 (prev : WindowThrough 4294967296 1196091416510465) : WindowThrough 4294967296 1196095711477695 :=
  single_window_step p91 ⟨598045708255199,by decide⟩ (by decide) prev
private def data92 : List (ℕ × ℕ) := [(17823210,23),(17823270,7),(17823333,5),(17823390,7),(17823442,3),(17823487,3),(17823529,3),(17823574,3),(17823634,3),(17823694,3),(17823732,7)]
private theorem part92 (prev : WindowThrough 4294967296 1196095711477695) : WindowThrough 4294967296 1196134701727745 :=
  gridWindow_sound (e:=25) data92 1196095711477695 prev (by decide +kernel)
private theorem p93 : Nat.Prime 1196134701727741 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 263, 23473, 3229271]},.lucas {root := 5, primeFactors := [2, 3, 163]},.lucas {root := 11, primeFactors := [2, 5, 11, 31, 947]}])
private theorem part93 (prev : WindowThrough 4294967296 1196134701727745) : WindowThrough 4294967296 1196138996695037 :=
  single_window_step p93 ⟨598067350863870,by decide⟩ (by decide) prev
private def data94 : List (ℕ × ℕ) := [(17823859,3),(17823912,7),(17823949,3),(17824008,5),(17824020,7),(17824075,3),(17824137,11),(17824174,3)]
private theorem part94 (prev : WindowThrough 4294967296 1196138996695037) : WindowThrough 4294967296 1196164363845633 :=
  gridWindow_sound (e:=25) data94 1196138996695037 prev (by decide +kernel)
private theorem p95 : Nat.Prime 1196164363845601 := by primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2, 3, 5, 41, 3449, 1174847]},.lucas {root := 3, primeFactors := [2, 431]},.lucas {root := 5, primeFactors := [2, 19, 43, 719]}])
private theorem part95 (prev : WindowThrough 4294967296 1196164363845633) : WindowThrough 4294967296 1196168658812897 :=
  single_window_step p95 ⟨598082181922800,by decide⟩ (by decide) prev
private def data96 : List (ℕ × ℕ) := [(17824288,3),(17824323,5),(17824360,3),(17824414,3),(17824444,3),(17824495,3),(17824542,7),(17824597,3),(17824639,3),(17824702,3),(17824737,13),(17824782,7),(17824815,7),(17824870,3),(17824900,3),(17824960,3),(17825019,5),(17825047,3),(17825100,23)]
private theorem part96 (prev : WindowThrough 4294967296 1196168658812897) : WindowThrough 4294967296 1196226506653697 :=
  gridWindow_sound (e:=25) data96 1196168658812897 prev (by decide +kernel)
private theorem p97 : Nat.Prime 1196226506653687 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 3, 41, 103, 181, 701, 13781]},.lucas {root := 7, primeFactors := [2, 5, 13, 53]}])
private theorem part97 (prev : WindowThrough 4294967296 1196226506653697) : WindowThrough 4294967296 1196230801620983 :=
  single_window_step p97 ⟨598113253326843,by decide⟩ (by decide) prev
private def data98 : List (ℕ × ℕ) := [(17825215,3),(17825230,3)]
private theorem part98 (prev : WindowThrough 4294967296 1196230801620983) : WindowThrough 4294967296 1196235230806017 :=
  gridWindow_sound (e:=25) data98 1196230801620983 prev (by decide +kernel)
private theorem p99 : Nat.Prime 1196235230805977 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 43, 3477427996529]},.lucas {root := 3, primeFactors := [2, 227, 957441629]},.lucas {root := 3, primeFactors := [2, 11, 13, 1673849]},.lucas {root := 3, primeFactors := [2, 11, 23, 827]}])
private theorem part99 (prev : WindowThrough 4294967296 1196235230806017) : WindowThrough 4294967296 1196239525773273 :=
  single_window_step p99 ⟨598117615402988,by decide⟩ (by decide) prev
private def data100 : List (ℕ × ℕ) := [(17825353,3),(17825409,5)]
private theorem part100 (prev : WindowThrough 4294967296 1196239525773273) : WindowThrough 4294967296 1196247243292673 :=
  gridWindow_sound (e:=25) data100 1196239525773273 prev (by decide +kernel)
private theorem p101 : Nat.Prime 1196247243292667 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 293, 2041377548281]},.lucas {root := 13, primeFactors := [2, 3, 5, 7, 251, 269, 35993]},.lucas {root := 3, primeFactors := [2, 11, 409]}])
private theorem part101 (prev : WindowThrough 4294967296 1196247243292673) : WindowThrough 4294967296 1196251538259963 :=
  single_window_step p101 ⟨598123621646333,by decide⟩ (by decide) prev
private def data102 : List (ℕ × ℕ) := [(17825535,11),(17825565,17),(17825620,3),(17825683,3),(17825734,3),(17825782,3),(17825845,3),(17825887,3),(17825929,3),(17825964,5),(17826024,5),(17826055,3),(17826115,3),(17826169,3),(17826223,3),(17826235,3),(17826297,11),(17826337,3),(17826399,5),(17826439,3),(17826502,3),(17826517,3),(17826568,3),(17826613,3),(17826675,13),(17826729,5),(17826759,5),(17826795,11),(17826852,7),(17826894,5),(17826930,17),(17826993,5),(17827048,3),(17827110,17),(17827165,3),(17827225,3)]
private theorem part102 (prev : WindowThrough 4294967296 1196251538259963) : WindowThrough 4294967296 1196369112989697 :=
  gridWindow_sound (e:=25) data102 1196251538259963 prev (by decide +kernel)
private theorem p103 : Nat.Prime 1196369112989657 := by primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2, 131, 1141573581097]},.lucas {root := 7, primeFactors := [2, 3, 13, 6971, 524873]},.lucas {root := 2, primeFactors := [2, 5, 17, 41]},.lucas {root := 3, primeFactors := [2, 65609]},.lucas {root := 3, primeFactors := [2, 59, 139]}])
private theorem part103 (prev : WindowThrough 4294967296 1196369112989697) : WindowThrough 4294967296 1196373407956953 :=
  single_window_step p103 ⟨598184556494828,by decide⟩ (by decide) prev
private def data104 : List (ℕ × ℕ) := [(17827350,11),(17827378,3),(17827440,7),(17827492,3),(17827545,7),(17827603,3),(17827642,3),(17827698,5),(17827749,5),(17827810,3),(17827869,5),(17827918,3),(17827965,7),(17828019,5),(17828070,7),(17828127,13),(17828185,3),(17828202,29),(17828250,13),(17828313,5),(17828373,5),(17828422,3)]
private theorem part104 (prev : WindowThrough 4294967296 1196373407956953) : WindowThrough 4294967296 1196449442299905 :=
  gridWindow_sound (e:=25) data104 1196373407956953 prev (by decide +kernel)
private theorem p105 : Nat.Prime 1196449442299873 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 17, 244372843607]},.lucas {root := 5, primeFactors := [2, 108929, 1121707]},.lucas {root := 3, primeFactors := [2, 23, 37]},.lucas {root := 11, primeFactors := [2, 3, 101, 617]}])
private theorem part105 (prev : WindowThrough 4294967296 1196449442299905) : WindowThrough 4294967296 1196453737267169 :=
  single_window_step p105 ⟨598224721149936,by decide⟩ (by decide) prev
private def data106 : List (ℕ × ℕ) := [(17828545,3),(17828605,3),(17828668,3),(17828722,3),(17828763,5),(17828818,3),(17828878,3),(17828904,5),(17828967,11),(17828997,7)]
private theorem part106 (prev : WindowThrough 4294967296 1196453737267169) : WindowThrough 4294967296 1196488029896705 :=
  gridWindow_sound (e:=25) data106 1196453737267169 prev (by decide +kernel)
private theorem p107 : Nat.Prime 1196488029896617 := by primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2, 3, 17, 12569, 233317583]},.lucas {root := 3, primeFactors := [2, 1571]},.lucas {root := 2, primeFactors := [2, 5, 157]},.lucas {root := 5, primeFactors := [2, 116658791]},.lucas {root := 7, primeFactors := [2, 5, 11665879]},.lucas {root := 3, primeFactors := [2, 3, 7, 37, 7507]},.lucas {root := 2, primeFactors := [2, 3, 139]}])
private theorem part107 (prev : WindowThrough 4294967296 1196488029896705) : WindowThrough 4294967296 1196492324863913 :=
  single_window_step p107 ⟨598244014948308,by decide⟩ (by decide) prev
private def data108 : List (ℕ × ℕ) := [(17829118,3),(17829168,5),(17829223,3),(17829253,3)]
private theorem part108 (prev : WindowThrough 4294967296 1196492324863913) : WindowThrough 4294967296 1196505209765889 :=
  gridWindow_sound (e:=25) data108 1196492324863913 prev (by decide +kernel)
private theorem p109 : Nat.Prime 1196505209765869 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 99708767480489]},.lucas {root := 3, primeFactors := [2, 12463595935061]},.lucas {root := 2, primeFactors := [2, 5, 711041, 876433]},.lucas {root := 3, primeFactors := [2, 5, 11, 101]},.lucas {root := 7, primeFactors := [2, 3, 19, 31]}])
private theorem part109 (prev : WindowThrough 4294967296 1196505209765889) : WindowThrough 4294967296 1196509504733165 :=
  single_window_step p109 ⟨598252604882934,by decide⟩ (by decide) prev
private def data110 : List (ℕ × ℕ) := [(17829375,7),(17829429,5),(17829483,5),(17829520,3),(17829582,7)]
private theorem part110 (prev : WindowThrough 4294967296 1196509504733165) : WindowThrough 4294967296 1196527288582145 :=
  gridWindow_sound (e:=25) data110 1196509504733165 prev (by decide +kernel)
private theorem p111 : Nat.Prime 1196527288582123 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 3, 7, 41, 167, 3527, 168527]},.lucas {root := 5, primeFactors := [2, 41, 43]},.lucas {root := 5, primeFactors := [2, 84263]},.lucas {root := 5, primeFactors := [2, 42131]},.lucas {root := 2, primeFactors := [2, 5, 11, 383]}])
private theorem part111 (prev : WindowThrough 4294967296 1196527288582145) : WindowThrough 4294967296 1196531583549419 :=
  single_window_step p111 ⟨598263644291061,by decide⟩ (by decide) prev
private def data112 : List (ℕ × ℕ) := [(17829709,3),(17829765,11),(17829819,5),(17829870,11),(17829898,3),(17829937,3)]
private theorem part112 (prev : WindowThrough 4294967296 1196531583549419) : WindowThrough 4294967296 1196551112228865 :=
  gridWindow_sound (e:=25) data112 1196531583549419 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1193085811818497) : WindowThrough 4294967296 1196551112228865 := part112 (part111 (part110 (part109 (part108 (part107 (part106 (part105 (part104 (part103 (part102 (part101 (part100 (part99 (part98 (part97 (part96 (part95 (part94 (part93 (part92 (part91 (part90 (part89 (part88 (part87 (part86 (part85 (part84 (part83 (part82 (part81 (part80 (part79 (part78 (part77 (part76 (part75 (part74 (part73 (part72 (part71 (part70 (part69 (part68 (part67 (part66 (part65 (part64 (part63 (part62 (part61 (part60 (part59 (part58 (part57 (part56 (part55 (part54 (part53 (part52 (part51 (part50 (part49 (part48 (part47 (part46 (part45 (part44 (part43 (part42 (part41 (part40 (part39 (part38 (part37 (part36 (part35 (part34 (part33 (part32 (part31 (part30 (part29 (part28 (part27 (part26 (part25 (part24 (part23 (part22 (part21 (part20 (part19 (part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end R32S0Four.Narrow16Anchors052
