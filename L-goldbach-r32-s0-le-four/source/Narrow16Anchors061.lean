import NarrowWindowGlue
import Mathlib.Tactic.Primality
namespace R32S0Four.Narrow16Anchors061
set_option maxRecDepth 4096
private def data0 : List (ℕ × ℕ) := [(18247729,3)]
private theorem part0 (prev : WindowThrough 4294967296 1224585638838273) : WindowThrough 4294967296 1224588658737153 :=
  gridWindow_sound (e:=25) data0 1224585638838273 prev (by decide +kernel)
private theorem p1 : Nat.Prime 1224588658737133 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 13, 23, 2549, 5669, 7873]},.lucas {root := 2, primeFactors := [2, 7, 13]},.lucas {root := 3, primeFactors := [2, 13, 109]},.lucas {root := 5, primeFactors := [2, 3, 41]}])
private theorem part1 (prev : WindowThrough 4294967296 1224588658737153) : WindowThrough 4294967296 1224592953704429 :=
  single_window_step p1 ⟨612294329368566,by decide⟩ (by decide) prev
private def data2 : List (ℕ × ℕ) := [(18247854,5),(18247912,3),(18247975,3),(18248028,5),(18248085,13),(18248143,3),(18248157,7),(18248215,3),(18248278,3),(18248329,3),(18248367,7),(18248395,3)]
private theorem part2 (prev : WindowThrough 4294967296 1224592953704429) : WindowThrough 4294967296 1224633353240577 :=
  gridWindow_sound (e:=25) data2 1224592953704429 prev (by decide +kernel)
private theorem p3 : Nat.Prime 1224633353240519 := by primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2, 13, 41, 32569, 35273167]},.lucas {root := 7, primeFactors := [2, 3, 23, 59]},.lucas {root := 3, primeFactors := [2, 3, 2383, 2467]},.lucas {root := 5, primeFactors := [2, 3, 397]},.lucas {root := 2, primeFactors := [2, 3, 137]}])
private theorem part3 (prev : WindowThrough 4294967296 1224633353240577) : WindowThrough 4294967296 1224637648207815 :=
  single_window_step p3 ⟨612316676620259,by decide⟩ (by decide) prev
private def data4 : List (ℕ × ℕ) := [(18248505,19),(18248563,3),(18248608,3),(18248664,5),(18248713,3),(18248770,3),(18248820,13),(18248868,5),(18248917,3),(18248958,5)]
private theorem part4 (prev : WindowThrough 4294967296 1224637648207815) : WindowThrough 4294967296 1224671135531009 :=
  gridWindow_sound (e:=25) data4 1224637648207815 prev (by decide +kernel)
private theorem p5 : Nat.Prime 1224671135530967 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 23, 151, 176313149371]},.lucas {root := 2, primeFactors := [2, 3, 5, 4363, 449011]},.lucas {root := 2, primeFactors := [2, 3, 727]},.lucas {root := 2, primeFactors := [2, 3, 5, 1663]},.lucas {root := 3, primeFactors := [2, 3, 277]}])
private theorem part5 (prev : WindowThrough 4294967296 1224671135531009) : WindowThrough 4294967296 1224675430498263 :=
  single_window_step p5 ⟨612335567765483,by decide⟩ (by decide) prev
private def data6 : List (ℕ × ℕ) := [(18249070,3),(18249118,3),(18249175,3),(18249235,3),(18249297,7),(18249330,7),(18249375,7),(18249433,3),(18249480,7),(18249528,5),(18249582,7),(18249639,5),(18249687,7),(18249745,3),(18249807,17),(18249837,7)]
private theorem part6 (prev : WindowThrough 4294967296 1224675430498263) : WindowThrough 4294967296 1224730124222465 :=
  gridWindow_sound (e:=25) data6 1224675430498263 prev (by decide +kernel)
private theorem p7 : Nat.Prime 1224730124222461 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 5, 1741, 2837, 4132673]},.lucas {root := 2, primeFactors := [2, 3, 5, 29]},.lucas {root := 2, primeFactors := [2, 709]},.lucas {root := 3, primeFactors := [2, 31, 2083]},.lucas {root := 2, primeFactors := [2, 3, 347]}])
private theorem part7 (prev : WindowThrough 4294967296 1224730124222465) : WindowThrough 4294967296 1224734419189757 :=
  single_window_step p7 ⟨612365062111230,by decide⟩ (by decide) prev
private def data8 : List (ℕ × ℕ) := [(18249924,5),(18249984,5),(18250039,3),(18250075,3),(18250137,7),(18250192,3),(18250255,3),(18250312,3),(18250374,5),(18250435,3),(18250474,3)]
private theorem part8 (prev : WindowThrough 4294967296 1224734419189757) : WindowThrough 4294967296 1224772872568833 :=
  gridWindow_sound (e:=25) data8 1224734419189757 prev (by decide +kernel)
private theorem p9 : Nat.Prime 1224772872568823 := by primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2, 23, 2760889, 9643813]},.lucas {root := 7, primeFactors := [2, 3, 13, 8849]},.lucas {root := 3, primeFactors := [2, 7, 79]},.lucas {root := 2, primeFactors := [2, 3, 803651]},.lucas {root := 2, primeFactors := [2, 5, 16073]},.lucas {root := 3, primeFactors := [2, 7, 41]}])
private theorem part9 (prev : WindowThrough 4294967296 1224772872568833) : WindowThrough 4294967296 1224777167536119 :=
  single_window_step p9 ⟨612386436284411,by decide⟩ (by decide) prev
private def data10 : List (ℕ × ℕ) := [(18250554,5),(18250605,13),(18250668,5),(18250719,5),(18250767,7),(18250828,3),(18250842,7),(18250903,3),(18250960,3),(18251010,7),(18251064,5),(18251097,7),(18251160,7),(18251220,7),(18251278,3),(18251337,11),(18251373,5),(18251424,5),(18251479,3),(18251515,3),(18251572,3),(18251632,3),(18251694,5),(18251737,3),(18251794,3),(18251832,7),(18251883,5),(18251920,3),(18251968,3),(18251985,7)]
private theorem part10 (prev : WindowThrough 4294967296 1224777167536119) : WindowThrough 4294967296 1224874274062337 :=
  gridWindow_sound (e:=25) data10 1224777167536119 prev (by decide +kernel)
private theorem p11 : Nat.Prime 1224874274062331 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 5, 1637, 71647, 1044347]},.lucas {root := 2, primeFactors := [2, 409]},.lucas {root := 3, primeFactors := [2, 3, 11941]},.lucas {root := 10, primeFactors := [2, 3, 5, 199]},.lucas {root := 2, primeFactors := [2, 113, 4621]},.lucas {root := 2, primeFactors := [2, 3, 5, 7, 11]}])
private theorem part11 (prev : WindowThrough 4294967296 1224874274062337) : WindowThrough 4294967296 1224878569029627 :=
  single_window_step p11 ⟨612437137031165,by decide⟩ (by decide) prev
private def data12 : List (ℕ × ℕ) := [(18252100,3),(18252145,3),(18252205,3),(18252252,7),(18252313,3),(18252345,11),(18252387,13),(18252450,13),(18252472,3),(18252532,3),(18252573,5),(18252634,3),(18252684,5),(18252747,19),(18252760,3)]
private theorem part12 (prev : WindowThrough 4294967296 1224878569029627) : WindowThrough 4294967296 1224926283431937 :=
  gridWindow_sound (e:=25) data12 1224878569029627 prev (by decide +kernel)
private theorem p13 : Nat.Prime 1224926283431881 := by primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2, 3, 5, 29, 8429, 13919813]},.lucas {root := 2, primeFactors := [2, 7, 43]},.lucas {root := 2, primeFactors := [2, 439, 7927]},.lucas {root := 3, primeFactors := [2, 3, 1321]},.lucas {root := 13, primeFactors := [2, 3, 5, 11]}])
private theorem part13 (prev : WindowThrough 4294967296 1224926283431937) : WindowThrough 4294967296 1224930578399177 :=
  single_window_step p13 ⟨612463141715940,by decide⟩ (by decide) prev
private def data14 : List (ℕ × ℕ) := [(18252885,11),(18252940,3),(18252997,3),(18253035,7),(18253092,7),(18253143,5)]
private theorem part14 (prev : WindowThrough 4294967296 1224930578399177) : WindowThrough 4294967296 1224951986126849 :=
  gridWindow_sound (e:=25) data14 1224930578399177 prev (by decide +kernel)
private theorem p15 : Nat.Prime 1224951986126831 := by primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2, 5, 13, 19, 27539, 18008351]},.lucas {root := 2, primeFactors := [2, 7, 281]},.lucas {root := 7, primeFactors := [2, 5, 360167]},.lucas {root := 5, primeFactors := [2, 101, 1783]},.lucas {root := 10, primeFactors := [2, 3, 11]}])
private theorem part15 (prev : WindowThrough 4294967296 1224951986126849) : WindowThrough 4294967296 1224956281094127 :=
  single_window_step p15 ⟨612475993063415,by decide⟩ (by decide) prev
private def data16 : List (ℕ × ℕ) := [(18253228,3)]
private theorem part16 (prev : WindowThrough 4294967296 1224956281094127) : WindowThrough 4294967296 1224957690380289 :=
  gridWindow_sound (e:=25) data16 1224956281094127 prev (by decide +kernel)
private theorem p17 : Nat.Prime 1224957690380197 := by primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2, 3, 2137, 15922602953]},.lucas {root := 10, primeFactors := [2, 3, 89]},.lucas {root := 3, primeFactors := [2, 5477, 363397]},.lucas {root := 2, primeFactors := [2, 37]},.lucas {root := 6, primeFactors := [2, 3, 11, 2753]},.lucas {root := 3, primeFactors := [2, 43]}])
private theorem part17 (prev : WindowThrough 4294967296 1224957690380289) : WindowThrough 4294967296 1224961985347493 :=
  single_window_step p17 ⟨612478845190098,by decide⟩ (by decide) prev
private def data18 : List (ℕ × ℕ) := [(18253347,11),(18253399,3),(18253419,5),(18253479,5),(18253512,7),(18253573,3),(18253617,7),(18253665,7),(18253722,7),(18253783,3),(18253825,3),(18253887,7)]
private theorem part18 (prev : WindowThrough 4294967296 1224961985347493) : WindowThrough 4294967296 1225001915121665 :=
  gridWindow_sound (e:=25) data18 1224961985347493 prev (by decide +kernel)
theorem step (prev : WindowThrough 4294967296 1224585638838273) : WindowThrough 4294967296 1225001915121665 := part18 (part17 (part16 (part15 (part14 (part13 (part12 (part11 (part10 (part9 (part8 (part7 (part6 (part5 (part4 (part3 (part2 (part1 (part0 (prev)))))))))))))))))))
end R32S0Four.Narrow16Anchors061
