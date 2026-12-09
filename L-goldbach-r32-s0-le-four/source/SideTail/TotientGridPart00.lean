module

public import SideTail.Totient

@[expose] public section
namespace GoldbachEnergy.TailGrid
set_option maxRecDepth 5000
theorem step {p m u w v : Nat} (hp : p.Prime) (he : p*m=u) (hm : m.totient=w)
    (hv : timesPhi p m w = v) : u.totient = v := by
  rw [← he, ← timesPhi_eq hp, hm, hv]
def Covered (lo hi : Nat) := ∀ m, lo ≤ m → m < hi → ok (2*m) (2*m).totient = true
theorem singleton {i : Nat} (h : ok (2*i) (2*i).totient = true) : Covered i (i+1) := by
  intro m h1 h2; have : m = i := by omega
  exact this ▸ h
theorem pair {l m r : Nat} (a : Covered l m) (b : Covered m r) : Covered l r := by
  intro j hj hk; by_cases h : j < m
  · exact a j hj h
  · exact b j (by omega) hk
theorem phi1 : Nat.totient 1 = 1 := Nat.totient_one
theorem phi2 : Nat.totient 2 = 1 := step (p := 2) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem cell1 : Covered 1 2 := singleton (i := 1) (by rw [show 2*1 = 2 by decide, phi2]; decide +kernel)
theorem phi4 : Nat.totient 4 = 2 := step (p := 2) (m := 2) (by decide +kernel) (by decide) phi2 (by decide +kernel)
theorem cell2 : Covered 2 3 := singleton (i := 2) (by rw [show 2*2 = 4 by decide, phi4]; decide +kernel)
theorem grid1x3 : Covered 1 3 := pair cell1 cell2
theorem phi3 : Nat.totient 3 = 2 := step (p := 3) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi6 : Nat.totient 6 = 2 := step (p := 2) (m := 3) (by decide +kernel) (by decide) phi3 (by decide +kernel)
theorem cell3 : Covered 3 4 := singleton (i := 3) (by rw [show 2*3 = 6 by decide, phi6]; decide +kernel)
theorem phi8 : Nat.totient 8 = 4 := step (p := 2) (m := 4) (by decide +kernel) (by decide) phi4 (by decide +kernel)
theorem cell4 : Covered 4 5 := singleton (i := 4) (by rw [show 2*4 = 8 by decide, phi8]; decide +kernel)
theorem grid3x5 : Covered 3 5 := pair cell3 cell4
theorem grid1x5 : Covered 1 5 := pair grid1x3 grid3x5
theorem phi5 : Nat.totient 5 = 4 := step (p := 5) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi10 : Nat.totient 10 = 4 := step (p := 2) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem cell5 : Covered 5 6 := singleton (i := 5) (by rw [show 2*5 = 10 by decide, phi10]; decide +kernel)
theorem phi12 : Nat.totient 12 = 4 := step (p := 2) (m := 6) (by decide +kernel) (by decide) phi6 (by decide +kernel)
theorem cell6 : Covered 6 7 := singleton (i := 6) (by rw [show 2*6 = 12 by decide, phi12]; decide +kernel)
theorem grid5x7 : Covered 5 7 := pair cell5 cell6
theorem phi7 : Nat.totient 7 = 6 := step (p := 7) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi14 : Nat.totient 14 = 6 := step (p := 2) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem cell7 : Covered 7 8 := singleton (i := 7) (by rw [show 2*7 = 14 by decide, phi14]; decide +kernel)
theorem phi16 : Nat.totient 16 = 8 := step (p := 2) (m := 8) (by decide +kernel) (by decide) phi8 (by decide +kernel)
theorem cell8 : Covered 8 9 := singleton (i := 8) (by rw [show 2*8 = 16 by decide, phi16]; decide +kernel)
theorem phi9 : Nat.totient 9 = 6 := step (p := 3) (m := 3) (by decide +kernel) (by decide) phi3 (by decide +kernel)
theorem phi18 : Nat.totient 18 = 6 := step (p := 2) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem cell9 : Covered 9 10 := singleton (i := 9) (by rw [show 2*9 = 18 by decide, phi18]; decide +kernel)
theorem grid8x10 : Covered 8 10 := pair cell8 cell9
theorem grid7x10 : Covered 7 10 := pair cell7 grid8x10
theorem grid5x10 : Covered 5 10 := pair grid5x7 grid7x10
theorem grid1x10 : Covered 1 10 := pair grid1x5 grid5x10
theorem phi20 : Nat.totient 20 = 8 := step (p := 2) (m := 10) (by decide +kernel) (by decide) phi10 (by decide +kernel)
theorem cell10 : Covered 10 11 := singleton (i := 10) (by rw [show 2*10 = 20 by decide, phi20]; decide +kernel)
theorem phi11 : Nat.totient 11 = 10 := step (p := 11) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi22 : Nat.totient 22 = 10 := step (p := 2) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem cell11 : Covered 11 12 := singleton (i := 11) (by rw [show 2*11 = 22 by decide, phi22]; decide +kernel)
theorem grid10x12 : Covered 10 12 := pair cell10 cell11
theorem phi24 : Nat.totient 24 = 8 := step (p := 2) (m := 12) (by decide +kernel) (by decide) phi12 (by decide +kernel)
theorem cell12 : Covered 12 13 := singleton (i := 12) (by rw [show 2*12 = 24 by decide, phi24]; decide +kernel)
theorem phi13 : Nat.totient 13 = 12 := step (p := 13) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi26 : Nat.totient 26 = 12 := step (p := 2) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem cell13 : Covered 13 14 := singleton (i := 13) (by rw [show 2*13 = 26 by decide, phi26]; decide +kernel)
theorem grid12x14 : Covered 12 14 := pair cell12 cell13
theorem grid10x14 : Covered 10 14 := pair grid10x12 grid12x14
theorem phi28 : Nat.totient 28 = 12 := step (p := 2) (m := 14) (by decide +kernel) (by decide) phi14 (by decide +kernel)
theorem cell14 : Covered 14 15 := singleton (i := 14) (by rw [show 2*14 = 28 by decide, phi28]; decide +kernel)
theorem phi15 : Nat.totient 15 = 8 := step (p := 3) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem phi30 : Nat.totient 30 = 8 := step (p := 2) (m := 15) (by decide +kernel) (by decide) phi15 (by decide +kernel)
theorem cell15 : Covered 15 16 := singleton (i := 15) (by rw [show 2*15 = 30 by decide, phi30]; decide +kernel)
theorem grid14x16 : Covered 14 16 := pair cell14 cell15
theorem phi32 : Nat.totient 32 = 16 := step (p := 2) (m := 16) (by decide +kernel) (by decide) phi16 (by decide +kernel)
theorem cell16 : Covered 16 17 := singleton (i := 16) (by rw [show 2*16 = 32 by decide, phi32]; decide +kernel)
theorem phi17 : Nat.totient 17 = 16 := step (p := 17) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi34 : Nat.totient 34 = 16 := step (p := 2) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem cell17 : Covered 17 18 := singleton (i := 17) (by rw [show 2*17 = 34 by decide, phi34]; decide +kernel)
theorem phi36 : Nat.totient 36 = 12 := step (p := 2) (m := 18) (by decide +kernel) (by decide) phi18 (by decide +kernel)
theorem cell18 : Covered 18 19 := singleton (i := 18) (by rw [show 2*18 = 36 by decide, phi36]; decide +kernel)
theorem grid17x19 : Covered 17 19 := pair cell17 cell18
theorem grid16x19 : Covered 16 19 := pair cell16 grid17x19
theorem grid14x19 : Covered 14 19 := pair grid14x16 grid16x19
theorem grid10x19 : Covered 10 19 := pair grid10x14 grid14x19
theorem grid1x19 : Covered 1 19 := pair grid1x10 grid10x19
theorem phi19 : Nat.totient 19 = 18 := step (p := 19) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi38 : Nat.totient 38 = 18 := step (p := 2) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem cell19 : Covered 19 20 := singleton (i := 19) (by rw [show 2*19 = 38 by decide, phi38]; decide +kernel)
theorem phi40 : Nat.totient 40 = 16 := step (p := 2) (m := 20) (by decide +kernel) (by decide) phi20 (by decide +kernel)
theorem cell20 : Covered 20 21 := singleton (i := 20) (by rw [show 2*20 = 40 by decide, phi40]; decide +kernel)
theorem grid19x21 : Covered 19 21 := pair cell19 cell20
theorem phi21 : Nat.totient 21 = 12 := step (p := 3) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi42 : Nat.totient 42 = 12 := step (p := 2) (m := 21) (by decide +kernel) (by decide) phi21 (by decide +kernel)
theorem cell21 : Covered 21 22 := singleton (i := 21) (by rw [show 2*21 = 42 by decide, phi42]; decide +kernel)
theorem phi44 : Nat.totient 44 = 20 := step (p := 2) (m := 22) (by decide +kernel) (by decide) phi22 (by decide +kernel)
theorem cell22 : Covered 22 23 := singleton (i := 22) (by rw [show 2*22 = 44 by decide, phi44]; decide +kernel)
theorem grid21x23 : Covered 21 23 := pair cell21 cell22
theorem grid19x23 : Covered 19 23 := pair grid19x21 grid21x23
theorem phi23 : Nat.totient 23 = 22 := step (p := 23) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi46 : Nat.totient 46 = 22 := step (p := 2) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem cell23 : Covered 23 24 := singleton (i := 23) (by rw [show 2*23 = 46 by decide, phi46]; decide +kernel)
theorem phi48 : Nat.totient 48 = 16 := step (p := 2) (m := 24) (by decide +kernel) (by decide) phi24 (by decide +kernel)
theorem cell24 : Covered 24 25 := singleton (i := 24) (by rw [show 2*24 = 48 by decide, phi48]; decide +kernel)
theorem grid23x25 : Covered 23 25 := pair cell23 cell24
theorem phi25 : Nat.totient 25 = 20 := step (p := 5) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem phi50 : Nat.totient 50 = 20 := step (p := 2) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
theorem cell25 : Covered 25 26 := singleton (i := 25) (by rw [show 2*25 = 50 by decide, phi50]; decide +kernel)
theorem phi52 : Nat.totient 52 = 24 := step (p := 2) (m := 26) (by decide +kernel) (by decide) phi26 (by decide +kernel)
theorem cell26 : Covered 26 27 := singleton (i := 26) (by rw [show 2*26 = 52 by decide, phi52]; decide +kernel)
theorem phi27 : Nat.totient 27 = 18 := step (p := 3) (m := 9) (by decide +kernel) (by decide) phi9 (by decide +kernel)
theorem phi54 : Nat.totient 54 = 18 := step (p := 2) (m := 27) (by decide +kernel) (by decide) phi27 (by decide +kernel)
theorem cell27 : Covered 27 28 := singleton (i := 27) (by rw [show 2*27 = 54 by decide, phi54]; decide +kernel)
theorem grid26x28 : Covered 26 28 := pair cell26 cell27
theorem grid25x28 : Covered 25 28 := pair cell25 grid26x28
theorem grid23x28 : Covered 23 28 := pair grid23x25 grid25x28
theorem grid19x28 : Covered 19 28 := pair grid19x23 grid23x28
theorem phi56 : Nat.totient 56 = 24 := step (p := 2) (m := 28) (by decide +kernel) (by decide) phi28 (by decide +kernel)
theorem cell28 : Covered 28 29 := singleton (i := 28) (by rw [show 2*28 = 56 by decide, phi56]; decide +kernel)
theorem phi29 : Nat.totient 29 = 28 := step (p := 29) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi58 : Nat.totient 58 = 28 := step (p := 2) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem cell29 : Covered 29 30 := singleton (i := 29) (by rw [show 2*29 = 58 by decide, phi58]; decide +kernel)
theorem grid28x30 : Covered 28 30 := pair cell28 cell29
theorem phi60 : Nat.totient 60 = 16 := step (p := 2) (m := 30) (by decide +kernel) (by decide) phi30 (by decide +kernel)
theorem cell30 : Covered 30 31 := singleton (i := 30) (by rw [show 2*30 = 60 by decide, phi60]; decide +kernel)
theorem phi31 : Nat.totient 31 = 30 := step (p := 31) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi62 : Nat.totient 62 = 30 := step (p := 2) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem cell31 : Covered 31 32 := singleton (i := 31) (by rw [show 2*31 = 62 by decide, phi62]; decide +kernel)
theorem grid30x32 : Covered 30 32 := pair cell30 cell31
theorem grid28x32 : Covered 28 32 := pair grid28x30 grid30x32
theorem phi64 : Nat.totient 64 = 32 := step (p := 2) (m := 32) (by decide +kernel) (by decide) phi32 (by decide +kernel)
theorem cell32 : Covered 32 33 := singleton (i := 32) (by rw [show 2*32 = 64 by decide, phi64]; decide +kernel)
theorem phi33 : Nat.totient 33 = 20 := step (p := 3) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi66 : Nat.totient 66 = 20 := step (p := 2) (m := 33) (by decide +kernel) (by decide) phi33 (by decide +kernel)
theorem cell33 : Covered 33 34 := singleton (i := 33) (by rw [show 2*33 = 66 by decide, phi66]; decide +kernel)
theorem grid32x34 : Covered 32 34 := pair cell32 cell33
theorem phi68 : Nat.totient 68 = 32 := step (p := 2) (m := 34) (by decide +kernel) (by decide) phi34 (by decide +kernel)
theorem cell34 : Covered 34 35 := singleton (i := 34) (by rw [show 2*34 = 68 by decide, phi68]; decide +kernel)
theorem phi35 : Nat.totient 35 = 24 := step (p := 5) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi70 : Nat.totient 70 = 24 := step (p := 2) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem cell35 : Covered 35 36 := singleton (i := 35) (by rw [show 2*35 = 70 by decide, phi70]; decide +kernel)
theorem phi72 : Nat.totient 72 = 24 := step (p := 2) (m := 36) (by decide +kernel) (by decide) phi36 (by decide +kernel)
theorem cell36 : Covered 36 37 := singleton (i := 36) (by rw [show 2*36 = 72 by decide, phi72]; decide +kernel)
theorem grid35x37 : Covered 35 37 := pair cell35 cell36
theorem grid34x37 : Covered 34 37 := pair cell34 grid35x37
theorem grid32x37 : Covered 32 37 := pair grid32x34 grid34x37
theorem grid28x37 : Covered 28 37 := pair grid28x32 grid32x37
theorem grid19x37 : Covered 19 37 := pair grid19x28 grid28x37
theorem grid1x37 : Covered 1 37 := pair grid1x19 grid19x37
theorem phi37 : Nat.totient 37 = 36 := step (p := 37) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi74 : Nat.totient 74 = 36 := step (p := 2) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem cell37 : Covered 37 38 := singleton (i := 37) (by rw [show 2*37 = 74 by decide, phi74]; decide +kernel)
theorem phi76 : Nat.totient 76 = 36 := step (p := 2) (m := 38) (by decide +kernel) (by decide) phi38 (by decide +kernel)
theorem cell38 : Covered 38 39 := singleton (i := 38) (by rw [show 2*38 = 76 by decide, phi76]; decide +kernel)
theorem grid37x39 : Covered 37 39 := pair cell37 cell38
theorem phi39 : Nat.totient 39 = 24 := step (p := 3) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi78 : Nat.totient 78 = 24 := step (p := 2) (m := 39) (by decide +kernel) (by decide) phi39 (by decide +kernel)
theorem cell39 : Covered 39 40 := singleton (i := 39) (by rw [show 2*39 = 78 by decide, phi78]; decide +kernel)
theorem phi80 : Nat.totient 80 = 32 := step (p := 2) (m := 40) (by decide +kernel) (by decide) phi40 (by decide +kernel)
theorem cell40 : Covered 40 41 := singleton (i := 40) (by rw [show 2*40 = 80 by decide, phi80]; decide +kernel)
theorem grid39x41 : Covered 39 41 := pair cell39 cell40
theorem grid37x41 : Covered 37 41 := pair grid37x39 grid39x41
theorem phi41 : Nat.totient 41 = 40 := step (p := 41) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi82 : Nat.totient 82 = 40 := step (p := 2) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem cell41 : Covered 41 42 := singleton (i := 41) (by rw [show 2*41 = 82 by decide, phi82]; decide +kernel)
theorem phi84 : Nat.totient 84 = 24 := step (p := 2) (m := 42) (by decide +kernel) (by decide) phi42 (by decide +kernel)
theorem cell42 : Covered 42 43 := singleton (i := 42) (by rw [show 2*42 = 84 by decide, phi84]; decide +kernel)
theorem grid41x43 : Covered 41 43 := pair cell41 cell42
theorem phi43 : Nat.totient 43 = 42 := step (p := 43) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi86 : Nat.totient 86 = 42 := step (p := 2) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem cell43 : Covered 43 44 := singleton (i := 43) (by rw [show 2*43 = 86 by decide, phi86]; decide +kernel)
theorem phi88 : Nat.totient 88 = 40 := step (p := 2) (m := 44) (by decide +kernel) (by decide) phi44 (by decide +kernel)
theorem cell44 : Covered 44 45 := singleton (i := 44) (by rw [show 2*44 = 88 by decide, phi88]; decide +kernel)
theorem phi45 : Nat.totient 45 = 24 := step (p := 3) (m := 15) (by decide +kernel) (by decide) phi15 (by decide +kernel)
theorem phi90 : Nat.totient 90 = 24 := step (p := 2) (m := 45) (by decide +kernel) (by decide) phi45 (by decide +kernel)
theorem cell45 : Covered 45 46 := singleton (i := 45) (by rw [show 2*45 = 90 by decide, phi90]; decide +kernel)
theorem grid44x46 : Covered 44 46 := pair cell44 cell45
theorem grid43x46 : Covered 43 46 := pair cell43 grid44x46
theorem grid41x46 : Covered 41 46 := pair grid41x43 grid43x46
theorem grid37x46 : Covered 37 46 := pair grid37x41 grid41x46
theorem phi92 : Nat.totient 92 = 44 := step (p := 2) (m := 46) (by decide +kernel) (by decide) phi46 (by decide +kernel)
theorem cell46 : Covered 46 47 := singleton (i := 46) (by rw [show 2*46 = 92 by decide, phi92]; decide +kernel)
theorem phi47 : Nat.totient 47 = 46 := step (p := 47) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi94 : Nat.totient 94 = 46 := step (p := 2) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem cell47 : Covered 47 48 := singleton (i := 47) (by rw [show 2*47 = 94 by decide, phi94]; decide +kernel)
theorem grid46x48 : Covered 46 48 := pair cell46 cell47
theorem phi96 : Nat.totient 96 = 32 := step (p := 2) (m := 48) (by decide +kernel) (by decide) phi48 (by decide +kernel)
theorem cell48 : Covered 48 49 := singleton (i := 48) (by rw [show 2*48 = 96 by decide, phi96]; decide +kernel)
theorem phi49 : Nat.totient 49 = 42 := step (p := 7) (m := 7) (by decide +kernel) (by decide) phi7 (by decide +kernel)
theorem phi98 : Nat.totient 98 = 42 := step (p := 2) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem cell49 : Covered 49 50 := singleton (i := 49) (by rw [show 2*49 = 98 by decide, phi98]; decide +kernel)
theorem grid48x50 : Covered 48 50 := pair cell48 cell49
theorem grid46x50 : Covered 46 50 := pair grid46x48 grid48x50
theorem phi100 : Nat.totient 100 = 40 := step (p := 2) (m := 50) (by decide +kernel) (by decide) phi50 (by decide +kernel)
theorem cell50 : Covered 50 51 := singleton (i := 50) (by rw [show 2*50 = 100 by decide, phi100]; decide +kernel)
theorem phi51 : Nat.totient 51 = 32 := step (p := 3) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi102 : Nat.totient 102 = 32 := step (p := 2) (m := 51) (by decide +kernel) (by decide) phi51 (by decide +kernel)
theorem cell51 : Covered 51 52 := singleton (i := 51) (by rw [show 2*51 = 102 by decide, phi102]; decide +kernel)
theorem grid50x52 : Covered 50 52 := pair cell50 cell51
theorem phi104 : Nat.totient 104 = 48 := step (p := 2) (m := 52) (by decide +kernel) (by decide) phi52 (by decide +kernel)
theorem cell52 : Covered 52 53 := singleton (i := 52) (by rw [show 2*52 = 104 by decide, phi104]; decide +kernel)
theorem phi53 : Nat.totient 53 = 52 := step (p := 53) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi106 : Nat.totient 106 = 52 := step (p := 2) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem cell53 : Covered 53 54 := singleton (i := 53) (by rw [show 2*53 = 106 by decide, phi106]; decide +kernel)
theorem phi108 : Nat.totient 108 = 36 := step (p := 2) (m := 54) (by decide +kernel) (by decide) phi54 (by decide +kernel)
theorem cell54 : Covered 54 55 := singleton (i := 54) (by rw [show 2*54 = 108 by decide, phi108]; decide +kernel)
theorem grid53x55 : Covered 53 55 := pair cell53 cell54
theorem grid52x55 : Covered 52 55 := pair cell52 grid53x55
theorem grid50x55 : Covered 50 55 := pair grid50x52 grid52x55
theorem grid46x55 : Covered 46 55 := pair grid46x50 grid50x55
theorem grid37x55 : Covered 37 55 := pair grid37x46 grid46x55
theorem phi55 : Nat.totient 55 = 40 := step (p := 5) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi110 : Nat.totient 110 = 40 := step (p := 2) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem cell55 : Covered 55 56 := singleton (i := 55) (by rw [show 2*55 = 110 by decide, phi110]; decide +kernel)
theorem phi112 : Nat.totient 112 = 48 := step (p := 2) (m := 56) (by decide +kernel) (by decide) phi56 (by decide +kernel)
theorem cell56 : Covered 56 57 := singleton (i := 56) (by rw [show 2*56 = 112 by decide, phi112]; decide +kernel)
theorem grid55x57 : Covered 55 57 := pair cell55 cell56
theorem phi57 : Nat.totient 57 = 36 := step (p := 3) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi114 : Nat.totient 114 = 36 := step (p := 2) (m := 57) (by decide +kernel) (by decide) phi57 (by decide +kernel)
theorem cell57 : Covered 57 58 := singleton (i := 57) (by rw [show 2*57 = 114 by decide, phi114]; decide +kernel)
theorem phi116 : Nat.totient 116 = 56 := step (p := 2) (m := 58) (by decide +kernel) (by decide) phi58 (by decide +kernel)
theorem cell58 : Covered 58 59 := singleton (i := 58) (by rw [show 2*58 = 116 by decide, phi116]; decide +kernel)
theorem grid57x59 : Covered 57 59 := pair cell57 cell58
theorem grid55x59 : Covered 55 59 := pair grid55x57 grid57x59
theorem phi59 : Nat.totient 59 = 58 := step (p := 59) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi118 : Nat.totient 118 = 58 := step (p := 2) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem cell59 : Covered 59 60 := singleton (i := 59) (by rw [show 2*59 = 118 by decide, phi118]; decide +kernel)
theorem phi120 : Nat.totient 120 = 32 := step (p := 2) (m := 60) (by decide +kernel) (by decide) phi60 (by decide +kernel)
theorem cell60 : Covered 60 61 := singleton (i := 60) (by rw [show 2*60 = 120 by decide, phi120]; decide +kernel)
theorem grid59x61 : Covered 59 61 := pair cell59 cell60
theorem phi61 : Nat.totient 61 = 60 := step (p := 61) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi122 : Nat.totient 122 = 60 := step (p := 2) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem cell61 : Covered 61 62 := singleton (i := 61) (by rw [show 2*61 = 122 by decide, phi122]; decide +kernel)
theorem phi124 : Nat.totient 124 = 60 := step (p := 2) (m := 62) (by decide +kernel) (by decide) phi62 (by decide +kernel)
theorem cell62 : Covered 62 63 := singleton (i := 62) (by rw [show 2*62 = 124 by decide, phi124]; decide +kernel)
theorem phi63 : Nat.totient 63 = 36 := step (p := 3) (m := 21) (by decide +kernel) (by decide) phi21 (by decide +kernel)
theorem phi126 : Nat.totient 126 = 36 := step (p := 2) (m := 63) (by decide +kernel) (by decide) phi63 (by decide +kernel)
theorem cell63 : Covered 63 64 := singleton (i := 63) (by rw [show 2*63 = 126 by decide, phi126]; decide +kernel)
theorem grid62x64 : Covered 62 64 := pair cell62 cell63
theorem grid61x64 : Covered 61 64 := pair cell61 grid62x64
theorem grid59x64 : Covered 59 64 := pair grid59x61 grid61x64
theorem grid55x64 : Covered 55 64 := pair grid55x59 grid59x64
theorem phi128 : Nat.totient 128 = 64 := step (p := 2) (m := 64) (by decide +kernel) (by decide) phi64 (by decide +kernel)
theorem cell64 : Covered 64 65 := singleton (i := 64) (by rw [show 2*64 = 128 by decide, phi128]; decide +kernel)
theorem phi65 : Nat.totient 65 = 48 := step (p := 5) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi130 : Nat.totient 130 = 48 := step (p := 2) (m := 65) (by decide +kernel) (by decide) phi65 (by decide +kernel)
theorem cell65 : Covered 65 66 := singleton (i := 65) (by rw [show 2*65 = 130 by decide, phi130]; decide +kernel)
theorem grid64x66 : Covered 64 66 := pair cell64 cell65
theorem phi132 : Nat.totient 132 = 40 := step (p := 2) (m := 66) (by decide +kernel) (by decide) phi66 (by decide +kernel)
theorem cell66 : Covered 66 67 := singleton (i := 66) (by rw [show 2*66 = 132 by decide, phi132]; decide +kernel)
theorem phi67 : Nat.totient 67 = 66 := step (p := 67) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi134 : Nat.totient 134 = 66 := step (p := 2) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem cell67 : Covered 67 68 := singleton (i := 67) (by rw [show 2*67 = 134 by decide, phi134]; decide +kernel)
theorem grid66x68 : Covered 66 68 := pair cell66 cell67
theorem grid64x68 : Covered 64 68 := pair grid64x66 grid66x68
theorem phi136 : Nat.totient 136 = 64 := step (p := 2) (m := 68) (by decide +kernel) (by decide) phi68 (by decide +kernel)
theorem cell68 : Covered 68 69 := singleton (i := 68) (by rw [show 2*68 = 136 by decide, phi136]; decide +kernel)
theorem phi69 : Nat.totient 69 = 44 := step (p := 3) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi138 : Nat.totient 138 = 44 := step (p := 2) (m := 69) (by decide +kernel) (by decide) phi69 (by decide +kernel)
theorem cell69 : Covered 69 70 := singleton (i := 69) (by rw [show 2*69 = 138 by decide, phi138]; decide +kernel)
theorem grid68x70 : Covered 68 70 := pair cell68 cell69
theorem phi140 : Nat.totient 140 = 48 := step (p := 2) (m := 70) (by decide +kernel) (by decide) phi70 (by decide +kernel)
theorem cell70 : Covered 70 71 := singleton (i := 70) (by rw [show 2*70 = 140 by decide, phi140]; decide +kernel)
theorem phi71 : Nat.totient 71 = 70 := step (p := 71) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi142 : Nat.totient 142 = 70 := step (p := 2) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem cell71 : Covered 71 72 := singleton (i := 71) (by rw [show 2*71 = 142 by decide, phi142]; decide +kernel)
theorem phi144 : Nat.totient 144 = 48 := step (p := 2) (m := 72) (by decide +kernel) (by decide) phi72 (by decide +kernel)
theorem cell72 : Covered 72 73 := singleton (i := 72) (by rw [show 2*72 = 144 by decide, phi144]; decide +kernel)
theorem grid71x73 : Covered 71 73 := pair cell71 cell72
theorem grid70x73 : Covered 70 73 := pair cell70 grid71x73
theorem grid68x73 : Covered 68 73 := pair grid68x70 grid70x73
theorem grid64x73 : Covered 64 73 := pair grid64x68 grid68x73
theorem grid55x73 : Covered 55 73 := pair grid55x64 grid64x73
theorem grid37x73 : Covered 37 73 := pair grid37x55 grid55x73
theorem grid1x73 : Covered 1 73 := pair grid1x37 grid37x73
theorem phi73 : Nat.totient 73 = 72 := step (p := 73) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi146 : Nat.totient 146 = 72 := step (p := 2) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem cell73 : Covered 73 74 := singleton (i := 73) (by rw [show 2*73 = 146 by decide, phi146]; decide +kernel)
theorem phi148 : Nat.totient 148 = 72 := step (p := 2) (m := 74) (by decide +kernel) (by decide) phi74 (by decide +kernel)
theorem cell74 : Covered 74 75 := singleton (i := 74) (by rw [show 2*74 = 148 by decide, phi148]; decide +kernel)
theorem grid73x75 : Covered 73 75 := pair cell73 cell74
theorem phi75 : Nat.totient 75 = 40 := step (p := 3) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
theorem phi150 : Nat.totient 150 = 40 := step (p := 2) (m := 75) (by decide +kernel) (by decide) phi75 (by decide +kernel)
theorem cell75 : Covered 75 76 := singleton (i := 75) (by rw [show 2*75 = 150 by decide, phi150]; decide +kernel)
theorem phi152 : Nat.totient 152 = 72 := step (p := 2) (m := 76) (by decide +kernel) (by decide) phi76 (by decide +kernel)
theorem cell76 : Covered 76 77 := singleton (i := 76) (by rw [show 2*76 = 152 by decide, phi152]; decide +kernel)
theorem grid75x77 : Covered 75 77 := pair cell75 cell76
theorem grid73x77 : Covered 73 77 := pair grid73x75 grid75x77
theorem phi77 : Nat.totient 77 = 60 := step (p := 7) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi154 : Nat.totient 154 = 60 := step (p := 2) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem cell77 : Covered 77 78 := singleton (i := 77) (by rw [show 2*77 = 154 by decide, phi154]; decide +kernel)
theorem phi156 : Nat.totient 156 = 48 := step (p := 2) (m := 78) (by decide +kernel) (by decide) phi78 (by decide +kernel)
theorem cell78 : Covered 78 79 := singleton (i := 78) (by rw [show 2*78 = 156 by decide, phi156]; decide +kernel)
theorem grid77x79 : Covered 77 79 := pair cell77 cell78
theorem phi79 : Nat.totient 79 = 78 := step (p := 79) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi158 : Nat.totient 158 = 78 := step (p := 2) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem cell79 : Covered 79 80 := singleton (i := 79) (by rw [show 2*79 = 158 by decide, phi158]; decide +kernel)
theorem phi160 : Nat.totient 160 = 64 := step (p := 2) (m := 80) (by decide +kernel) (by decide) phi80 (by decide +kernel)
theorem cell80 : Covered 80 81 := singleton (i := 80) (by rw [show 2*80 = 160 by decide, phi160]; decide +kernel)
theorem phi81 : Nat.totient 81 = 54 := step (p := 3) (m := 27) (by decide +kernel) (by decide) phi27 (by decide +kernel)
theorem phi162 : Nat.totient 162 = 54 := step (p := 2) (m := 81) (by decide +kernel) (by decide) phi81 (by decide +kernel)
theorem cell81 : Covered 81 82 := singleton (i := 81) (by rw [show 2*81 = 162 by decide, phi162]; decide +kernel)
theorem grid80x82 : Covered 80 82 := pair cell80 cell81
theorem grid79x82 : Covered 79 82 := pair cell79 grid80x82
theorem grid77x82 : Covered 77 82 := pair grid77x79 grid79x82
theorem grid73x82 : Covered 73 82 := pair grid73x77 grid77x82
theorem phi164 : Nat.totient 164 = 80 := step (p := 2) (m := 82) (by decide +kernel) (by decide) phi82 (by decide +kernel)
theorem cell82 : Covered 82 83 := singleton (i := 82) (by rw [show 2*82 = 164 by decide, phi164]; decide +kernel)
theorem phi83 : Nat.totient 83 = 82 := step (p := 83) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi166 : Nat.totient 166 = 82 := step (p := 2) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem cell83 : Covered 83 84 := singleton (i := 83) (by rw [show 2*83 = 166 by decide, phi166]; decide +kernel)
theorem grid82x84 : Covered 82 84 := pair cell82 cell83
theorem phi168 : Nat.totient 168 = 48 := step (p := 2) (m := 84) (by decide +kernel) (by decide) phi84 (by decide +kernel)
theorem cell84 : Covered 84 85 := singleton (i := 84) (by rw [show 2*84 = 168 by decide, phi168]; decide +kernel)
theorem phi85 : Nat.totient 85 = 64 := step (p := 5) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi170 : Nat.totient 170 = 64 := step (p := 2) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem cell85 : Covered 85 86 := singleton (i := 85) (by rw [show 2*85 = 170 by decide, phi170]; decide +kernel)
theorem grid84x86 : Covered 84 86 := pair cell84 cell85
theorem grid82x86 : Covered 82 86 := pair grid82x84 grid84x86
theorem phi172 : Nat.totient 172 = 84 := step (p := 2) (m := 86) (by decide +kernel) (by decide) phi86 (by decide +kernel)
theorem cell86 : Covered 86 87 := singleton (i := 86) (by rw [show 2*86 = 172 by decide, phi172]; decide +kernel)
theorem phi87 : Nat.totient 87 = 56 := step (p := 3) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi174 : Nat.totient 174 = 56 := step (p := 2) (m := 87) (by decide +kernel) (by decide) phi87 (by decide +kernel)
theorem cell87 : Covered 87 88 := singleton (i := 87) (by rw [show 2*87 = 174 by decide, phi174]; decide +kernel)
theorem grid86x88 : Covered 86 88 := pair cell86 cell87
theorem phi176 : Nat.totient 176 = 80 := step (p := 2) (m := 88) (by decide +kernel) (by decide) phi88 (by decide +kernel)
theorem cell88 : Covered 88 89 := singleton (i := 88) (by rw [show 2*88 = 176 by decide, phi176]; decide +kernel)
theorem phi89 : Nat.totient 89 = 88 := step (p := 89) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi178 : Nat.totient 178 = 88 := step (p := 2) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem cell89 : Covered 89 90 := singleton (i := 89) (by rw [show 2*89 = 178 by decide, phi178]; decide +kernel)
theorem phi180 : Nat.totient 180 = 48 := step (p := 2) (m := 90) (by decide +kernel) (by decide) phi90 (by decide +kernel)
theorem cell90 : Covered 90 91 := singleton (i := 90) (by rw [show 2*90 = 180 by decide, phi180]; decide +kernel)
theorem grid89x91 : Covered 89 91 := pair cell89 cell90
theorem grid88x91 : Covered 88 91 := pair cell88 grid89x91
theorem grid86x91 : Covered 86 91 := pair grid86x88 grid88x91
theorem grid82x91 : Covered 82 91 := pair grid82x86 grid86x91
theorem grid73x91 : Covered 73 91 := pair grid73x82 grid82x91
theorem phi91 : Nat.totient 91 = 72 := step (p := 7) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi182 : Nat.totient 182 = 72 := step (p := 2) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem cell91 : Covered 91 92 := singleton (i := 91) (by rw [show 2*91 = 182 by decide, phi182]; decide +kernel)
theorem phi184 : Nat.totient 184 = 88 := step (p := 2) (m := 92) (by decide +kernel) (by decide) phi92 (by decide +kernel)
theorem cell92 : Covered 92 93 := singleton (i := 92) (by rw [show 2*92 = 184 by decide, phi184]; decide +kernel)
theorem grid91x93 : Covered 91 93 := pair cell91 cell92
theorem phi93 : Nat.totient 93 = 60 := step (p := 3) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi186 : Nat.totient 186 = 60 := step (p := 2) (m := 93) (by decide +kernel) (by decide) phi93 (by decide +kernel)
theorem cell93 : Covered 93 94 := singleton (i := 93) (by rw [show 2*93 = 186 by decide, phi186]; decide +kernel)
theorem phi188 : Nat.totient 188 = 92 := step (p := 2) (m := 94) (by decide +kernel) (by decide) phi94 (by decide +kernel)
theorem cell94 : Covered 94 95 := singleton (i := 94) (by rw [show 2*94 = 188 by decide, phi188]; decide +kernel)
theorem grid93x95 : Covered 93 95 := pair cell93 cell94
theorem grid91x95 : Covered 91 95 := pair grid91x93 grid93x95
theorem phi95 : Nat.totient 95 = 72 := step (p := 5) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi190 : Nat.totient 190 = 72 := step (p := 2) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
theorem cell95 : Covered 95 96 := singleton (i := 95) (by rw [show 2*95 = 190 by decide, phi190]; decide +kernel)
theorem phi192 : Nat.totient 192 = 64 := step (p := 2) (m := 96) (by decide +kernel) (by decide) phi96 (by decide +kernel)
theorem cell96 : Covered 96 97 := singleton (i := 96) (by rw [show 2*96 = 192 by decide, phi192]; decide +kernel)
theorem grid95x97 : Covered 95 97 := pair cell95 cell96
theorem phi97 : Nat.totient 97 = 96 := step (p := 97) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi194 : Nat.totient 194 = 96 := step (p := 2) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem cell97 : Covered 97 98 := singleton (i := 97) (by rw [show 2*97 = 194 by decide, phi194]; decide +kernel)
theorem phi196 : Nat.totient 196 = 84 := step (p := 2) (m := 98) (by decide +kernel) (by decide) phi98 (by decide +kernel)
theorem cell98 : Covered 98 99 := singleton (i := 98) (by rw [show 2*98 = 196 by decide, phi196]; decide +kernel)
theorem phi99 : Nat.totient 99 = 60 := step (p := 3) (m := 33) (by decide +kernel) (by decide) phi33 (by decide +kernel)
theorem phi198 : Nat.totient 198 = 60 := step (p := 2) (m := 99) (by decide +kernel) (by decide) phi99 (by decide +kernel)
theorem cell99 : Covered 99 100 := singleton (i := 99) (by rw [show 2*99 = 198 by decide, phi198]; decide +kernel)
theorem grid98x100 : Covered 98 100 := pair cell98 cell99
theorem grid97x100 : Covered 97 100 := pair cell97 grid98x100
theorem grid95x100 : Covered 95 100 := pair grid95x97 grid97x100
theorem grid91x100 : Covered 91 100 := pair grid91x95 grid95x100
theorem phi200 : Nat.totient 200 = 80 := step (p := 2) (m := 100) (by decide +kernel) (by decide) phi100 (by decide +kernel)
theorem cell100 : Covered 100 101 := singleton (i := 100) (by rw [show 2*100 = 200 by decide, phi200]; decide +kernel)
theorem phi101 : Nat.totient 101 = 100 := step (p := 101) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi202 : Nat.totient 202 = 100 := step (p := 2) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem cell101 : Covered 101 102 := singleton (i := 101) (by rw [show 2*101 = 202 by decide, phi202]; decide +kernel)
theorem grid100x102 : Covered 100 102 := pair cell100 cell101
theorem phi204 : Nat.totient 204 = 64 := step (p := 2) (m := 102) (by decide +kernel) (by decide) phi102 (by decide +kernel)
theorem cell102 : Covered 102 103 := singleton (i := 102) (by rw [show 2*102 = 204 by decide, phi204]; decide +kernel)
theorem phi103 : Nat.totient 103 = 102 := step (p := 103) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi206 : Nat.totient 206 = 102 := step (p := 2) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem cell103 : Covered 103 104 := singleton (i := 103) (by rw [show 2*103 = 206 by decide, phi206]; decide +kernel)
theorem grid102x104 : Covered 102 104 := pair cell102 cell103
theorem grid100x104 : Covered 100 104 := pair grid100x102 grid102x104
theorem phi208 : Nat.totient 208 = 96 := step (p := 2) (m := 104) (by decide +kernel) (by decide) phi104 (by decide +kernel)
theorem cell104 : Covered 104 105 := singleton (i := 104) (by rw [show 2*104 = 208 by decide, phi208]; decide +kernel)
theorem phi105 : Nat.totient 105 = 48 := step (p := 3) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem phi210 : Nat.totient 210 = 48 := step (p := 2) (m := 105) (by decide +kernel) (by decide) phi105 (by decide +kernel)
theorem cell105 : Covered 105 106 := singleton (i := 105) (by rw [show 2*105 = 210 by decide, phi210]; decide +kernel)
theorem grid104x106 : Covered 104 106 := pair cell104 cell105
theorem phi212 : Nat.totient 212 = 104 := step (p := 2) (m := 106) (by decide +kernel) (by decide) phi106 (by decide +kernel)
theorem cell106 : Covered 106 107 := singleton (i := 106) (by rw [show 2*106 = 212 by decide, phi212]; decide +kernel)
theorem phi107 : Nat.totient 107 = 106 := step (p := 107) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi214 : Nat.totient 214 = 106 := step (p := 2) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem cell107 : Covered 107 108 := singleton (i := 107) (by rw [show 2*107 = 214 by decide, phi214]; decide +kernel)
theorem phi216 : Nat.totient 216 = 72 := step (p := 2) (m := 108) (by decide +kernel) (by decide) phi108 (by decide +kernel)
theorem cell108 : Covered 108 109 := singleton (i := 108) (by rw [show 2*108 = 216 by decide, phi216]; decide +kernel)
theorem grid107x109 : Covered 107 109 := pair cell107 cell108
theorem grid106x109 : Covered 106 109 := pair cell106 grid107x109
theorem grid104x109 : Covered 104 109 := pair grid104x106 grid106x109
theorem grid100x109 : Covered 100 109 := pair grid100x104 grid104x109
theorem grid91x109 : Covered 91 109 := pair grid91x100 grid100x109
theorem grid73x109 : Covered 73 109 := pair grid73x91 grid91x109
theorem phi109 : Nat.totient 109 = 108 := step (p := 109) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi218 : Nat.totient 218 = 108 := step (p := 2) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem cell109 : Covered 109 110 := singleton (i := 109) (by rw [show 2*109 = 218 by decide, phi218]; decide +kernel)
theorem phi220 : Nat.totient 220 = 80 := step (p := 2) (m := 110) (by decide +kernel) (by decide) phi110 (by decide +kernel)
theorem cell110 : Covered 110 111 := singleton (i := 110) (by rw [show 2*110 = 220 by decide, phi220]; decide +kernel)
theorem grid109x111 : Covered 109 111 := pair cell109 cell110
theorem phi111 : Nat.totient 111 = 72 := step (p := 3) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi222 : Nat.totient 222 = 72 := step (p := 2) (m := 111) (by decide +kernel) (by decide) phi111 (by decide +kernel)
theorem cell111 : Covered 111 112 := singleton (i := 111) (by rw [show 2*111 = 222 by decide, phi222]; decide +kernel)
theorem phi224 : Nat.totient 224 = 96 := step (p := 2) (m := 112) (by decide +kernel) (by decide) phi112 (by decide +kernel)
theorem cell112 : Covered 112 113 := singleton (i := 112) (by rw [show 2*112 = 224 by decide, phi224]; decide +kernel)
theorem grid111x113 : Covered 111 113 := pair cell111 cell112
theorem grid109x113 : Covered 109 113 := pair grid109x111 grid111x113
theorem phi113 : Nat.totient 113 = 112 := step (p := 113) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi226 : Nat.totient 226 = 112 := step (p := 2) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem cell113 : Covered 113 114 := singleton (i := 113) (by rw [show 2*113 = 226 by decide, phi226]; decide +kernel)
theorem phi228 : Nat.totient 228 = 72 := step (p := 2) (m := 114) (by decide +kernel) (by decide) phi114 (by decide +kernel)
theorem cell114 : Covered 114 115 := singleton (i := 114) (by rw [show 2*114 = 228 by decide, phi228]; decide +kernel)
theorem grid113x115 : Covered 113 115 := pair cell113 cell114
theorem phi115 : Nat.totient 115 = 88 := step (p := 5) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi230 : Nat.totient 230 = 88 := step (p := 2) (m := 115) (by decide +kernel) (by decide) phi115 (by decide +kernel)
theorem cell115 : Covered 115 116 := singleton (i := 115) (by rw [show 2*115 = 230 by decide, phi230]; decide +kernel)
theorem phi232 : Nat.totient 232 = 112 := step (p := 2) (m := 116) (by decide +kernel) (by decide) phi116 (by decide +kernel)
theorem cell116 : Covered 116 117 := singleton (i := 116) (by rw [show 2*116 = 232 by decide, phi232]; decide +kernel)
theorem phi117 : Nat.totient 117 = 72 := step (p := 3) (m := 39) (by decide +kernel) (by decide) phi39 (by decide +kernel)
theorem phi234 : Nat.totient 234 = 72 := step (p := 2) (m := 117) (by decide +kernel) (by decide) phi117 (by decide +kernel)
theorem cell117 : Covered 117 118 := singleton (i := 117) (by rw [show 2*117 = 234 by decide, phi234]; decide +kernel)
theorem grid116x118 : Covered 116 118 := pair cell116 cell117
theorem grid115x118 : Covered 115 118 := pair cell115 grid116x118
theorem grid113x118 : Covered 113 118 := pair grid113x115 grid115x118
theorem grid109x118 : Covered 109 118 := pair grid109x113 grid113x118
theorem phi236 : Nat.totient 236 = 116 := step (p := 2) (m := 118) (by decide +kernel) (by decide) phi118 (by decide +kernel)
theorem cell118 : Covered 118 119 := singleton (i := 118) (by rw [show 2*118 = 236 by decide, phi236]; decide +kernel)
theorem phi119 : Nat.totient 119 = 96 := step (p := 7) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi238 : Nat.totient 238 = 96 := step (p := 2) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem cell119 : Covered 119 120 := singleton (i := 119) (by rw [show 2*119 = 238 by decide, phi238]; decide +kernel)
theorem grid118x120 : Covered 118 120 := pair cell118 cell119
theorem phi240 : Nat.totient 240 = 64 := step (p := 2) (m := 120) (by decide +kernel) (by decide) phi120 (by decide +kernel)
theorem cell120 : Covered 120 121 := singleton (i := 120) (by rw [show 2*120 = 240 by decide, phi240]; decide +kernel)
theorem phi121 : Nat.totient 121 = 110 := step (p := 11) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi242 : Nat.totient 242 = 110 := step (p := 2) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem cell121 : Covered 121 122 := singleton (i := 121) (by rw [show 2*121 = 242 by decide, phi242]; decide +kernel)
theorem grid120x122 : Covered 120 122 := pair cell120 cell121
theorem grid118x122 : Covered 118 122 := pair grid118x120 grid120x122
theorem phi244 : Nat.totient 244 = 120 := step (p := 2) (m := 122) (by decide +kernel) (by decide) phi122 (by decide +kernel)
theorem cell122 : Covered 122 123 := singleton (i := 122) (by rw [show 2*122 = 244 by decide, phi244]; decide +kernel)
theorem phi123 : Nat.totient 123 = 80 := step (p := 3) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi246 : Nat.totient 246 = 80 := step (p := 2) (m := 123) (by decide +kernel) (by decide) phi123 (by decide +kernel)
theorem cell123 : Covered 123 124 := singleton (i := 123) (by rw [show 2*123 = 246 by decide, phi246]; decide +kernel)
theorem grid122x124 : Covered 122 124 := pair cell122 cell123
theorem phi248 : Nat.totient 248 = 120 := step (p := 2) (m := 124) (by decide +kernel) (by decide) phi124 (by decide +kernel)
theorem cell124 : Covered 124 125 := singleton (i := 124) (by rw [show 2*124 = 248 by decide, phi248]; decide +kernel)
theorem phi125 : Nat.totient 125 = 100 := step (p := 5) (m := 25) (by decide +kernel) (by decide) phi25 (by decide +kernel)
theorem phi250 : Nat.totient 250 = 100 := step (p := 2) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
theorem cell125 : Covered 125 126 := singleton (i := 125) (by rw [show 2*125 = 250 by decide, phi250]; decide +kernel)
theorem phi252 : Nat.totient 252 = 72 := step (p := 2) (m := 126) (by decide +kernel) (by decide) phi126 (by decide +kernel)
theorem cell126 : Covered 126 127 := singleton (i := 126) (by rw [show 2*126 = 252 by decide, phi252]; decide +kernel)
theorem grid125x127 : Covered 125 127 := pair cell125 cell126
theorem grid124x127 : Covered 124 127 := pair cell124 grid125x127
theorem grid122x127 : Covered 122 127 := pair grid122x124 grid124x127
theorem grid118x127 : Covered 118 127 := pair grid118x122 grid122x127
theorem grid109x127 : Covered 109 127 := pair grid109x118 grid118x127
theorem phi127 : Nat.totient 127 = 126 := step (p := 127) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi254 : Nat.totient 254 = 126 := step (p := 2) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem cell127 : Covered 127 128 := singleton (i := 127) (by rw [show 2*127 = 254 by decide, phi254]; decide +kernel)
theorem phi256 : Nat.totient 256 = 128 := step (p := 2) (m := 128) (by decide +kernel) (by decide) phi128 (by decide +kernel)
theorem cell128 : Covered 128 129 := singleton (i := 128) (by rw [show 2*128 = 256 by decide, phi256]; decide +kernel)
theorem grid127x129 : Covered 127 129 := pair cell127 cell128
theorem phi129 : Nat.totient 129 = 84 := step (p := 3) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi258 : Nat.totient 258 = 84 := step (p := 2) (m := 129) (by decide +kernel) (by decide) phi129 (by decide +kernel)
theorem cell129 : Covered 129 130 := singleton (i := 129) (by rw [show 2*129 = 258 by decide, phi258]; decide +kernel)
theorem phi260 : Nat.totient 260 = 96 := step (p := 2) (m := 130) (by decide +kernel) (by decide) phi130 (by decide +kernel)
theorem cell130 : Covered 130 131 := singleton (i := 130) (by rw [show 2*130 = 260 by decide, phi260]; decide +kernel)
theorem grid129x131 : Covered 129 131 := pair cell129 cell130
theorem grid127x131 : Covered 127 131 := pair grid127x129 grid129x131
theorem phi131 : Nat.totient 131 = 130 := step (p := 131) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi262 : Nat.totient 262 = 130 := step (p := 2) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem cell131 : Covered 131 132 := singleton (i := 131) (by rw [show 2*131 = 262 by decide, phi262]; decide +kernel)
theorem phi264 : Nat.totient 264 = 80 := step (p := 2) (m := 132) (by decide +kernel) (by decide) phi132 (by decide +kernel)
theorem cell132 : Covered 132 133 := singleton (i := 132) (by rw [show 2*132 = 264 by decide, phi264]; decide +kernel)
theorem grid131x133 : Covered 131 133 := pair cell131 cell132
theorem phi133 : Nat.totient 133 = 108 := step (p := 7) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi266 : Nat.totient 266 = 108 := step (p := 2) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem cell133 : Covered 133 134 := singleton (i := 133) (by rw [show 2*133 = 266 by decide, phi266]; decide +kernel)
theorem phi268 : Nat.totient 268 = 132 := step (p := 2) (m := 134) (by decide +kernel) (by decide) phi134 (by decide +kernel)
theorem cell134 : Covered 134 135 := singleton (i := 134) (by rw [show 2*134 = 268 by decide, phi268]; decide +kernel)
theorem phi135 : Nat.totient 135 = 72 := step (p := 3) (m := 45) (by decide +kernel) (by decide) phi45 (by decide +kernel)
theorem phi270 : Nat.totient 270 = 72 := step (p := 2) (m := 135) (by decide +kernel) (by decide) phi135 (by decide +kernel)
theorem cell135 : Covered 135 136 := singleton (i := 135) (by rw [show 2*135 = 270 by decide, phi270]; decide +kernel)
theorem grid134x136 : Covered 134 136 := pair cell134 cell135
theorem grid133x136 : Covered 133 136 := pair cell133 grid134x136
theorem grid131x136 : Covered 131 136 := pair grid131x133 grid133x136
theorem grid127x136 : Covered 127 136 := pair grid127x131 grid131x136
theorem phi272 : Nat.totient 272 = 128 := step (p := 2) (m := 136) (by decide +kernel) (by decide) phi136 (by decide +kernel)
theorem cell136 : Covered 136 137 := singleton (i := 136) (by rw [show 2*136 = 272 by decide, phi272]; decide +kernel)
theorem phi137 : Nat.totient 137 = 136 := step (p := 137) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi274 : Nat.totient 274 = 136 := step (p := 2) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem cell137 : Covered 137 138 := singleton (i := 137) (by rw [show 2*137 = 274 by decide, phi274]; decide +kernel)
theorem grid136x138 : Covered 136 138 := pair cell136 cell137
theorem phi276 : Nat.totient 276 = 88 := step (p := 2) (m := 138) (by decide +kernel) (by decide) phi138 (by decide +kernel)
theorem cell138 : Covered 138 139 := singleton (i := 138) (by rw [show 2*138 = 276 by decide, phi276]; decide +kernel)
theorem phi139 : Nat.totient 139 = 138 := step (p := 139) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi278 : Nat.totient 278 = 138 := step (p := 2) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem cell139 : Covered 139 140 := singleton (i := 139) (by rw [show 2*139 = 278 by decide, phi278]; decide +kernel)
theorem phi280 : Nat.totient 280 = 96 := step (p := 2) (m := 140) (by decide +kernel) (by decide) phi140 (by decide +kernel)
theorem cell140 : Covered 140 141 := singleton (i := 140) (by rw [show 2*140 = 280 by decide, phi280]; decide +kernel)
theorem grid139x141 : Covered 139 141 := pair cell139 cell140
theorem grid138x141 : Covered 138 141 := pair cell138 grid139x141
theorem grid136x141 : Covered 136 141 := pair grid136x138 grid138x141
theorem phi141 : Nat.totient 141 = 92 := step (p := 3) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi282 : Nat.totient 282 = 92 := step (p := 2) (m := 141) (by decide +kernel) (by decide) phi141 (by decide +kernel)
theorem cell141 : Covered 141 142 := singleton (i := 141) (by rw [show 2*141 = 282 by decide, phi282]; decide +kernel)
theorem phi284 : Nat.totient 284 = 140 := step (p := 2) (m := 142) (by decide +kernel) (by decide) phi142 (by decide +kernel)
theorem cell142 : Covered 142 143 := singleton (i := 142) (by rw [show 2*142 = 284 by decide, phi284]; decide +kernel)
theorem grid141x143 : Covered 141 143 := pair cell141 cell142
theorem phi143 : Nat.totient 143 = 120 := step (p := 11) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi286 : Nat.totient 286 = 120 := step (p := 2) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem cell143 : Covered 143 144 := singleton (i := 143) (by rw [show 2*143 = 286 by decide, phi286]; decide +kernel)
theorem phi288 : Nat.totient 288 = 96 := step (p := 2) (m := 144) (by decide +kernel) (by decide) phi144 (by decide +kernel)
theorem cell144 : Covered 144 145 := singleton (i := 144) (by rw [show 2*144 = 288 by decide, phi288]; decide +kernel)
theorem phi145 : Nat.totient 145 = 112 := step (p := 5) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi290 : Nat.totient 290 = 112 := step (p := 2) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem cell145 : Covered 145 146 := singleton (i := 145) (by rw [show 2*145 = 290 by decide, phi290]; decide +kernel)
theorem grid144x146 : Covered 144 146 := pair cell144 cell145
theorem grid143x146 : Covered 143 146 := pair cell143 grid144x146
theorem grid141x146 : Covered 141 146 := pair grid141x143 grid143x146
theorem grid136x146 : Covered 136 146 := pair grid136x141 grid141x146
theorem grid127x146 : Covered 127 146 := pair grid127x136 grid136x146
theorem grid109x146 : Covered 109 146 := pair grid109x127 grid127x146
theorem grid73x146 : Covered 73 146 := pair grid73x109 grid109x146
theorem grid1x146 : Covered 1 146 := pair grid1x73 grid73x146
theorem phi292 : Nat.totient 292 = 144 := step (p := 2) (m := 146) (by decide +kernel) (by decide) phi146 (by decide +kernel)
theorem cell146 : Covered 146 147 := singleton (i := 146) (by rw [show 2*146 = 292 by decide, phi292]; decide +kernel)
theorem phi147 : Nat.totient 147 = 84 := step (p := 3) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem phi294 : Nat.totient 294 = 84 := step (p := 2) (m := 147) (by decide +kernel) (by decide) phi147 (by decide +kernel)
theorem cell147 : Covered 147 148 := singleton (i := 147) (by rw [show 2*147 = 294 by decide, phi294]; decide +kernel)
theorem grid146x148 : Covered 146 148 := pair cell146 cell147
theorem phi296 : Nat.totient 296 = 144 := step (p := 2) (m := 148) (by decide +kernel) (by decide) phi148 (by decide +kernel)
theorem cell148 : Covered 148 149 := singleton (i := 148) (by rw [show 2*148 = 296 by decide, phi296]; decide +kernel)
theorem phi149 : Nat.totient 149 = 148 := step (p := 149) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi298 : Nat.totient 298 = 148 := step (p := 2) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem cell149 : Covered 149 150 := singleton (i := 149) (by rw [show 2*149 = 298 by decide, phi298]; decide +kernel)
theorem grid148x150 : Covered 148 150 := pair cell148 cell149
theorem grid146x150 : Covered 146 150 := pair grid146x148 grid148x150
theorem phi300 : Nat.totient 300 = 80 := step (p := 2) (m := 150) (by decide +kernel) (by decide) phi150 (by decide +kernel)
theorem cell150 : Covered 150 151 := singleton (i := 150) (by rw [show 2*150 = 300 by decide, phi300]; decide +kernel)
theorem phi151 : Nat.totient 151 = 150 := step (p := 151) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi302 : Nat.totient 302 = 150 := step (p := 2) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem cell151 : Covered 151 152 := singleton (i := 151) (by rw [show 2*151 = 302 by decide, phi302]; decide +kernel)
theorem grid150x152 : Covered 150 152 := pair cell150 cell151
theorem phi304 : Nat.totient 304 = 144 := step (p := 2) (m := 152) (by decide +kernel) (by decide) phi152 (by decide +kernel)
theorem cell152 : Covered 152 153 := singleton (i := 152) (by rw [show 2*152 = 304 by decide, phi304]; decide +kernel)
theorem phi153 : Nat.totient 153 = 96 := step (p := 3) (m := 51) (by decide +kernel) (by decide) phi51 (by decide +kernel)
theorem phi306 : Nat.totient 306 = 96 := step (p := 2) (m := 153) (by decide +kernel) (by decide) phi153 (by decide +kernel)
theorem cell153 : Covered 153 154 := singleton (i := 153) (by rw [show 2*153 = 306 by decide, phi306]; decide +kernel)
theorem phi308 : Nat.totient 308 = 120 := step (p := 2) (m := 154) (by decide +kernel) (by decide) phi154 (by decide +kernel)
theorem cell154 : Covered 154 155 := singleton (i := 154) (by rw [show 2*154 = 308 by decide, phi308]; decide +kernel)
theorem grid153x155 : Covered 153 155 := pair cell153 cell154
theorem grid152x155 : Covered 152 155 := pair cell152 grid153x155
theorem grid150x155 : Covered 150 155 := pair grid150x152 grid152x155
theorem grid146x155 : Covered 146 155 := pair grid146x150 grid150x155
theorem phi155 : Nat.totient 155 = 120 := step (p := 5) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi310 : Nat.totient 310 = 120 := step (p := 2) (m := 155) (by decide +kernel) (by decide) phi155 (by decide +kernel)
theorem cell155 : Covered 155 156 := singleton (i := 155) (by rw [show 2*155 = 310 by decide, phi310]; decide +kernel)
theorem phi312 : Nat.totient 312 = 96 := step (p := 2) (m := 156) (by decide +kernel) (by decide) phi156 (by decide +kernel)
theorem cell156 : Covered 156 157 := singleton (i := 156) (by rw [show 2*156 = 312 by decide, phi312]; decide +kernel)
theorem grid155x157 : Covered 155 157 := pair cell155 cell156
theorem phi157 : Nat.totient 157 = 156 := step (p := 157) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi314 : Nat.totient 314 = 156 := step (p := 2) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem cell157 : Covered 157 158 := singleton (i := 157) (by rw [show 2*157 = 314 by decide, phi314]; decide +kernel)
theorem phi316 : Nat.totient 316 = 156 := step (p := 2) (m := 158) (by decide +kernel) (by decide) phi158 (by decide +kernel)
theorem cell158 : Covered 158 159 := singleton (i := 158) (by rw [show 2*158 = 316 by decide, phi316]; decide +kernel)
theorem grid157x159 : Covered 157 159 := pair cell157 cell158
theorem grid155x159 : Covered 155 159 := pair grid155x157 grid157x159
theorem phi159 : Nat.totient 159 = 104 := step (p := 3) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi318 : Nat.totient 318 = 104 := step (p := 2) (m := 159) (by decide +kernel) (by decide) phi159 (by decide +kernel)
theorem cell159 : Covered 159 160 := singleton (i := 159) (by rw [show 2*159 = 318 by decide, phi318]; decide +kernel)
theorem phi320 : Nat.totient 320 = 128 := step (p := 2) (m := 160) (by decide +kernel) (by decide) phi160 (by decide +kernel)
theorem cell160 : Covered 160 161 := singleton (i := 160) (by rw [show 2*160 = 320 by decide, phi320]; decide +kernel)
theorem grid159x161 : Covered 159 161 := pair cell159 cell160
theorem phi161 : Nat.totient 161 = 132 := step (p := 7) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi322 : Nat.totient 322 = 132 := step (p := 2) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem cell161 : Covered 161 162 := singleton (i := 161) (by rw [show 2*161 = 322 by decide, phi322]; decide +kernel)
theorem phi324 : Nat.totient 324 = 108 := step (p := 2) (m := 162) (by decide +kernel) (by decide) phi162 (by decide +kernel)
theorem cell162 : Covered 162 163 := singleton (i := 162) (by rw [show 2*162 = 324 by decide, phi324]; decide +kernel)
theorem phi163 : Nat.totient 163 = 162 := step (p := 163) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi326 : Nat.totient 326 = 162 := step (p := 2) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem cell163 : Covered 163 164 := singleton (i := 163) (by rw [show 2*163 = 326 by decide, phi326]; decide +kernel)
theorem grid162x164 : Covered 162 164 := pair cell162 cell163
theorem grid161x164 : Covered 161 164 := pair cell161 grid162x164
theorem grid159x164 : Covered 159 164 := pair grid159x161 grid161x164
theorem grid155x164 : Covered 155 164 := pair grid155x159 grid159x164
theorem grid146x164 : Covered 146 164 := pair grid146x155 grid155x164
theorem phi328 : Nat.totient 328 = 160 := step (p := 2) (m := 164) (by decide +kernel) (by decide) phi164 (by decide +kernel)
theorem cell164 : Covered 164 165 := singleton (i := 164) (by rw [show 2*164 = 328 by decide, phi328]; decide +kernel)
theorem phi165 : Nat.totient 165 = 80 := step (p := 3) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem phi330 : Nat.totient 330 = 80 := step (p := 2) (m := 165) (by decide +kernel) (by decide) phi165 (by decide +kernel)
theorem cell165 : Covered 165 166 := singleton (i := 165) (by rw [show 2*165 = 330 by decide, phi330]; decide +kernel)
theorem grid164x166 : Covered 164 166 := pair cell164 cell165
theorem phi332 : Nat.totient 332 = 164 := step (p := 2) (m := 166) (by decide +kernel) (by decide) phi166 (by decide +kernel)
theorem cell166 : Covered 166 167 := singleton (i := 166) (by rw [show 2*166 = 332 by decide, phi332]; decide +kernel)
theorem phi167 : Nat.totient 167 = 166 := step (p := 167) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi334 : Nat.totient 334 = 166 := step (p := 2) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
theorem cell167 : Covered 167 168 := singleton (i := 167) (by rw [show 2*167 = 334 by decide, phi334]; decide +kernel)
theorem grid166x168 : Covered 166 168 := pair cell166 cell167
theorem grid164x168 : Covered 164 168 := pair grid164x166 grid166x168
theorem phi336 : Nat.totient 336 = 96 := step (p := 2) (m := 168) (by decide +kernel) (by decide) phi168 (by decide +kernel)
theorem cell168 : Covered 168 169 := singleton (i := 168) (by rw [show 2*168 = 336 by decide, phi336]; decide +kernel)
theorem phi169 : Nat.totient 169 = 156 := step (p := 13) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi338 : Nat.totient 338 = 156 := step (p := 2) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
theorem cell169 : Covered 169 170 := singleton (i := 169) (by rw [show 2*169 = 338 by decide, phi338]; decide +kernel)
theorem grid168x170 : Covered 168 170 := pair cell168 cell169
theorem phi340 : Nat.totient 340 = 128 := step (p := 2) (m := 170) (by decide +kernel) (by decide) phi170 (by decide +kernel)
theorem cell170 : Covered 170 171 := singleton (i := 170) (by rw [show 2*170 = 340 by decide, phi340]; decide +kernel)
theorem phi171 : Nat.totient 171 = 108 := step (p := 3) (m := 57) (by decide +kernel) (by decide) phi57 (by decide +kernel)
theorem phi342 : Nat.totient 342 = 108 := step (p := 2) (m := 171) (by decide +kernel) (by decide) phi171 (by decide +kernel)
theorem cell171 : Covered 171 172 := singleton (i := 171) (by rw [show 2*171 = 342 by decide, phi342]; decide +kernel)
theorem phi344 : Nat.totient 344 = 168 := step (p := 2) (m := 172) (by decide +kernel) (by decide) phi172 (by decide +kernel)
theorem cell172 : Covered 172 173 := singleton (i := 172) (by rw [show 2*172 = 344 by decide, phi344]; decide +kernel)
theorem grid171x173 : Covered 171 173 := pair cell171 cell172
theorem grid170x173 : Covered 170 173 := pair cell170 grid171x173
theorem grid168x173 : Covered 168 173 := pair grid168x170 grid170x173
theorem grid164x173 : Covered 164 173 := pair grid164x168 grid168x173
theorem phi173 : Nat.totient 173 = 172 := step (p := 173) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi346 : Nat.totient 346 = 172 := step (p := 2) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem cell173 : Covered 173 174 := singleton (i := 173) (by rw [show 2*173 = 346 by decide, phi346]; decide +kernel)
theorem phi348 : Nat.totient 348 = 112 := step (p := 2) (m := 174) (by decide +kernel) (by decide) phi174 (by decide +kernel)
theorem cell174 : Covered 174 175 := singleton (i := 174) (by rw [show 2*174 = 348 by decide, phi348]; decide +kernel)
theorem grid173x175 : Covered 173 175 := pair cell173 cell174
theorem phi175 : Nat.totient 175 = 120 := step (p := 5) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem phi350 : Nat.totient 350 = 120 := step (p := 2) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem cell175 : Covered 175 176 := singleton (i := 175) (by rw [show 2*175 = 350 by decide, phi350]; decide +kernel)
theorem phi352 : Nat.totient 352 = 160 := step (p := 2) (m := 176) (by decide +kernel) (by decide) phi176 (by decide +kernel)
theorem cell176 : Covered 176 177 := singleton (i := 176) (by rw [show 2*176 = 352 by decide, phi352]; decide +kernel)
theorem grid175x177 : Covered 175 177 := pair cell175 cell176
theorem grid173x177 : Covered 173 177 := pair grid173x175 grid175x177
theorem phi177 : Nat.totient 177 = 116 := step (p := 3) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi354 : Nat.totient 354 = 116 := step (p := 2) (m := 177) (by decide +kernel) (by decide) phi177 (by decide +kernel)
theorem cell177 : Covered 177 178 := singleton (i := 177) (by rw [show 2*177 = 354 by decide, phi354]; decide +kernel)
theorem phi356 : Nat.totient 356 = 176 := step (p := 2) (m := 178) (by decide +kernel) (by decide) phi178 (by decide +kernel)
theorem cell178 : Covered 178 179 := singleton (i := 178) (by rw [show 2*178 = 356 by decide, phi356]; decide +kernel)
theorem grid177x179 : Covered 177 179 := pair cell177 cell178
theorem phi179 : Nat.totient 179 = 178 := step (p := 179) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi358 : Nat.totient 358 = 178 := step (p := 2) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem cell179 : Covered 179 180 := singleton (i := 179) (by rw [show 2*179 = 358 by decide, phi358]; decide +kernel)
theorem phi360 : Nat.totient 360 = 96 := step (p := 2) (m := 180) (by decide +kernel) (by decide) phi180 (by decide +kernel)
theorem cell180 : Covered 180 181 := singleton (i := 180) (by rw [show 2*180 = 360 by decide, phi360]; decide +kernel)
theorem phi181 : Nat.totient 181 = 180 := step (p := 181) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi362 : Nat.totient 362 = 180 := step (p := 2) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem cell181 : Covered 181 182 := singleton (i := 181) (by rw [show 2*181 = 362 by decide, phi362]; decide +kernel)
theorem grid180x182 : Covered 180 182 := pair cell180 cell181
theorem grid179x182 : Covered 179 182 := pair cell179 grid180x182
theorem grid177x182 : Covered 177 182 := pair grid177x179 grid179x182
theorem grid173x182 : Covered 173 182 := pair grid173x177 grid177x182
theorem grid164x182 : Covered 164 182 := pair grid164x173 grid173x182
theorem grid146x182 : Covered 146 182 := pair grid146x164 grid164x182
theorem phi364 : Nat.totient 364 = 144 := step (p := 2) (m := 182) (by decide +kernel) (by decide) phi182 (by decide +kernel)
theorem cell182 : Covered 182 183 := singleton (i := 182) (by rw [show 2*182 = 364 by decide, phi364]; decide +kernel)
theorem phi183 : Nat.totient 183 = 120 := step (p := 3) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi366 : Nat.totient 366 = 120 := step (p := 2) (m := 183) (by decide +kernel) (by decide) phi183 (by decide +kernel)
theorem cell183 : Covered 183 184 := singleton (i := 183) (by rw [show 2*183 = 366 by decide, phi366]; decide +kernel)
theorem grid182x184 : Covered 182 184 := pair cell182 cell183
theorem phi368 : Nat.totient 368 = 176 := step (p := 2) (m := 184) (by decide +kernel) (by decide) phi184 (by decide +kernel)
theorem cell184 : Covered 184 185 := singleton (i := 184) (by rw [show 2*184 = 368 by decide, phi368]; decide +kernel)
theorem phi185 : Nat.totient 185 = 144 := step (p := 5) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi370 : Nat.totient 370 = 144 := step (p := 2) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem cell185 : Covered 185 186 := singleton (i := 185) (by rw [show 2*185 = 370 by decide, phi370]; decide +kernel)
theorem grid184x186 : Covered 184 186 := pair cell184 cell185
theorem grid182x186 : Covered 182 186 := pair grid182x184 grid184x186
theorem phi372 : Nat.totient 372 = 120 := step (p := 2) (m := 186) (by decide +kernel) (by decide) phi186 (by decide +kernel)
theorem cell186 : Covered 186 187 := singleton (i := 186) (by rw [show 2*186 = 372 by decide, phi372]; decide +kernel)
theorem phi187 : Nat.totient 187 = 160 := step (p := 11) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi374 : Nat.totient 374 = 160 := step (p := 2) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
theorem cell187 : Covered 187 188 := singleton (i := 187) (by rw [show 2*187 = 374 by decide, phi374]; decide +kernel)
theorem grid186x188 : Covered 186 188 := pair cell186 cell187
theorem phi376 : Nat.totient 376 = 184 := step (p := 2) (m := 188) (by decide +kernel) (by decide) phi188 (by decide +kernel)
theorem cell188 : Covered 188 189 := singleton (i := 188) (by rw [show 2*188 = 376 by decide, phi376]; decide +kernel)
theorem phi189 : Nat.totient 189 = 108 := step (p := 3) (m := 63) (by decide +kernel) (by decide) phi63 (by decide +kernel)
theorem phi378 : Nat.totient 378 = 108 := step (p := 2) (m := 189) (by decide +kernel) (by decide) phi189 (by decide +kernel)
theorem cell189 : Covered 189 190 := singleton (i := 189) (by rw [show 2*189 = 378 by decide, phi378]; decide +kernel)
theorem phi380 : Nat.totient 380 = 144 := step (p := 2) (m := 190) (by decide +kernel) (by decide) phi190 (by decide +kernel)
theorem cell190 : Covered 190 191 := singleton (i := 190) (by rw [show 2*190 = 380 by decide, phi380]; decide +kernel)
theorem grid189x191 : Covered 189 191 := pair cell189 cell190
theorem grid188x191 : Covered 188 191 := pair cell188 grid189x191
theorem grid186x191 : Covered 186 191 := pair grid186x188 grid188x191
theorem grid182x191 : Covered 182 191 := pair grid182x186 grid186x191
theorem phi191 : Nat.totient 191 = 190 := step (p := 191) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi382 : Nat.totient 382 = 190 := step (p := 2) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem cell191 : Covered 191 192 := singleton (i := 191) (by rw [show 2*191 = 382 by decide, phi382]; decide +kernel)
theorem phi384 : Nat.totient 384 = 128 := step (p := 2) (m := 192) (by decide +kernel) (by decide) phi192 (by decide +kernel)
theorem cell192 : Covered 192 193 := singleton (i := 192) (by rw [show 2*192 = 384 by decide, phi384]; decide +kernel)
theorem grid191x193 : Covered 191 193 := pair cell191 cell192
theorem phi193 : Nat.totient 193 = 192 := step (p := 193) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi386 : Nat.totient 386 = 192 := step (p := 2) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem cell193 : Covered 193 194 := singleton (i := 193) (by rw [show 2*193 = 386 by decide, phi386]; decide +kernel)
theorem phi388 : Nat.totient 388 = 192 := step (p := 2) (m := 194) (by decide +kernel) (by decide) phi194 (by decide +kernel)
theorem cell194 : Covered 194 195 := singleton (i := 194) (by rw [show 2*194 = 388 by decide, phi388]; decide +kernel)
theorem grid193x195 : Covered 193 195 := pair cell193 cell194
theorem grid191x195 : Covered 191 195 := pair grid191x193 grid193x195
theorem phi195 : Nat.totient 195 = 96 := step (p := 3) (m := 65) (by decide +kernel) (by decide) phi65 (by decide +kernel)
theorem phi390 : Nat.totient 390 = 96 := step (p := 2) (m := 195) (by decide +kernel) (by decide) phi195 (by decide +kernel)
theorem cell195 : Covered 195 196 := singleton (i := 195) (by rw [show 2*195 = 390 by decide, phi390]; decide +kernel)
theorem phi392 : Nat.totient 392 = 168 := step (p := 2) (m := 196) (by decide +kernel) (by decide) phi196 (by decide +kernel)
theorem cell196 : Covered 196 197 := singleton (i := 196) (by rw [show 2*196 = 392 by decide, phi392]; decide +kernel)
theorem grid195x197 : Covered 195 197 := pair cell195 cell196
theorem phi197 : Nat.totient 197 = 196 := step (p := 197) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi394 : Nat.totient 394 = 196 := step (p := 2) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
theorem cell197 : Covered 197 198 := singleton (i := 197) (by rw [show 2*197 = 394 by decide, phi394]; decide +kernel)
theorem phi396 : Nat.totient 396 = 120 := step (p := 2) (m := 198) (by decide +kernel) (by decide) phi198 (by decide +kernel)
theorem cell198 : Covered 198 199 := singleton (i := 198) (by rw [show 2*198 = 396 by decide, phi396]; decide +kernel)
theorem phi199 : Nat.totient 199 = 198 := step (p := 199) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi398 : Nat.totient 398 = 198 := step (p := 2) (m := 199) (by decide +kernel) (by decide) phi199 (by decide +kernel)
theorem cell199 : Covered 199 200 := singleton (i := 199) (by rw [show 2*199 = 398 by decide, phi398]; decide +kernel)
theorem grid198x200 : Covered 198 200 := pair cell198 cell199
theorem grid197x200 : Covered 197 200 := pair cell197 grid198x200
theorem grid195x200 : Covered 195 200 := pair grid195x197 grid197x200
theorem grid191x200 : Covered 191 200 := pair grid191x195 grid195x200
theorem grid182x200 : Covered 182 200 := pair grid182x191 grid191x200
theorem phi400 : Nat.totient 400 = 160 := step (p := 2) (m := 200) (by decide +kernel) (by decide) phi200 (by decide +kernel)
theorem cell200 : Covered 200 201 := singleton (i := 200) (by rw [show 2*200 = 400 by decide, phi400]; decide +kernel)
theorem phi201 : Nat.totient 201 = 132 := step (p := 3) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi402 : Nat.totient 402 = 132 := step (p := 2) (m := 201) (by decide +kernel) (by decide) phi201 (by decide +kernel)
theorem cell201 : Covered 201 202 := singleton (i := 201) (by rw [show 2*201 = 402 by decide, phi402]; decide +kernel)
theorem grid200x202 : Covered 200 202 := pair cell200 cell201
theorem phi404 : Nat.totient 404 = 200 := step (p := 2) (m := 202) (by decide +kernel) (by decide) phi202 (by decide +kernel)
theorem cell202 : Covered 202 203 := singleton (i := 202) (by rw [show 2*202 = 404 by decide, phi404]; decide +kernel)
theorem phi203 : Nat.totient 203 = 168 := step (p := 7) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi406 : Nat.totient 406 = 168 := step (p := 2) (m := 203) (by decide +kernel) (by decide) phi203 (by decide +kernel)
theorem cell203 : Covered 203 204 := singleton (i := 203) (by rw [show 2*203 = 406 by decide, phi406]; decide +kernel)
theorem grid202x204 : Covered 202 204 := pair cell202 cell203
theorem grid200x204 : Covered 200 204 := pair grid200x202 grid202x204
theorem phi408 : Nat.totient 408 = 128 := step (p := 2) (m := 204) (by decide +kernel) (by decide) phi204 (by decide +kernel)
theorem cell204 : Covered 204 205 := singleton (i := 204) (by rw [show 2*204 = 408 by decide, phi408]; decide +kernel)
theorem phi205 : Nat.totient 205 = 160 := step (p := 5) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi410 : Nat.totient 410 = 160 := step (p := 2) (m := 205) (by decide +kernel) (by decide) phi205 (by decide +kernel)
theorem cell205 : Covered 205 206 := singleton (i := 205) (by rw [show 2*205 = 410 by decide, phi410]; decide +kernel)
theorem grid204x206 : Covered 204 206 := pair cell204 cell205
theorem phi412 : Nat.totient 412 = 204 := step (p := 2) (m := 206) (by decide +kernel) (by decide) phi206 (by decide +kernel)
theorem cell206 : Covered 206 207 := singleton (i := 206) (by rw [show 2*206 = 412 by decide, phi412]; decide +kernel)
theorem phi207 : Nat.totient 207 = 132 := step (p := 3) (m := 69) (by decide +kernel) (by decide) phi69 (by decide +kernel)
theorem phi414 : Nat.totient 414 = 132 := step (p := 2) (m := 207) (by decide +kernel) (by decide) phi207 (by decide +kernel)
theorem cell207 : Covered 207 208 := singleton (i := 207) (by rw [show 2*207 = 414 by decide, phi414]; decide +kernel)
theorem phi416 : Nat.totient 416 = 192 := step (p := 2) (m := 208) (by decide +kernel) (by decide) phi208 (by decide +kernel)
theorem cell208 : Covered 208 209 := singleton (i := 208) (by rw [show 2*208 = 416 by decide, phi416]; decide +kernel)
theorem grid207x209 : Covered 207 209 := pair cell207 cell208
theorem grid206x209 : Covered 206 209 := pair cell206 grid207x209
theorem grid204x209 : Covered 204 209 := pair grid204x206 grid206x209
theorem grid200x209 : Covered 200 209 := pair grid200x204 grid204x209
theorem phi209 : Nat.totient 209 = 180 := step (p := 11) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi418 : Nat.totient 418 = 180 := step (p := 2) (m := 209) (by decide +kernel) (by decide) phi209 (by decide +kernel)
theorem cell209 : Covered 209 210 := singleton (i := 209) (by rw [show 2*209 = 418 by decide, phi418]; decide +kernel)
theorem phi420 : Nat.totient 420 = 96 := step (p := 2) (m := 210) (by decide +kernel) (by decide) phi210 (by decide +kernel)
theorem cell210 : Covered 210 211 := singleton (i := 210) (by rw [show 2*210 = 420 by decide, phi420]; decide +kernel)
theorem grid209x211 : Covered 209 211 := pair cell209 cell210
theorem phi211 : Nat.totient 211 = 210 := step (p := 211) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi422 : Nat.totient 422 = 210 := step (p := 2) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem cell211 : Covered 211 212 := singleton (i := 211) (by rw [show 2*211 = 422 by decide, phi422]; decide +kernel)
theorem phi424 : Nat.totient 424 = 208 := step (p := 2) (m := 212) (by decide +kernel) (by decide) phi212 (by decide +kernel)
theorem cell212 : Covered 212 213 := singleton (i := 212) (by rw [show 2*212 = 424 by decide, phi424]; decide +kernel)
theorem phi213 : Nat.totient 213 = 140 := step (p := 3) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi426 : Nat.totient 426 = 140 := step (p := 2) (m := 213) (by decide +kernel) (by decide) phi213 (by decide +kernel)
theorem cell213 : Covered 213 214 := singleton (i := 213) (by rw [show 2*213 = 426 by decide, phi426]; decide +kernel)
theorem grid212x214 : Covered 212 214 := pair cell212 cell213
theorem grid211x214 : Covered 211 214 := pair cell211 grid212x214
theorem grid209x214 : Covered 209 214 := pair grid209x211 grid211x214
theorem phi428 : Nat.totient 428 = 212 := step (p := 2) (m := 214) (by decide +kernel) (by decide) phi214 (by decide +kernel)
theorem cell214 : Covered 214 215 := singleton (i := 214) (by rw [show 2*214 = 428 by decide, phi428]; decide +kernel)
theorem phi215 : Nat.totient 215 = 168 := step (p := 5) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi430 : Nat.totient 430 = 168 := step (p := 2) (m := 215) (by decide +kernel) (by decide) phi215 (by decide +kernel)
theorem cell215 : Covered 215 216 := singleton (i := 215) (by rw [show 2*215 = 430 by decide, phi430]; decide +kernel)
theorem grid214x216 : Covered 214 216 := pair cell214 cell215
theorem phi432 : Nat.totient 432 = 144 := step (p := 2) (m := 216) (by decide +kernel) (by decide) phi216 (by decide +kernel)
theorem cell216 : Covered 216 217 := singleton (i := 216) (by rw [show 2*216 = 432 by decide, phi432]; decide +kernel)
theorem phi217 : Nat.totient 217 = 180 := step (p := 7) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi434 : Nat.totient 434 = 180 := step (p := 2) (m := 217) (by decide +kernel) (by decide) phi217 (by decide +kernel)
theorem cell217 : Covered 217 218 := singleton (i := 217) (by rw [show 2*217 = 434 by decide, phi434]; decide +kernel)
theorem phi436 : Nat.totient 436 = 216 := step (p := 2) (m := 218) (by decide +kernel) (by decide) phi218 (by decide +kernel)
theorem cell218 : Covered 218 219 := singleton (i := 218) (by rw [show 2*218 = 436 by decide, phi436]; decide +kernel)
theorem grid217x219 : Covered 217 219 := pair cell217 cell218
theorem grid216x219 : Covered 216 219 := pair cell216 grid217x219
theorem grid214x219 : Covered 214 219 := pair grid214x216 grid216x219
theorem grid209x219 : Covered 209 219 := pair grid209x214 grid214x219
theorem grid200x219 : Covered 200 219 := pair grid200x209 grid209x219
theorem grid182x219 : Covered 182 219 := pair grid182x200 grid200x219
theorem grid146x219 : Covered 146 219 := pair grid146x182 grid182x219
theorem phi219 : Nat.totient 219 = 144 := step (p := 3) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi438 : Nat.totient 438 = 144 := step (p := 2) (m := 219) (by decide +kernel) (by decide) phi219 (by decide +kernel)
theorem cell219 : Covered 219 220 := singleton (i := 219) (by rw [show 2*219 = 438 by decide, phi438]; decide +kernel)
theorem phi440 : Nat.totient 440 = 160 := step (p := 2) (m := 220) (by decide +kernel) (by decide) phi220 (by decide +kernel)
theorem cell220 : Covered 220 221 := singleton (i := 220) (by rw [show 2*220 = 440 by decide, phi440]; decide +kernel)
theorem grid219x221 : Covered 219 221 := pair cell219 cell220
theorem phi221 : Nat.totient 221 = 192 := step (p := 13) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi442 : Nat.totient 442 = 192 := step (p := 2) (m := 221) (by decide +kernel) (by decide) phi221 (by decide +kernel)
theorem cell221 : Covered 221 222 := singleton (i := 221) (by rw [show 2*221 = 442 by decide, phi442]; decide +kernel)
theorem phi444 : Nat.totient 444 = 144 := step (p := 2) (m := 222) (by decide +kernel) (by decide) phi222 (by decide +kernel)
theorem cell222 : Covered 222 223 := singleton (i := 222) (by rw [show 2*222 = 444 by decide, phi444]; decide +kernel)
theorem grid221x223 : Covered 221 223 := pair cell221 cell222
theorem grid219x223 : Covered 219 223 := pair grid219x221 grid221x223
theorem phi223 : Nat.totient 223 = 222 := step (p := 223) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi446 : Nat.totient 446 = 222 := step (p := 2) (m := 223) (by decide +kernel) (by decide) phi223 (by decide +kernel)
theorem cell223 : Covered 223 224 := singleton (i := 223) (by rw [show 2*223 = 446 by decide, phi446]; decide +kernel)
theorem phi448 : Nat.totient 448 = 192 := step (p := 2) (m := 224) (by decide +kernel) (by decide) phi224 (by decide +kernel)
theorem cell224 : Covered 224 225 := singleton (i := 224) (by rw [show 2*224 = 448 by decide, phi448]; decide +kernel)
theorem grid223x225 : Covered 223 225 := pair cell223 cell224
theorem phi225 : Nat.totient 225 = 120 := step (p := 3) (m := 75) (by decide +kernel) (by decide) phi75 (by decide +kernel)
theorem phi450 : Nat.totient 450 = 120 := step (p := 2) (m := 225) (by decide +kernel) (by decide) phi225 (by decide +kernel)
theorem cell225 : Covered 225 226 := singleton (i := 225) (by rw [show 2*225 = 450 by decide, phi450]; decide +kernel)
theorem phi452 : Nat.totient 452 = 224 := step (p := 2) (m := 226) (by decide +kernel) (by decide) phi226 (by decide +kernel)
theorem cell226 : Covered 226 227 := singleton (i := 226) (by rw [show 2*226 = 452 by decide, phi452]; decide +kernel)
theorem phi227 : Nat.totient 227 = 226 := step (p := 227) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi454 : Nat.totient 454 = 226 := step (p := 2) (m := 227) (by decide +kernel) (by decide) phi227 (by decide +kernel)
theorem cell227 : Covered 227 228 := singleton (i := 227) (by rw [show 2*227 = 454 by decide, phi454]; decide +kernel)
theorem grid226x228 : Covered 226 228 := pair cell226 cell227
theorem grid225x228 : Covered 225 228 := pair cell225 grid226x228
theorem grid223x228 : Covered 223 228 := pair grid223x225 grid225x228
theorem grid219x228 : Covered 219 228 := pair grid219x223 grid223x228
theorem phi456 : Nat.totient 456 = 144 := step (p := 2) (m := 228) (by decide +kernel) (by decide) phi228 (by decide +kernel)
theorem cell228 : Covered 228 229 := singleton (i := 228) (by rw [show 2*228 = 456 by decide, phi456]; decide +kernel)
theorem phi229 : Nat.totient 229 = 228 := step (p := 229) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi458 : Nat.totient 458 = 228 := step (p := 2) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem cell229 : Covered 229 230 := singleton (i := 229) (by rw [show 2*229 = 458 by decide, phi458]; decide +kernel)
theorem grid228x230 : Covered 228 230 := pair cell228 cell229
theorem phi460 : Nat.totient 460 = 176 := step (p := 2) (m := 230) (by decide +kernel) (by decide) phi230 (by decide +kernel)
theorem cell230 : Covered 230 231 := singleton (i := 230) (by rw [show 2*230 = 460 by decide, phi460]; decide +kernel)
theorem phi231 : Nat.totient 231 = 120 := step (p := 3) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem phi462 : Nat.totient 462 = 120 := step (p := 2) (m := 231) (by decide +kernel) (by decide) phi231 (by decide +kernel)
theorem cell231 : Covered 231 232 := singleton (i := 231) (by rw [show 2*231 = 462 by decide, phi462]; decide +kernel)
theorem grid230x232 : Covered 230 232 := pair cell230 cell231
theorem grid228x232 : Covered 228 232 := pair grid228x230 grid230x232
theorem phi464 : Nat.totient 464 = 224 := step (p := 2) (m := 232) (by decide +kernel) (by decide) phi232 (by decide +kernel)
theorem cell232 : Covered 232 233 := singleton (i := 232) (by rw [show 2*232 = 464 by decide, phi464]; decide +kernel)
theorem phi233 : Nat.totient 233 = 232 := step (p := 233) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi466 : Nat.totient 466 = 232 := step (p := 2) (m := 233) (by decide +kernel) (by decide) phi233 (by decide +kernel)
theorem cell233 : Covered 233 234 := singleton (i := 233) (by rw [show 2*233 = 466 by decide, phi466]; decide +kernel)
theorem grid232x234 : Covered 232 234 := pair cell232 cell233
theorem phi468 : Nat.totient 468 = 144 := step (p := 2) (m := 234) (by decide +kernel) (by decide) phi234 (by decide +kernel)
theorem cell234 : Covered 234 235 := singleton (i := 234) (by rw [show 2*234 = 468 by decide, phi468]; decide +kernel)
theorem phi235 : Nat.totient 235 = 184 := step (p := 5) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi470 : Nat.totient 470 = 184 := step (p := 2) (m := 235) (by decide +kernel) (by decide) phi235 (by decide +kernel)
theorem cell235 : Covered 235 236 := singleton (i := 235) (by rw [show 2*235 = 470 by decide, phi470]; decide +kernel)
theorem phi472 : Nat.totient 472 = 232 := step (p := 2) (m := 236) (by decide +kernel) (by decide) phi236 (by decide +kernel)
theorem cell236 : Covered 236 237 := singleton (i := 236) (by rw [show 2*236 = 472 by decide, phi472]; decide +kernel)
theorem grid235x237 : Covered 235 237 := pair cell235 cell236
theorem grid234x237 : Covered 234 237 := pair cell234 grid235x237
theorem grid232x237 : Covered 232 237 := pair grid232x234 grid234x237
theorem grid228x237 : Covered 228 237 := pair grid228x232 grid232x237
theorem grid219x237 : Covered 219 237 := pair grid219x228 grid228x237
theorem phi237 : Nat.totient 237 = 156 := step (p := 3) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi474 : Nat.totient 474 = 156 := step (p := 2) (m := 237) (by decide +kernel) (by decide) phi237 (by decide +kernel)
theorem cell237 : Covered 237 238 := singleton (i := 237) (by rw [show 2*237 = 474 by decide, phi474]; decide +kernel)
theorem phi476 : Nat.totient 476 = 192 := step (p := 2) (m := 238) (by decide +kernel) (by decide) phi238 (by decide +kernel)
theorem cell238 : Covered 238 239 := singleton (i := 238) (by rw [show 2*238 = 476 by decide, phi476]; decide +kernel)
theorem grid237x239 : Covered 237 239 := pair cell237 cell238
theorem phi239 : Nat.totient 239 = 238 := step (p := 239) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi478 : Nat.totient 478 = 238 := step (p := 2) (m := 239) (by decide +kernel) (by decide) phi239 (by decide +kernel)
theorem cell239 : Covered 239 240 := singleton (i := 239) (by rw [show 2*239 = 478 by decide, phi478]; decide +kernel)
theorem phi480 : Nat.totient 480 = 128 := step (p := 2) (m := 240) (by decide +kernel) (by decide) phi240 (by decide +kernel)
theorem cell240 : Covered 240 241 := singleton (i := 240) (by rw [show 2*240 = 480 by decide, phi480]; decide +kernel)
theorem grid239x241 : Covered 239 241 := pair cell239 cell240
theorem grid237x241 : Covered 237 241 := pair grid237x239 grid239x241
theorem phi241 : Nat.totient 241 = 240 := step (p := 241) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi482 : Nat.totient 482 = 240 := step (p := 2) (m := 241) (by decide +kernel) (by decide) phi241 (by decide +kernel)
theorem cell241 : Covered 241 242 := singleton (i := 241) (by rw [show 2*241 = 482 by decide, phi482]; decide +kernel)
theorem phi484 : Nat.totient 484 = 220 := step (p := 2) (m := 242) (by decide +kernel) (by decide) phi242 (by decide +kernel)
theorem cell242 : Covered 242 243 := singleton (i := 242) (by rw [show 2*242 = 484 by decide, phi484]; decide +kernel)
theorem grid241x243 : Covered 241 243 := pair cell241 cell242
theorem phi243 : Nat.totient 243 = 162 := step (p := 3) (m := 81) (by decide +kernel) (by decide) phi81 (by decide +kernel)
theorem phi486 : Nat.totient 486 = 162 := step (p := 2) (m := 243) (by decide +kernel) (by decide) phi243 (by decide +kernel)
theorem cell243 : Covered 243 244 := singleton (i := 243) (by rw [show 2*243 = 486 by decide, phi486]; decide +kernel)
theorem phi488 : Nat.totient 488 = 240 := step (p := 2) (m := 244) (by decide +kernel) (by decide) phi244 (by decide +kernel)
theorem cell244 : Covered 244 245 := singleton (i := 244) (by rw [show 2*244 = 488 by decide, phi488]; decide +kernel)
theorem phi245 : Nat.totient 245 = 168 := step (p := 5) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem phi490 : Nat.totient 490 = 168 := step (p := 2) (m := 245) (by decide +kernel) (by decide) phi245 (by decide +kernel)
theorem cell245 : Covered 245 246 := singleton (i := 245) (by rw [show 2*245 = 490 by decide, phi490]; decide +kernel)
theorem grid244x246 : Covered 244 246 := pair cell244 cell245
theorem grid243x246 : Covered 243 246 := pair cell243 grid244x246
theorem grid241x246 : Covered 241 246 := pair grid241x243 grid243x246
theorem grid237x246 : Covered 237 246 := pair grid237x241 grid241x246
theorem phi492 : Nat.totient 492 = 160 := step (p := 2) (m := 246) (by decide +kernel) (by decide) phi246 (by decide +kernel)
theorem cell246 : Covered 246 247 := singleton (i := 246) (by rw [show 2*246 = 492 by decide, phi492]; decide +kernel)
theorem phi247 : Nat.totient 247 = 216 := step (p := 13) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi494 : Nat.totient 494 = 216 := step (p := 2) (m := 247) (by decide +kernel) (by decide) phi247 (by decide +kernel)
theorem cell247 : Covered 247 248 := singleton (i := 247) (by rw [show 2*247 = 494 by decide, phi494]; decide +kernel)
theorem grid246x248 : Covered 246 248 := pair cell246 cell247
theorem phi496 : Nat.totient 496 = 240 := step (p := 2) (m := 248) (by decide +kernel) (by decide) phi248 (by decide +kernel)
theorem cell248 : Covered 248 249 := singleton (i := 248) (by rw [show 2*248 = 496 by decide, phi496]; decide +kernel)
theorem phi249 : Nat.totient 249 = 164 := step (p := 3) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi498 : Nat.totient 498 = 164 := step (p := 2) (m := 249) (by decide +kernel) (by decide) phi249 (by decide +kernel)
theorem cell249 : Covered 249 250 := singleton (i := 249) (by rw [show 2*249 = 498 by decide, phi498]; decide +kernel)
theorem grid248x250 : Covered 248 250 := pair cell248 cell249
theorem grid246x250 : Covered 246 250 := pair grid246x248 grid248x250
theorem phi500 : Nat.totient 500 = 200 := step (p := 2) (m := 250) (by decide +kernel) (by decide) phi250 (by decide +kernel)
theorem cell250 : Covered 250 251 := singleton (i := 250) (by rw [show 2*250 = 500 by decide, phi500]; decide +kernel)
theorem phi251 : Nat.totient 251 = 250 := step (p := 251) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi502 : Nat.totient 502 = 250 := step (p := 2) (m := 251) (by decide +kernel) (by decide) phi251 (by decide +kernel)
theorem cell251 : Covered 251 252 := singleton (i := 251) (by rw [show 2*251 = 502 by decide, phi502]; decide +kernel)
theorem grid250x252 : Covered 250 252 := pair cell250 cell251
theorem phi504 : Nat.totient 504 = 144 := step (p := 2) (m := 252) (by decide +kernel) (by decide) phi252 (by decide +kernel)
theorem cell252 : Covered 252 253 := singleton (i := 252) (by rw [show 2*252 = 504 by decide, phi504]; decide +kernel)

end GoldbachEnergy.TailGrid
