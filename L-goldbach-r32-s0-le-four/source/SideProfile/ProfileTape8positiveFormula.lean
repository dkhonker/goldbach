module

public import SideProfile.ProfileTape8positive
public import SideProfile.ScaledBinding
public import SideProfile.ProfileFormula

@[expose] public section

open ScaledGrid GoldbachEnergy
namespace ProfileTape8positive
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem at_add (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.add, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .add a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_atan (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.atan, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .atan a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_exp (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.exp, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .exp a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_input (t : Nat → Step) (i l r : Nat) (z : Nat) (h : t i = ⟨.input z, l, r⟩) :
    expression t i = MathExpr.varRef z := by
  conv => lhs; rw [expression]
  simp [h, Tag.code, OpCode.expr]

private theorem at_inv (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.inv, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .inv a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_literal (t : Nat → Step) (i l r : Nat) (z : Int) (h : t i = ⟨.literal z, l, r⟩) :
    expression t i = MathExpr.rational (ScaledGrid.rational z) := by
  conv => lhs; rw [expression]
  simp [h, Tag.code, OpCode.expr]

private theorem at_log (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.log, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .log a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_max (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.max, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .max a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_min (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.min, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .min a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_mul (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.mul, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) {b : MathExpr} (hr : r < i) (hb : expression t r = b) :
    expression t i = MathExpr.binary .mul a b := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, hr, hb, Tag.code, OpCode.expr]

private theorem at_neg (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.neg, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .neg a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private theorem at_pi (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.pi, l, r⟩) :
    expression t i = MathExpr.pi := by
  conv => lhs; rw [expression]
  simp [h, Tag.code, OpCode.expr]

private theorem at_sqrt (t : Nat → Step) (i l r : Nat) (h : t i = ⟨.sqrt, l, r⟩) {a : MathExpr} (hl : l < i) (ha : expression t l = a) :
    expression t i = MathExpr.unary .sqrt a := by
  conv => lhs; rw [expression]
  simp [h, hl, ha, Tag.code, OpCode.expr]

private def e0 : MathExpr := MathExpr.rational (ScaledGrid.rational (0 : Int))
private theorem p0 : expression tape.fetch 0 = e0 :=
  at_literal tape.fetch 0 0 0 (0 : Int) (by rfl)

private def e1 : MathExpr := MathExpr.rational (ScaledGrid.rational (18268770466636286477546060408953537745699156787200000000000000000000 : Int))
private theorem p1 : expression tape.fetch 1 = e1 :=
  at_literal tape.fetch 1 0 0 (18268770466636286477546060408953537745699156787200000000000000000000 : Int) (by rfl)

private def e2 : MathExpr := MathExpr.pi
private theorem p2 : expression tape.fetch 2 = e2 :=
  at_pi tape.fetch 2 0 0 (by rfl)

private def e3 : MathExpr := MathExpr.binary .mul e1 e2
private theorem p3 : expression tape.fetch 3 = e3 :=
  at_mul tape.fetch 3 1 2 (by rfl) (by decide) p1 (by decide) p2

private def e4 : MathExpr := MathExpr.unary .sqrt e3
private theorem p4 : expression tape.fetch 4 = e4 :=
  at_sqrt tape.fetch 4 3 0 (by rfl) (by decide) p3

private def e5 : MathExpr := MathExpr.rational (ScaledGrid.rational (9134385233318143238773030204476768872849578393600000000000000000000 : Int))
private theorem p5 : expression tape.fetch 5 = e5 :=
  at_literal tape.fetch 5 0 0 (9134385233318143238773030204476768872849578393600000000000000000000 : Int) (by rfl)

private def e6 : MathExpr := MathExpr.binary .mul e4 e5
private theorem p6 : expression tape.fetch 6 = e6 :=
  at_mul tape.fetch 6 4 5 (by rfl) (by decide) p4 (by decide) p5

private def e7 : MathExpr := MathExpr.binary .add e5 e5
private theorem p7 : expression tape.fetch 7 = e7 :=
  at_add tape.fetch 7 5 5 (by rfl) (by decide) p5 (by decide) p5

private def e8 : MathExpr := MathExpr.unary .inv e1
private theorem p8 : expression tape.fetch 8 = e8 :=
  at_inv tape.fetch 8 1 0 (by rfl) (by decide) p1

private def e9 : MathExpr := MathExpr.binary .mul e7 e8
private theorem p9 : expression tape.fetch 9 = e9 :=
  at_mul tape.fetch 9 7 8 (by rfl) (by decide) p7 (by decide) p8

private def e10 : MathExpr := MathExpr.unary .inv e9
private theorem p10 : expression tape.fetch 10 = e10 :=
  at_inv tape.fetch 10 9 0 (by rfl) (by decide) p9

private def e11 : MathExpr := MathExpr.binary .mul e2 e10
private theorem p11 : expression tape.fetch 11 = e11 :=
  at_mul tape.fetch 11 2 10 (by rfl) (by decide) p2 (by decide) p10

private def e12 : MathExpr := MathExpr.unary .sqrt e11
private theorem p12 : expression tape.fetch 12 = e12 :=
  at_sqrt tape.fetch 12 11 0 (by rfl) (by decide) p11

private def e13 : MathExpr := MathExpr.varRef 8
private theorem p13 : expression tape.fetch 13 = e13 :=
  at_input tape.fetch 13 0 0 8 (by rfl)

private def e14 : MathExpr := MathExpr.binary .mul e3 e13
private theorem p14 : expression tape.fetch 14 = e14 :=
  at_mul tape.fetch 14 3 13 (by rfl) (by decide) p3 (by decide) p13

private def e15 : MathExpr := MathExpr.unary .atan e14
private theorem p15 : expression tape.fetch 15 = e15 :=
  at_atan tape.fetch 15 14 0 (by rfl) (by decide) p14

private def e16 : MathExpr := MathExpr.varRef 5
private theorem p16 : expression tape.fetch 16 = e16 :=
  at_input tape.fetch 16 0 0 5 (by rfl)

private def e17 : MathExpr := MathExpr.binary .mul e15 e16
private theorem p17 : expression tape.fetch 17 = e17 :=
  at_mul tape.fetch 17 15 16 (by rfl) (by decide) p15 (by decide) p16

private def e18 : MathExpr := MathExpr.unary .exp e17
private theorem p18 : expression tape.fetch 18 = e18 :=
  at_exp tape.fetch 18 17 0 (by rfl) (by decide) p17

private def e19 : MathExpr := MathExpr.binary .mul e12 e18
private theorem p19 : expression tape.fetch 19 = e19 :=
  at_mul tape.fetch 19 12 18 (by rfl) (by decide) p12 (by decide) p18

private def e20 : MathExpr := MathExpr.binary .min e6 e19
private theorem p20 : expression tape.fetch 20 = e20 :=
  at_min tape.fetch 20 6 19 (by rfl) (by decide) p6 (by decide) p19

private def e21 : MathExpr := MathExpr.varRef 7
private theorem p21 : expression tape.fetch 21 = e21 :=
  at_input tape.fetch 21 0 0 7 (by rfl)

private def e22 : MathExpr := MathExpr.binary .mul e3 e21
private theorem p22 : expression tape.fetch 22 = e22 :=
  at_mul tape.fetch 22 3 21 (by rfl) (by decide) p3 (by decide) p21

private def e23 : MathExpr := MathExpr.unary .inv e22
private theorem p23 : expression tape.fetch 23 = e23 :=
  at_inv tape.fetch 23 22 0 (by rfl) (by decide) p22

private def e24 : MathExpr := MathExpr.binary .mul e5 e23
private theorem p24 : expression tape.fetch 24 = e24 :=
  at_mul tape.fetch 24 5 23 (by rfl) (by decide) p5 (by decide) p23

private def e25 : MathExpr := MathExpr.unary .atan e24
private theorem p25 : expression tape.fetch 25 = e25 :=
  at_atan tape.fetch 25 24 0 (by rfl) (by decide) p24

private def e26 : MathExpr := MathExpr.binary .mul e25 e16
private theorem p26 : expression tape.fetch 26 = e26 :=
  at_mul tape.fetch 26 25 16 (by rfl) (by decide) p25 (by decide) p16

private def e27 : MathExpr := MathExpr.unary .neg e26
private theorem p27 : expression tape.fetch 27 = e27 :=
  at_neg tape.fetch 27 26 0 (by rfl) (by decide) p26

private def e28 : MathExpr := MathExpr.unary .exp e27
private theorem p28 : expression tape.fetch 28 = e28 :=
  at_exp tape.fetch 28 27 0 (by rfl) (by decide) p27

private def e29 : MathExpr := MathExpr.binary .mul e4 e28
private theorem p29 : expression tape.fetch 29 = e29 :=
  at_mul tape.fetch 29 4 28 (by rfl) (by decide) p4 (by decide) p28

private def e30 : MathExpr := MathExpr.binary .mul e2 e16
private theorem p30 : expression tape.fetch 30 = e30 :=
  at_mul tape.fetch 30 2 16 (by rfl) (by decide) p2 (by decide) p16

private def e31 : MathExpr := MathExpr.unary .exp e30
private theorem p31 : expression tape.fetch 31 = e31 :=
  at_exp tape.fetch 31 30 0 (by rfl) (by decide) p30

private def e32 : MathExpr := MathExpr.unary .inv e31
private theorem p32 : expression tape.fetch 32 = e32 :=
  at_inv tape.fetch 32 31 0 (by rfl) (by decide) p31

private def e33 : MathExpr := MathExpr.binary .add e31 e32
private theorem p33 : expression tape.fetch 33 = e33 :=
  at_add tape.fetch 33 31 32 (by rfl) (by decide) p31 (by decide) p32

private def e34 : MathExpr := MathExpr.binary .mul e33 e8
private theorem p34 : expression tape.fetch 34 = e34 :=
  at_mul tape.fetch 34 33 8 (by rfl) (by decide) p33 (by decide) p8

private def e35 : MathExpr := MathExpr.unary .inv e34
private theorem p35 : expression tape.fetch 35 = e35 :=
  at_inv tape.fetch 35 34 0 (by rfl) (by decide) p34

private def e36 : MathExpr := MathExpr.binary .mul e2 e35
private theorem p36 : expression tape.fetch 36 = e36 :=
  at_mul tape.fetch 36 2 35 (by rfl) (by decide) p2 (by decide) p35

private def e37 : MathExpr := MathExpr.unary .sqrt e36
private theorem p37 : expression tape.fetch 37 = e37 :=
  at_sqrt tape.fetch 37 36 0 (by rfl) (by decide) p36

private def e38 : MathExpr := MathExpr.unary .atan e22
private theorem p38 : expression tape.fetch 38 = e38 :=
  at_atan tape.fetch 38 22 0 (by rfl) (by decide) p22

private def e39 : MathExpr := MathExpr.binary .mul e38 e16
private theorem p39 : expression tape.fetch 39 = e39 :=
  at_mul tape.fetch 39 38 16 (by rfl) (by decide) p38 (by decide) p16

private def e40 : MathExpr := MathExpr.unary .exp e39
private theorem p40 : expression tape.fetch 40 = e40 :=
  at_exp tape.fetch 40 39 0 (by rfl) (by decide) p39

private def e41 : MathExpr := MathExpr.binary .mul e40 e40
private theorem p41 : expression tape.fetch 41 = e41 :=
  at_mul tape.fetch 41 40 40 (by rfl) (by decide) p40 (by decide) p40

private def e42 : MathExpr := MathExpr.binary .mul e37 e41
private theorem p42 : expression tape.fetch 42 = e42 :=
  at_mul tape.fetch 42 37 41 (by rfl) (by decide) p37 (by decide) p41

private def e43 : MathExpr := MathExpr.binary .min e29 e42
private theorem p43 : expression tape.fetch 43 = e43 :=
  at_min tape.fetch 43 29 42 (by rfl) (by decide) p29 (by decide) p42

private def e44 : MathExpr := MathExpr.unary .neg e43
private theorem p44 : expression tape.fetch 44 = e44 :=
  at_neg tape.fetch 44 43 0 (by rfl) (by decide) p43

private def e45 : MathExpr := MathExpr.binary .add e20 e44
private theorem p45 : expression tape.fetch 45 = e45 :=
  at_add tape.fetch 45 20 44 (by rfl) (by decide) p20 (by decide) p44

private def e46 : MathExpr := MathExpr.binary .max e45 e0
private theorem p46 : expression tape.fetch 46 = e46 :=
  at_max tape.fetch 46 45 0 (by rfl) (by decide) p45 (by decide) p0

private def e47 : MathExpr := MathExpr.rational (ScaledGrid.rational (91343852333181432387730302044767688728495783936000000000000000000000 : Int))
private theorem p47 : expression tape.fetch 47 = e47 :=
  at_literal tape.fetch 47 0 0 (91343852333181432387730302044767688728495783936000000000000000000000 : Int) (by rfl)

private def e48 : MathExpr := MathExpr.rational (ScaledGrid.rational (20552366774965822287239317960072729963911551385600000000000000000000 : Int))
private theorem p48 : expression tape.fetch 48 = e48 :=
  at_literal tape.fetch 48 0 0 (20552366774965822287239317960072729963911551385600000000000000000000 : Int) (by rfl)

private def e49 : MathExpr := MathExpr.binary .mul e5 e16
private theorem p49 : expression tape.fetch 49 = e49 :=
  at_mul tape.fetch 49 5 16 (by rfl) (by decide) p5 (by decide) p16

private def e50 : MathExpr := MathExpr.binary .mul e49 e49
private theorem p50 : expression tape.fetch 50 = e50 :=
  at_mul tape.fetch 50 49 49 (by rfl) (by decide) p49 (by decide) p49

private def e51 : MathExpr := MathExpr.binary .add e48 e50
private theorem p51 : expression tape.fetch 51 = e51 :=
  at_add tape.fetch 51 48 50 (by rfl) (by decide) p48 (by decide) p50

private def e52 : MathExpr := MathExpr.unary .sqrt e51
private theorem p52 : expression tape.fetch 52 = e52 :=
  at_sqrt tape.fetch 52 51 0 (by rfl) (by decide) p51

private def e53 : MathExpr := MathExpr.unary .inv e52
private theorem p53 : expression tape.fetch 53 = e53 :=
  at_inv tape.fetch 53 52 0 (by rfl) (by decide) p52

private def e54 : MathExpr := MathExpr.binary .mul e47 e53
private theorem p54 : expression tape.fetch 54 = e54 :=
  at_mul tape.fetch 54 47 53 (by rfl) (by decide) p47 (by decide) p53

private def e55 : MathExpr := MathExpr.unary .log e54
private theorem p55 : expression tape.fetch 55 = e55 :=
  at_log tape.fetch 55 54 0 (by rfl) (by decide) p54

private def e56 : MathExpr := MathExpr.unary .inv e55
private theorem p56 : expression tape.fetch 56 = e56 :=
  at_inv tape.fetch 56 55 0 (by rfl) (by decide) p55

private def e57 : MathExpr := MathExpr.binary .mul e46 e56
private theorem p57 : expression tape.fetch 57 = e57 :=
  at_mul tape.fetch 57 46 56 (by rfl) (by decide) p46 (by decide) p56

private def e58 : MathExpr := MathExpr.binary .add e0 e57
private theorem p58 : expression tape.fetch 58 = e58 :=
  at_add tape.fetch 58 0 57 (by rfl) (by decide) p0 (by decide) p57

private def e59 : MathExpr := MathExpr.unary .inv e14
private theorem p59 : expression tape.fetch 59 = e59 :=
  at_inv tape.fetch 59 14 0 (by rfl) (by decide) p14

private def e60 : MathExpr := MathExpr.binary .mul e5 e59
private theorem p60 : expression tape.fetch 60 = e60 :=
  at_mul tape.fetch 60 5 59 (by rfl) (by decide) p5 (by decide) p59

private def e61 : MathExpr := MathExpr.unary .atan e60
private theorem p61 : expression tape.fetch 61 = e61 :=
  at_atan tape.fetch 61 60 0 (by rfl) (by decide) p60

private def e62 : MathExpr := MathExpr.binary .mul e61 e16
private theorem p62 : expression tape.fetch 62 = e62 :=
  at_mul tape.fetch 62 61 16 (by rfl) (by decide) p61 (by decide) p16

private def e63 : MathExpr := MathExpr.unary .neg e62
private theorem p63 : expression tape.fetch 63 = e63 :=
  at_neg tape.fetch 63 62 0 (by rfl) (by decide) p62

private def e64 : MathExpr := MathExpr.unary .exp e63
private theorem p64 : expression tape.fetch 64 = e64 :=
  at_exp tape.fetch 64 63 0 (by rfl) (by decide) p63

private def e65 : MathExpr := MathExpr.binary .mul e4 e64
private theorem p65 : expression tape.fetch 65 = e65 :=
  at_mul tape.fetch 65 4 64 (by rfl) (by decide) p4 (by decide) p64

private def e66 : MathExpr := MathExpr.binary .mul e18 e18
private theorem p66 : expression tape.fetch 66 = e66 :=
  at_mul tape.fetch 66 18 18 (by rfl) (by decide) p18 (by decide) p18

private def e67 : MathExpr := MathExpr.binary .mul e37 e66
private theorem p67 : expression tape.fetch 67 = e67 :=
  at_mul tape.fetch 67 37 66 (by rfl) (by decide) p37 (by decide) p66

private def e68 : MathExpr := MathExpr.binary .min e65 e67
private theorem p68 : expression tape.fetch 68 = e68 :=
  at_min tape.fetch 68 65 67 (by rfl) (by decide) p65 (by decide) p67

private def e69 : MathExpr := MathExpr.binary .mul e28 e28
private theorem p69 : expression tape.fetch 69 = e69 :=
  at_mul tape.fetch 69 28 28 (by rfl) (by decide) p28 (by decide) p28

private def e70 : MathExpr := MathExpr.binary .mul e4 e69
private theorem p70 : expression tape.fetch 70 = e70 :=
  at_mul tape.fetch 70 4 69 (by rfl) (by decide) p4 (by decide) p69

private def e71 : MathExpr := MathExpr.binary .mul e31 e31
private theorem p71 : expression tape.fetch 71 = e71 :=
  at_mul tape.fetch 71 31 31 (by rfl) (by decide) p31 (by decide) p31

private def e72 : MathExpr := MathExpr.binary .mul e32 e32
private theorem p72 : expression tape.fetch 72 = e72 :=
  at_mul tape.fetch 72 32 32 (by rfl) (by decide) p32 (by decide) p32

private def e73 : MathExpr := MathExpr.binary .add e71 e72
private theorem p73 : expression tape.fetch 73 = e73 :=
  at_add tape.fetch 73 71 72 (by rfl) (by decide) p71 (by decide) p72

private def e74 : MathExpr := MathExpr.binary .mul e73 e8
private theorem p74 : expression tape.fetch 74 = e74 :=
  at_mul tape.fetch 74 73 8 (by rfl) (by decide) p73 (by decide) p8

private def e75 : MathExpr := MathExpr.unary .inv e74
private theorem p75 : expression tape.fetch 75 = e75 :=
  at_inv tape.fetch 75 74 0 (by rfl) (by decide) p74

private def e76 : MathExpr := MathExpr.binary .mul e2 e75
private theorem p76 : expression tape.fetch 76 = e76 :=
  at_mul tape.fetch 76 2 75 (by rfl) (by decide) p2 (by decide) p75

private def e77 : MathExpr := MathExpr.unary .sqrt e76
private theorem p77 : expression tape.fetch 77 = e77 :=
  at_sqrt tape.fetch 77 76 0 (by rfl) (by decide) p76

private def e78 : MathExpr := MathExpr.binary .mul e41 e40
private theorem p78 : expression tape.fetch 78 = e78 :=
  at_mul tape.fetch 78 41 40 (by rfl) (by decide) p41 (by decide) p40

private def e79 : MathExpr := MathExpr.binary .mul e77 e78
private theorem p79 : expression tape.fetch 79 = e79 :=
  at_mul tape.fetch 79 77 78 (by rfl) (by decide) p77 (by decide) p78

private def e80 : MathExpr := MathExpr.binary .min e70 e79
private theorem p80 : expression tape.fetch 80 = e80 :=
  at_min tape.fetch 80 70 79 (by rfl) (by decide) p70 (by decide) p79

private def e81 : MathExpr := MathExpr.unary .neg e80
private theorem p81 : expression tape.fetch 81 = e81 :=
  at_neg tape.fetch 81 80 0 (by rfl) (by decide) p80

private def e82 : MathExpr := MathExpr.binary .add e68 e81
private theorem p82 : expression tape.fetch 82 = e82 :=
  at_add tape.fetch 82 68 81 (by rfl) (by decide) p68 (by decide) p81

private def e83 : MathExpr := MathExpr.binary .max e82 e0
private theorem p83 : expression tape.fetch 83 = e83 :=
  at_max tape.fetch 83 82 0 (by rfl) (by decide) p82 (by decide) p0

private def e84 : MathExpr := MathExpr.binary .mul e1 e16
private theorem p84 : expression tape.fetch 84 = e84 :=
  at_mul tape.fetch 84 1 16 (by rfl) (by decide) p1 (by decide) p16

private def e85 : MathExpr := MathExpr.binary .mul e84 e84
private theorem p85 : expression tape.fetch 85 = e85 :=
  at_mul tape.fetch 85 84 84 (by rfl) (by decide) p84 (by decide) p84

private def e86 : MathExpr := MathExpr.binary .add e48 e85
private theorem p86 : expression tape.fetch 86 = e86 :=
  at_add tape.fetch 86 48 85 (by rfl) (by decide) p48 (by decide) p85

private def e87 : MathExpr := MathExpr.unary .sqrt e86
private theorem p87 : expression tape.fetch 87 = e87 :=
  at_sqrt tape.fetch 87 86 0 (by rfl) (by decide) p86

private def e88 : MathExpr := MathExpr.unary .inv e87
private theorem p88 : expression tape.fetch 88 = e88 :=
  at_inv tape.fetch 88 87 0 (by rfl) (by decide) p87

private def e89 : MathExpr := MathExpr.binary .mul e47 e88
private theorem p89 : expression tape.fetch 89 = e89 :=
  at_mul tape.fetch 89 47 88 (by rfl) (by decide) p47 (by decide) p88

private def e90 : MathExpr := MathExpr.unary .log e89
private theorem p90 : expression tape.fetch 90 = e90 :=
  at_log tape.fetch 90 89 0 (by rfl) (by decide) p89

private def e91 : MathExpr := MathExpr.unary .inv e90
private theorem p91 : expression tape.fetch 91 = e91 :=
  at_inv tape.fetch 91 90 0 (by rfl) (by decide) p90

private def e92 : MathExpr := MathExpr.binary .mul e83 e91
private theorem p92 : expression tape.fetch 92 = e92 :=
  at_mul tape.fetch 92 83 91 (by rfl) (by decide) p83 (by decide) p91

private def e93 : MathExpr := MathExpr.binary .add e58 e92
private theorem p93 : expression tape.fetch 93 = e93 :=
  at_add tape.fetch 93 58 92 (by rfl) (by decide) p58 (by decide) p92

private def e94 : MathExpr := MathExpr.binary .mul e64 e64
private theorem p94 : expression tape.fetch 94 = e94 :=
  at_mul tape.fetch 94 64 64 (by rfl) (by decide) p64 (by decide) p64

private def e95 : MathExpr := MathExpr.binary .mul e4 e94
private theorem p95 : expression tape.fetch 95 = e95 :=
  at_mul tape.fetch 95 4 94 (by rfl) (by decide) p4 (by decide) p94

private def e96 : MathExpr := MathExpr.binary .mul e66 e18
private theorem p96 : expression tape.fetch 96 = e96 :=
  at_mul tape.fetch 96 66 18 (by rfl) (by decide) p66 (by decide) p18

private def e97 : MathExpr := MathExpr.binary .mul e77 e96
private theorem p97 : expression tape.fetch 97 = e97 :=
  at_mul tape.fetch 97 77 96 (by rfl) (by decide) p77 (by decide) p96

private def e98 : MathExpr := MathExpr.binary .min e95 e97
private theorem p98 : expression tape.fetch 98 = e98 :=
  at_min tape.fetch 98 95 97 (by rfl) (by decide) p95 (by decide) p97

private def e99 : MathExpr := MathExpr.binary .mul e69 e28
private theorem p99 : expression tape.fetch 99 = e99 :=
  at_mul tape.fetch 99 69 28 (by rfl) (by decide) p69 (by decide) p28

private def e100 : MathExpr := MathExpr.binary .mul e4 e99
private theorem p100 : expression tape.fetch 100 = e100 :=
  at_mul tape.fetch 100 4 99 (by rfl) (by decide) p4 (by decide) p99

private def e101 : MathExpr := MathExpr.binary .mul e71 e31
private theorem p101 : expression tape.fetch 101 = e101 :=
  at_mul tape.fetch 101 71 31 (by rfl) (by decide) p71 (by decide) p31

private def e102 : MathExpr := MathExpr.binary .mul e72 e32
private theorem p102 : expression tape.fetch 102 = e102 :=
  at_mul tape.fetch 102 72 32 (by rfl) (by decide) p72 (by decide) p32

private def e103 : MathExpr := MathExpr.binary .add e101 e102
private theorem p103 : expression tape.fetch 103 = e103 :=
  at_add tape.fetch 103 101 102 (by rfl) (by decide) p101 (by decide) p102

private def e104 : MathExpr := MathExpr.binary .mul e103 e8
private theorem p104 : expression tape.fetch 104 = e104 :=
  at_mul tape.fetch 104 103 8 (by rfl) (by decide) p103 (by decide) p8

private def e105 : MathExpr := MathExpr.unary .inv e104
private theorem p105 : expression tape.fetch 105 = e105 :=
  at_inv tape.fetch 105 104 0 (by rfl) (by decide) p104

private def e106 : MathExpr := MathExpr.binary .mul e2 e105
private theorem p106 : expression tape.fetch 106 = e106 :=
  at_mul tape.fetch 106 2 105 (by rfl) (by decide) p2 (by decide) p105

private def e107 : MathExpr := MathExpr.unary .sqrt e106
private theorem p107 : expression tape.fetch 107 = e107 :=
  at_sqrt tape.fetch 107 106 0 (by rfl) (by decide) p106

private def e108 : MathExpr := MathExpr.binary .mul e41 e41
private theorem p108 : expression tape.fetch 108 = e108 :=
  at_mul tape.fetch 108 41 41 (by rfl) (by decide) p41 (by decide) p41

private def e109 : MathExpr := MathExpr.binary .mul e107 e108
private theorem p109 : expression tape.fetch 109 = e109 :=
  at_mul tape.fetch 109 107 108 (by rfl) (by decide) p107 (by decide) p108

private def e110 : MathExpr := MathExpr.binary .min e100 e109
private theorem p110 : expression tape.fetch 110 = e110 :=
  at_min tape.fetch 110 100 109 (by rfl) (by decide) p100 (by decide) p109

private def e111 : MathExpr := MathExpr.unary .neg e110
private theorem p111 : expression tape.fetch 111 = e111 :=
  at_neg tape.fetch 111 110 0 (by rfl) (by decide) p110

private def e112 : MathExpr := MathExpr.binary .add e98 e111
private theorem p112 : expression tape.fetch 112 = e112 :=
  at_add tape.fetch 112 98 111 (by rfl) (by decide) p98 (by decide) p111

private def e113 : MathExpr := MathExpr.binary .max e112 e0
private theorem p113 : expression tape.fetch 113 = e113 :=
  at_max tape.fetch 113 112 0 (by rfl) (by decide) p112 (by decide) p0

private def e114 : MathExpr := MathExpr.rational (ScaledGrid.rational (27403155699954429716319090613430306618548735180800000000000000000000 : Int))
private theorem p114 : expression tape.fetch 114 = e114 :=
  at_literal tape.fetch 114 0 0 (27403155699954429716319090613430306618548735180800000000000000000000 : Int) (by rfl)

private def e115 : MathExpr := MathExpr.binary .mul e114 e16
private theorem p115 : expression tape.fetch 115 = e115 :=
  at_mul tape.fetch 115 114 16 (by rfl) (by decide) p114 (by decide) p16

private def e116 : MathExpr := MathExpr.binary .mul e115 e115
private theorem p116 : expression tape.fetch 116 = e116 :=
  at_mul tape.fetch 116 115 115 (by rfl) (by decide) p115 (by decide) p115

private def e117 : MathExpr := MathExpr.binary .add e48 e116
private theorem p117 : expression tape.fetch 117 = e117 :=
  at_add tape.fetch 117 48 116 (by rfl) (by decide) p48 (by decide) p116

private def e118 : MathExpr := MathExpr.unary .sqrt e117
private theorem p118 : expression tape.fetch 118 = e118 :=
  at_sqrt tape.fetch 118 117 0 (by rfl) (by decide) p117

private def e119 : MathExpr := MathExpr.unary .inv e118
private theorem p119 : expression tape.fetch 119 = e119 :=
  at_inv tape.fetch 119 118 0 (by rfl) (by decide) p118

private def e120 : MathExpr := MathExpr.binary .mul e47 e119
private theorem p120 : expression tape.fetch 120 = e120 :=
  at_mul tape.fetch 120 47 119 (by rfl) (by decide) p47 (by decide) p119

private def e121 : MathExpr := MathExpr.unary .log e120
private theorem p121 : expression tape.fetch 121 = e121 :=
  at_log tape.fetch 121 120 0 (by rfl) (by decide) p120

private def e122 : MathExpr := MathExpr.unary .inv e121
private theorem p122 : expression tape.fetch 122 = e122 :=
  at_inv tape.fetch 122 121 0 (by rfl) (by decide) p121

private def e123 : MathExpr := MathExpr.binary .mul e113 e122
private theorem p123 : expression tape.fetch 123 = e123 :=
  at_mul tape.fetch 123 113 122 (by rfl) (by decide) p113 (by decide) p122

private def e124 : MathExpr := MathExpr.binary .add e93 e123
private theorem p124 : expression tape.fetch 124 = e124 :=
  at_add tape.fetch 124 93 123 (by rfl) (by decide) p93 (by decide) p123

private def e125 : MathExpr := MathExpr.binary .mul e94 e64
private theorem p125 : expression tape.fetch 125 = e125 :=
  at_mul tape.fetch 125 94 64 (by rfl) (by decide) p94 (by decide) p64

private def e126 : MathExpr := MathExpr.binary .mul e4 e125
private theorem p126 : expression tape.fetch 126 = e126 :=
  at_mul tape.fetch 126 4 125 (by rfl) (by decide) p4 (by decide) p125

private def e127 : MathExpr := MathExpr.binary .mul e66 e66
private theorem p127 : expression tape.fetch 127 = e127 :=
  at_mul tape.fetch 127 66 66 (by rfl) (by decide) p66 (by decide) p66

private def e128 : MathExpr := MathExpr.binary .mul e107 e127
private theorem p128 : expression tape.fetch 128 = e128 :=
  at_mul tape.fetch 128 107 127 (by rfl) (by decide) p107 (by decide) p127

private def e129 : MathExpr := MathExpr.binary .min e126 e128
private theorem p129 : expression tape.fetch 129 = e129 :=
  at_min tape.fetch 129 126 128 (by rfl) (by decide) p126 (by decide) p128

private def e130 : MathExpr := MathExpr.binary .mul e69 e69
private theorem p130 : expression tape.fetch 130 = e130 :=
  at_mul tape.fetch 130 69 69 (by rfl) (by decide) p69 (by decide) p69

private def e131 : MathExpr := MathExpr.binary .mul e4 e130
private theorem p131 : expression tape.fetch 131 = e131 :=
  at_mul tape.fetch 131 4 130 (by rfl) (by decide) p4 (by decide) p130

private def e132 : MathExpr := MathExpr.binary .mul e71 e71
private theorem p132 : expression tape.fetch 132 = e132 :=
  at_mul tape.fetch 132 71 71 (by rfl) (by decide) p71 (by decide) p71

private def e133 : MathExpr := MathExpr.binary .mul e72 e72
private theorem p133 : expression tape.fetch 133 = e133 :=
  at_mul tape.fetch 133 72 72 (by rfl) (by decide) p72 (by decide) p72

private def e134 : MathExpr := MathExpr.binary .add e132 e133
private theorem p134 : expression tape.fetch 134 = e134 :=
  at_add tape.fetch 134 132 133 (by rfl) (by decide) p132 (by decide) p133

private def e135 : MathExpr := MathExpr.binary .mul e134 e8
private theorem p135 : expression tape.fetch 135 = e135 :=
  at_mul tape.fetch 135 134 8 (by rfl) (by decide) p134 (by decide) p8

private def e136 : MathExpr := MathExpr.unary .inv e135
private theorem p136 : expression tape.fetch 136 = e136 :=
  at_inv tape.fetch 136 135 0 (by rfl) (by decide) p135

private def e137 : MathExpr := MathExpr.binary .mul e2 e136
private theorem p137 : expression tape.fetch 137 = e137 :=
  at_mul tape.fetch 137 2 136 (by rfl) (by decide) p2 (by decide) p136

private def e138 : MathExpr := MathExpr.unary .sqrt e137
private theorem p138 : expression tape.fetch 138 = e138 :=
  at_sqrt tape.fetch 138 137 0 (by rfl) (by decide) p137

private def e139 : MathExpr := MathExpr.binary .mul e108 e40
private theorem p139 : expression tape.fetch 139 = e139 :=
  at_mul tape.fetch 139 108 40 (by rfl) (by decide) p108 (by decide) p40

private def e140 : MathExpr := MathExpr.binary .mul e138 e139
private theorem p140 : expression tape.fetch 140 = e140 :=
  at_mul tape.fetch 140 138 139 (by rfl) (by decide) p138 (by decide) p139

private def e141 : MathExpr := MathExpr.binary .min e131 e140
private theorem p141 : expression tape.fetch 141 = e141 :=
  at_min tape.fetch 141 131 140 (by rfl) (by decide) p131 (by decide) p140

private def e142 : MathExpr := MathExpr.unary .neg e141
private theorem p142 : expression tape.fetch 142 = e142 :=
  at_neg tape.fetch 142 141 0 (by rfl) (by decide) p141

private def e143 : MathExpr := MathExpr.binary .add e129 e142
private theorem p143 : expression tape.fetch 143 = e143 :=
  at_add tape.fetch 143 129 142 (by rfl) (by decide) p129 (by decide) p142

private def e144 : MathExpr := MathExpr.binary .max e143 e0
private theorem p144 : expression tape.fetch 144 = e144 :=
  at_max tape.fetch 144 143 0 (by rfl) (by decide) p143 (by decide) p0

private def e145 : MathExpr := MathExpr.rational (ScaledGrid.rational (36537540933272572955092120817907075491398313574400000000000000000000 : Int))
private theorem p145 : expression tape.fetch 145 = e145 :=
  at_literal tape.fetch 145 0 0 (36537540933272572955092120817907075491398313574400000000000000000000 : Int) (by rfl)

private def e146 : MathExpr := MathExpr.binary .mul e145 e16
private theorem p146 : expression tape.fetch 146 = e146 :=
  at_mul tape.fetch 146 145 16 (by rfl) (by decide) p145 (by decide) p16

private def e147 : MathExpr := MathExpr.binary .mul e146 e146
private theorem p147 : expression tape.fetch 147 = e147 :=
  at_mul tape.fetch 147 146 146 (by rfl) (by decide) p146 (by decide) p146

private def e148 : MathExpr := MathExpr.binary .add e48 e147
private theorem p148 : expression tape.fetch 148 = e148 :=
  at_add tape.fetch 148 48 147 (by rfl) (by decide) p48 (by decide) p147

private def e149 : MathExpr := MathExpr.unary .sqrt e148
private theorem p149 : expression tape.fetch 149 = e149 :=
  at_sqrt tape.fetch 149 148 0 (by rfl) (by decide) p148

private def e150 : MathExpr := MathExpr.unary .inv e149
private theorem p150 : expression tape.fetch 150 = e150 :=
  at_inv tape.fetch 150 149 0 (by rfl) (by decide) p149

private def e151 : MathExpr := MathExpr.binary .mul e47 e150
private theorem p151 : expression tape.fetch 151 = e151 :=
  at_mul tape.fetch 151 47 150 (by rfl) (by decide) p47 (by decide) p150

private def e152 : MathExpr := MathExpr.unary .log e151
private theorem p152 : expression tape.fetch 152 = e152 :=
  at_log tape.fetch 152 151 0 (by rfl) (by decide) p151

private def e153 : MathExpr := MathExpr.unary .inv e152
private theorem p153 : expression tape.fetch 153 = e153 :=
  at_inv tape.fetch 153 152 0 (by rfl) (by decide) p152

private def e154 : MathExpr := MathExpr.binary .mul e144 e153
private theorem p154 : expression tape.fetch 154 = e154 :=
  at_mul tape.fetch 154 144 153 (by rfl) (by decide) p144 (by decide) p153

private def e155 : MathExpr := MathExpr.binary .add e124 e154
private theorem p155 : expression tape.fetch 155 = e155 :=
  at_add tape.fetch 155 124 154 (by rfl) (by decide) p124 (by decide) p154

private def e156 : MathExpr := MathExpr.binary .mul e94 e94
private theorem p156 : expression tape.fetch 156 = e156 :=
  at_mul tape.fetch 156 94 94 (by rfl) (by decide) p94 (by decide) p94

private def e157 : MathExpr := MathExpr.binary .mul e4 e156
private theorem p157 : expression tape.fetch 157 = e157 :=
  at_mul tape.fetch 157 4 156 (by rfl) (by decide) p4 (by decide) p156

private def e158 : MathExpr := MathExpr.binary .mul e127 e18
private theorem p158 : expression tape.fetch 158 = e158 :=
  at_mul tape.fetch 158 127 18 (by rfl) (by decide) p127 (by decide) p18

private def e159 : MathExpr := MathExpr.binary .mul e138 e158
private theorem p159 : expression tape.fetch 159 = e159 :=
  at_mul tape.fetch 159 138 158 (by rfl) (by decide) p138 (by decide) p158

private def e160 : MathExpr := MathExpr.binary .min e157 e159
private theorem p160 : expression tape.fetch 160 = e160 :=
  at_min tape.fetch 160 157 159 (by rfl) (by decide) p157 (by decide) p159

private def e161 : MathExpr := MathExpr.binary .mul e130 e28
private theorem p161 : expression tape.fetch 161 = e161 :=
  at_mul tape.fetch 161 130 28 (by rfl) (by decide) p130 (by decide) p28

private def e162 : MathExpr := MathExpr.binary .mul e4 e161
private theorem p162 : expression tape.fetch 162 = e162 :=
  at_mul tape.fetch 162 4 161 (by rfl) (by decide) p4 (by decide) p161

private def e163 : MathExpr := MathExpr.binary .mul e132 e31
private theorem p163 : expression tape.fetch 163 = e163 :=
  at_mul tape.fetch 163 132 31 (by rfl) (by decide) p132 (by decide) p31

private def e164 : MathExpr := MathExpr.binary .mul e133 e32
private theorem p164 : expression tape.fetch 164 = e164 :=
  at_mul tape.fetch 164 133 32 (by rfl) (by decide) p133 (by decide) p32

private def e165 : MathExpr := MathExpr.binary .add e163 e164
private theorem p165 : expression tape.fetch 165 = e165 :=
  at_add tape.fetch 165 163 164 (by rfl) (by decide) p163 (by decide) p164

private def e166 : MathExpr := MathExpr.binary .mul e165 e8
private theorem p166 : expression tape.fetch 166 = e166 :=
  at_mul tape.fetch 166 165 8 (by rfl) (by decide) p165 (by decide) p8

private def e167 : MathExpr := MathExpr.unary .inv e166
private theorem p167 : expression tape.fetch 167 = e167 :=
  at_inv tape.fetch 167 166 0 (by rfl) (by decide) p166

private def e168 : MathExpr := MathExpr.binary .mul e2 e167
private theorem p168 : expression tape.fetch 168 = e168 :=
  at_mul tape.fetch 168 2 167 (by rfl) (by decide) p2 (by decide) p167

private def e169 : MathExpr := MathExpr.unary .sqrt e168
private theorem p169 : expression tape.fetch 169 = e169 :=
  at_sqrt tape.fetch 169 168 0 (by rfl) (by decide) p168

private def e170 : MathExpr := MathExpr.binary .mul e78 e78
private theorem p170 : expression tape.fetch 170 = e170 :=
  at_mul tape.fetch 170 78 78 (by rfl) (by decide) p78 (by decide) p78

private def e171 : MathExpr := MathExpr.binary .mul e169 e170
private theorem p171 : expression tape.fetch 171 = e171 :=
  at_mul tape.fetch 171 169 170 (by rfl) (by decide) p169 (by decide) p170

private def e172 : MathExpr := MathExpr.binary .min e162 e171
private theorem p172 : expression tape.fetch 172 = e172 :=
  at_min tape.fetch 172 162 171 (by rfl) (by decide) p162 (by decide) p171

private def e173 : MathExpr := MathExpr.unary .neg e172
private theorem p173 : expression tape.fetch 173 = e173 :=
  at_neg tape.fetch 173 172 0 (by rfl) (by decide) p172

private def e174 : MathExpr := MathExpr.binary .add e160 e173
private theorem p174 : expression tape.fetch 174 = e174 :=
  at_add tape.fetch 174 160 173 (by rfl) (by decide) p160 (by decide) p173

private def e175 : MathExpr := MathExpr.binary .max e174 e0
private theorem p175 : expression tape.fetch 175 = e175 :=
  at_max tape.fetch 175 174 0 (by rfl) (by decide) p174 (by decide) p0

private def e176 : MathExpr := MathExpr.rational (ScaledGrid.rational (45671926166590716193865151022383844364247891968000000000000000000000 : Int))
private theorem p176 : expression tape.fetch 176 = e176 :=
  at_literal tape.fetch 176 0 0 (45671926166590716193865151022383844364247891968000000000000000000000 : Int) (by rfl)

private def e177 : MathExpr := MathExpr.binary .mul e176 e16
private theorem p177 : expression tape.fetch 177 = e177 :=
  at_mul tape.fetch 177 176 16 (by rfl) (by decide) p176 (by decide) p16

private def e178 : MathExpr := MathExpr.binary .mul e177 e177
private theorem p178 : expression tape.fetch 178 = e178 :=
  at_mul tape.fetch 178 177 177 (by rfl) (by decide) p177 (by decide) p177

private def e179 : MathExpr := MathExpr.binary .add e48 e178
private theorem p179 : expression tape.fetch 179 = e179 :=
  at_add tape.fetch 179 48 178 (by rfl) (by decide) p48 (by decide) p178

private def e180 : MathExpr := MathExpr.unary .sqrt e179
private theorem p180 : expression tape.fetch 180 = e180 :=
  at_sqrt tape.fetch 180 179 0 (by rfl) (by decide) p179

private def e181 : MathExpr := MathExpr.unary .inv e180
private theorem p181 : expression tape.fetch 181 = e181 :=
  at_inv tape.fetch 181 180 0 (by rfl) (by decide) p180

private def e182 : MathExpr := MathExpr.binary .mul e47 e181
private theorem p182 : expression tape.fetch 182 = e182 :=
  at_mul tape.fetch 182 47 181 (by rfl) (by decide) p47 (by decide) p181

private def e183 : MathExpr := MathExpr.unary .log e182
private theorem p183 : expression tape.fetch 183 = e183 :=
  at_log tape.fetch 183 182 0 (by rfl) (by decide) p182

private def e184 : MathExpr := MathExpr.unary .inv e183
private theorem p184 : expression tape.fetch 184 = e184 :=
  at_inv tape.fetch 184 183 0 (by rfl) (by decide) p183

private def e185 : MathExpr := MathExpr.binary .mul e175 e184
private theorem p185 : expression tape.fetch 185 = e185 :=
  at_mul tape.fetch 185 175 184 (by rfl) (by decide) p175 (by decide) p184

private def e186 : MathExpr := MathExpr.binary .add e155 e185
private theorem p186 : expression tape.fetch 186 = e186 :=
  at_add tape.fetch 186 155 185 (by rfl) (by decide) p155 (by decide) p185

private def e187 : MathExpr := MathExpr.binary .mul e156 e64
private theorem p187 : expression tape.fetch 187 = e187 :=
  at_mul tape.fetch 187 156 64 (by rfl) (by decide) p156 (by decide) p64

private def e188 : MathExpr := MathExpr.binary .mul e4 e187
private theorem p188 : expression tape.fetch 188 = e188 :=
  at_mul tape.fetch 188 4 187 (by rfl) (by decide) p4 (by decide) p187

private def e189 : MathExpr := MathExpr.binary .mul e96 e96
private theorem p189 : expression tape.fetch 189 = e189 :=
  at_mul tape.fetch 189 96 96 (by rfl) (by decide) p96 (by decide) p96

private def e190 : MathExpr := MathExpr.binary .mul e169 e189
private theorem p190 : expression tape.fetch 190 = e190 :=
  at_mul tape.fetch 190 169 189 (by rfl) (by decide) p169 (by decide) p189

private def e191 : MathExpr := MathExpr.binary .min e188 e190
private theorem p191 : expression tape.fetch 191 = e191 :=
  at_min tape.fetch 191 188 190 (by rfl) (by decide) p188 (by decide) p190

private def e192 : MathExpr := MathExpr.binary .mul e99 e99
private theorem p192 : expression tape.fetch 192 = e192 :=
  at_mul tape.fetch 192 99 99 (by rfl) (by decide) p99 (by decide) p99

private def e193 : MathExpr := MathExpr.binary .mul e4 e192
private theorem p193 : expression tape.fetch 193 = e193 :=
  at_mul tape.fetch 193 4 192 (by rfl) (by decide) p4 (by decide) p192

private def e194 : MathExpr := MathExpr.binary .mul e101 e101
private theorem p194 : expression tape.fetch 194 = e194 :=
  at_mul tape.fetch 194 101 101 (by rfl) (by decide) p101 (by decide) p101

private def e195 : MathExpr := MathExpr.binary .mul e102 e102
private theorem p195 : expression tape.fetch 195 = e195 :=
  at_mul tape.fetch 195 102 102 (by rfl) (by decide) p102 (by decide) p102

private def e196 : MathExpr := MathExpr.binary .add e194 e195
private theorem p196 : expression tape.fetch 196 = e196 :=
  at_add tape.fetch 196 194 195 (by rfl) (by decide) p194 (by decide) p195

private def e197 : MathExpr := MathExpr.binary .mul e196 e8
private theorem p197 : expression tape.fetch 197 = e197 :=
  at_mul tape.fetch 197 196 8 (by rfl) (by decide) p196 (by decide) p8

private def e198 : MathExpr := MathExpr.unary .inv e197
private theorem p198 : expression tape.fetch 198 = e198 :=
  at_inv tape.fetch 198 197 0 (by rfl) (by decide) p197

private def e199 : MathExpr := MathExpr.binary .mul e2 e198
private theorem p199 : expression tape.fetch 199 = e199 :=
  at_mul tape.fetch 199 2 198 (by rfl) (by decide) p2 (by decide) p198

private def e200 : MathExpr := MathExpr.unary .sqrt e199
private theorem p200 : expression tape.fetch 200 = e200 :=
  at_sqrt tape.fetch 200 199 0 (by rfl) (by decide) p199

private def e201 : MathExpr := MathExpr.binary .mul e170 e40
private theorem p201 : expression tape.fetch 201 = e201 :=
  at_mul tape.fetch 201 170 40 (by rfl) (by decide) p170 (by decide) p40

private def e202 : MathExpr := MathExpr.binary .mul e200 e201
private theorem p202 : expression tape.fetch 202 = e202 :=
  at_mul tape.fetch 202 200 201 (by rfl) (by decide) p200 (by decide) p201

private def e203 : MathExpr := MathExpr.binary .min e193 e202
private theorem p203 : expression tape.fetch 203 = e203 :=
  at_min tape.fetch 203 193 202 (by rfl) (by decide) p193 (by decide) p202

private def e204 : MathExpr := MathExpr.unary .neg e203
private theorem p204 : expression tape.fetch 204 = e204 :=
  at_neg tape.fetch 204 203 0 (by rfl) (by decide) p203

private def e205 : MathExpr := MathExpr.binary .add e191 e204
private theorem p205 : expression tape.fetch 205 = e205 :=
  at_add tape.fetch 205 191 204 (by rfl) (by decide) p191 (by decide) p204

private def e206 : MathExpr := MathExpr.binary .max e205 e0
private theorem p206 : expression tape.fetch 206 = e206 :=
  at_max tape.fetch 206 205 0 (by rfl) (by decide) p205 (by decide) p0

private def e207 : MathExpr := MathExpr.rational (ScaledGrid.rational (54806311399908859432638181226860613237097470361600000000000000000000 : Int))
private theorem p207 : expression tape.fetch 207 = e207 :=
  at_literal tape.fetch 207 0 0 (54806311399908859432638181226860613237097470361600000000000000000000 : Int) (by rfl)

private def e208 : MathExpr := MathExpr.binary .mul e207 e16
private theorem p208 : expression tape.fetch 208 = e208 :=
  at_mul tape.fetch 208 207 16 (by rfl) (by decide) p207 (by decide) p16

private def e209 : MathExpr := MathExpr.binary .mul e208 e208
private theorem p209 : expression tape.fetch 209 = e209 :=
  at_mul tape.fetch 209 208 208 (by rfl) (by decide) p208 (by decide) p208

private def e210 : MathExpr := MathExpr.binary .add e48 e209
private theorem p210 : expression tape.fetch 210 = e210 :=
  at_add tape.fetch 210 48 209 (by rfl) (by decide) p48 (by decide) p209

private def e211 : MathExpr := MathExpr.unary .sqrt e210
private theorem p211 : expression tape.fetch 211 = e211 :=
  at_sqrt tape.fetch 211 210 0 (by rfl) (by decide) p210

private def e212 : MathExpr := MathExpr.unary .inv e211
private theorem p212 : expression tape.fetch 212 = e212 :=
  at_inv tape.fetch 212 211 0 (by rfl) (by decide) p211

private def e213 : MathExpr := MathExpr.binary .mul e47 e212
private theorem p213 : expression tape.fetch 213 = e213 :=
  at_mul tape.fetch 213 47 212 (by rfl) (by decide) p47 (by decide) p212

private def e214 : MathExpr := MathExpr.unary .log e213
private theorem p214 : expression tape.fetch 214 = e214 :=
  at_log tape.fetch 214 213 0 (by rfl) (by decide) p213

private def e215 : MathExpr := MathExpr.unary .inv e214
private theorem p215 : expression tape.fetch 215 = e215 :=
  at_inv tape.fetch 215 214 0 (by rfl) (by decide) p214

private def e216 : MathExpr := MathExpr.binary .mul e206 e215
private theorem p216 : expression tape.fetch 216 = e216 :=
  at_mul tape.fetch 216 206 215 (by rfl) (by decide) p206 (by decide) p215

private def e217 : MathExpr := MathExpr.binary .add e186 e216
private theorem p217 : expression tape.fetch 217 = e217 :=
  at_add tape.fetch 217 186 216 (by rfl) (by decide) p186 (by decide) p216

private def e218 : MathExpr := MathExpr.binary .mul e125 e125
private theorem p218 : expression tape.fetch 218 = e218 :=
  at_mul tape.fetch 218 125 125 (by rfl) (by decide) p125 (by decide) p125

private def e219 : MathExpr := MathExpr.binary .mul e4 e218
private theorem p219 : expression tape.fetch 219 = e219 :=
  at_mul tape.fetch 219 4 218 (by rfl) (by decide) p4 (by decide) p218

private def e220 : MathExpr := MathExpr.binary .mul e189 e18
private theorem p220 : expression tape.fetch 220 = e220 :=
  at_mul tape.fetch 220 189 18 (by rfl) (by decide) p189 (by decide) p18

private def e221 : MathExpr := MathExpr.binary .mul e200 e220
private theorem p221 : expression tape.fetch 221 = e221 :=
  at_mul tape.fetch 221 200 220 (by rfl) (by decide) p200 (by decide) p220

private def e222 : MathExpr := MathExpr.binary .min e219 e221
private theorem p222 : expression tape.fetch 222 = e222 :=
  at_min tape.fetch 222 219 221 (by rfl) (by decide) p219 (by decide) p221

private def e223 : MathExpr := MathExpr.binary .mul e192 e28
private theorem p223 : expression tape.fetch 223 = e223 :=
  at_mul tape.fetch 223 192 28 (by rfl) (by decide) p192 (by decide) p28

private def e224 : MathExpr := MathExpr.binary .mul e4 e223
private theorem p224 : expression tape.fetch 224 = e224 :=
  at_mul tape.fetch 224 4 223 (by rfl) (by decide) p4 (by decide) p223

private def e225 : MathExpr := MathExpr.binary .mul e194 e31
private theorem p225 : expression tape.fetch 225 = e225 :=
  at_mul tape.fetch 225 194 31 (by rfl) (by decide) p194 (by decide) p31

private def e226 : MathExpr := MathExpr.binary .mul e195 e32
private theorem p226 : expression tape.fetch 226 = e226 :=
  at_mul tape.fetch 226 195 32 (by rfl) (by decide) p195 (by decide) p32

private def e227 : MathExpr := MathExpr.binary .add e225 e226
private theorem p227 : expression tape.fetch 227 = e227 :=
  at_add tape.fetch 227 225 226 (by rfl) (by decide) p225 (by decide) p226

private def e228 : MathExpr := MathExpr.binary .mul e227 e8
private theorem p228 : expression tape.fetch 228 = e228 :=
  at_mul tape.fetch 228 227 8 (by rfl) (by decide) p227 (by decide) p8

private def e229 : MathExpr := MathExpr.unary .inv e228
private theorem p229 : expression tape.fetch 229 = e229 :=
  at_inv tape.fetch 229 228 0 (by rfl) (by decide) p228

private def e230 : MathExpr := MathExpr.binary .mul e2 e229
private theorem p230 : expression tape.fetch 230 = e230 :=
  at_mul tape.fetch 230 2 229 (by rfl) (by decide) p2 (by decide) p229

private def e231 : MathExpr := MathExpr.unary .sqrt e230
private theorem p231 : expression tape.fetch 231 = e231 :=
  at_sqrt tape.fetch 231 230 0 (by rfl) (by decide) p230

private def e232 : MathExpr := MathExpr.binary .mul e108 e108
private theorem p232 : expression tape.fetch 232 = e232 :=
  at_mul tape.fetch 232 108 108 (by rfl) (by decide) p108 (by decide) p108

private def e233 : MathExpr := MathExpr.binary .mul e231 e232
private theorem p233 : expression tape.fetch 233 = e233 :=
  at_mul tape.fetch 233 231 232 (by rfl) (by decide) p231 (by decide) p232

private def e234 : MathExpr := MathExpr.binary .min e224 e233
private theorem p234 : expression tape.fetch 234 = e234 :=
  at_min tape.fetch 234 224 233 (by rfl) (by decide) p224 (by decide) p233

private def e235 : MathExpr := MathExpr.unary .neg e234
private theorem p235 : expression tape.fetch 235 = e235 :=
  at_neg tape.fetch 235 234 0 (by rfl) (by decide) p234

private def e236 : MathExpr := MathExpr.binary .add e222 e235
private theorem p236 : expression tape.fetch 236 = e236 :=
  at_add tape.fetch 236 222 235 (by rfl) (by decide) p222 (by decide) p235

private def e237 : MathExpr := MathExpr.binary .max e236 e0
private theorem p237 : expression tape.fetch 237 = e237 :=
  at_max tape.fetch 237 236 0 (by rfl) (by decide) p236 (by decide) p0

private def e238 : MathExpr := MathExpr.rational (ScaledGrid.rational (63940696633227002671411211431337382109947048755200000000000000000000 : Int))
private theorem p238 : expression tape.fetch 238 = e238 :=
  at_literal tape.fetch 238 0 0 (63940696633227002671411211431337382109947048755200000000000000000000 : Int) (by rfl)

private def e239 : MathExpr := MathExpr.binary .mul e238 e16
private theorem p239 : expression tape.fetch 239 = e239 :=
  at_mul tape.fetch 239 238 16 (by rfl) (by decide) p238 (by decide) p16

private def e240 : MathExpr := MathExpr.binary .mul e239 e239
private theorem p240 : expression tape.fetch 240 = e240 :=
  at_mul tape.fetch 240 239 239 (by rfl) (by decide) p239 (by decide) p239

private def e241 : MathExpr := MathExpr.binary .add e48 e240
private theorem p241 : expression tape.fetch 241 = e241 :=
  at_add tape.fetch 241 48 240 (by rfl) (by decide) p48 (by decide) p240

private def e242 : MathExpr := MathExpr.unary .sqrt e241
private theorem p242 : expression tape.fetch 242 = e242 :=
  at_sqrt tape.fetch 242 241 0 (by rfl) (by decide) p241

private def e243 : MathExpr := MathExpr.unary .inv e242
private theorem p243 : expression tape.fetch 243 = e243 :=
  at_inv tape.fetch 243 242 0 (by rfl) (by decide) p242

private def e244 : MathExpr := MathExpr.binary .mul e47 e243
private theorem p244 : expression tape.fetch 244 = e244 :=
  at_mul tape.fetch 244 47 243 (by rfl) (by decide) p47 (by decide) p243

private def e245 : MathExpr := MathExpr.unary .log e244
private theorem p245 : expression tape.fetch 245 = e245 :=
  at_log tape.fetch 245 244 0 (by rfl) (by decide) p244

private def e246 : MathExpr := MathExpr.unary .inv e245
private theorem p246 : expression tape.fetch 246 = e246 :=
  at_inv tape.fetch 246 245 0 (by rfl) (by decide) p245

private def e247 : MathExpr := MathExpr.binary .mul e237 e246
private theorem p247 : expression tape.fetch 247 = e247 :=
  at_mul tape.fetch 247 237 246 (by rfl) (by decide) p237 (by decide) p246

private def e248 : MathExpr := MathExpr.binary .add e217 e247
private theorem p248 : expression tape.fetch 248 = e248 :=
  at_add tape.fetch 248 217 247 (by rfl) (by decide) p217 (by decide) p247

private def e249 : MathExpr := MathExpr.binary .mul e218 e64
private theorem p249 : expression tape.fetch 249 = e249 :=
  at_mul tape.fetch 249 218 64 (by rfl) (by decide) p218 (by decide) p64

private def e250 : MathExpr := MathExpr.binary .mul e4 e249
private theorem p250 : expression tape.fetch 250 = e250 :=
  at_mul tape.fetch 250 4 249 (by rfl) (by decide) p4 (by decide) p249

private def e251 : MathExpr := MathExpr.binary .mul e127 e127
private theorem p251 : expression tape.fetch 251 = e251 :=
  at_mul tape.fetch 251 127 127 (by rfl) (by decide) p127 (by decide) p127

private def e252 : MathExpr := MathExpr.binary .mul e231 e251
private theorem p252 : expression tape.fetch 252 = e252 :=
  at_mul tape.fetch 252 231 251 (by rfl) (by decide) p231 (by decide) p251

private def e253 : MathExpr := MathExpr.binary .min e250 e252
private theorem p253 : expression tape.fetch 253 = e253 :=
  at_min tape.fetch 253 250 252 (by rfl) (by decide) p250 (by decide) p252

private def e254 : MathExpr := MathExpr.unary .neg e0
private theorem p254 : expression tape.fetch 254 = e254 :=
  at_neg tape.fetch 254 0 0 (by rfl) (by decide) p0

private def e255 : MathExpr := MathExpr.binary .add e253 e254
private theorem p255 : expression tape.fetch 255 = e255 :=
  at_add tape.fetch 255 253 254 (by rfl) (by decide) p253 (by decide) p254

private def e256 : MathExpr := MathExpr.binary .max e255 e0
private theorem p256 : expression tape.fetch 256 = e256 :=
  at_max tape.fetch 256 255 0 (by rfl) (by decide) p255 (by decide) p0

private def e257 : MathExpr := MathExpr.rational (ScaledGrid.rational (73075081866545145910184241635814150982796627148800000000000000000000 : Int))
private theorem p257 : expression tape.fetch 257 = e257 :=
  at_literal tape.fetch 257 0 0 (73075081866545145910184241635814150982796627148800000000000000000000 : Int) (by rfl)

private def e258 : MathExpr := MathExpr.binary .mul e257 e16
private theorem p258 : expression tape.fetch 258 = e258 :=
  at_mul tape.fetch 258 257 16 (by rfl) (by decide) p257 (by decide) p16

private def e259 : MathExpr := MathExpr.binary .mul e258 e258
private theorem p259 : expression tape.fetch 259 = e259 :=
  at_mul tape.fetch 259 258 258 (by rfl) (by decide) p258 (by decide) p258

private def e260 : MathExpr := MathExpr.binary .add e48 e259
private theorem p260 : expression tape.fetch 260 = e260 :=
  at_add tape.fetch 260 48 259 (by rfl) (by decide) p48 (by decide) p259

private def e261 : MathExpr := MathExpr.unary .sqrt e260
private theorem p261 : expression tape.fetch 261 = e261 :=
  at_sqrt tape.fetch 261 260 0 (by rfl) (by decide) p260

private def e262 : MathExpr := MathExpr.unary .inv e261
private theorem p262 : expression tape.fetch 262 = e262 :=
  at_inv tape.fetch 262 261 0 (by rfl) (by decide) p261

private def e263 : MathExpr := MathExpr.binary .mul e47 e262
private theorem p263 : expression tape.fetch 263 = e263 :=
  at_mul tape.fetch 263 47 262 (by rfl) (by decide) p47 (by decide) p262

private def e264 : MathExpr := MathExpr.unary .log e263
private theorem p264 : expression tape.fetch 264 = e264 :=
  at_log tape.fetch 264 263 0 (by rfl) (by decide) p263

private def e265 : MathExpr := MathExpr.unary .inv e264
private theorem p265 : expression tape.fetch 265 = e265 :=
  at_inv tape.fetch 265 264 0 (by rfl) (by decide) p264

private def e266 : MathExpr := MathExpr.binary .mul e256 e265
private theorem p266 : expression tape.fetch 266 = e266 :=
  at_mul tape.fetch 266 256 265 (by rfl) (by decide) p256 (by decide) p265

private def e267 : MathExpr := MathExpr.binary .add e248 e266
private theorem p267 : expression tape.fetch 267 = e267 :=
  at_add tape.fetch 267 248 266 (by rfl) (by decide) p248 (by decide) p266

private def e268 : MathExpr := MathExpr.rational (ScaledGrid.rational (12788139326645400534282242286267476421989409751040000000000000000000000 : Int))
private theorem p268 : expression tape.fetch 268 = e268 :=
  at_literal tape.fetch 268 0 0 (12788139326645400534282242286267476421989409751040000000000000000000000 : Int) (by rfl)

private def e269 : MathExpr := MathExpr.varRef 4
private theorem p269 : expression tape.fetch 269 = e269 :=
  at_input tape.fetch 269 0 0 4 (by rfl)

private def e270 : MathExpr := MathExpr.binary .mul e269 e269
private theorem p270 : expression tape.fetch 270 = e270 :=
  at_mul tape.fetch 270 269 269 (by rfl) (by decide) p269 (by decide) p269

private def e271 : MathExpr := MathExpr.binary .mul e270 e270
private theorem p271 : expression tape.fetch 271 = e271 :=
  at_mul tape.fetch 271 270 270 (by rfl) (by decide) p270 (by decide) p270

private def e272 : MathExpr := MathExpr.binary .mul e271 e271
private theorem p272 : expression tape.fetch 272 = e272 :=
  at_mul tape.fetch 272 271 271 (by rfl) (by decide) p271 (by decide) p271

private def e273 : MathExpr := MathExpr.binary .mul e272 e269
private theorem p273 : expression tape.fetch 273 = e273 :=
  at_mul tape.fetch 273 272 269 (by rfl) (by decide) p272 (by decide) p269

private def e274 : MathExpr := MathExpr.binary .mul e268 e273
private theorem p274 : expression tape.fetch 274 = e274 :=
  at_mul tape.fetch 274 268 273 (by rfl) (by decide) p268 (by decide) p273

private def e275 : MathExpr := MathExpr.binary .add e269 e5
private theorem p275 : expression tape.fetch 275 = e275 :=
  at_add tape.fetch 275 269 5 (by rfl) (by decide) p269 (by decide) p5

private def e276 : MathExpr := MathExpr.binary .mul e274 e275
private theorem p276 : expression tape.fetch 276 = e276 :=
  at_mul tape.fetch 276 274 275 (by rfl) (by decide) p274 (by decide) p275

private def e277 : MathExpr := MathExpr.rational (ScaledGrid.rational (200956475132999151253006664498488915202690724659200000000000000000000 : Int))
private theorem p277 : expression tape.fetch 277 = e277 :=
  at_literal tape.fetch 277 0 0 (200956475132999151253006664498488915202690724659200000000000000000000 : Int) (by rfl)

private def e278 : MathExpr := MathExpr.binary .add e0 e277
private theorem p278 : expression tape.fetch 278 = e278 :=
  at_add tape.fetch 278 0 277 (by rfl) (by decide) p0 (by decide) p277

private def e279 : MathExpr := MathExpr.binary .mul e276 e278
private theorem p279 : expression tape.fetch 279 = e279 :=
  at_mul tape.fetch 279 276 278 (by rfl) (by decide) p276 (by decide) p278

private def e280 : MathExpr := MathExpr.rational (ScaledGrid.rational (11417981541647679048466287755595961091061972992000000000000000000000 : Int))
private theorem p280 : expression tape.fetch 280 = e280 :=
  at_literal tape.fetch 280 0 0 (11417981541647679048466287755595961091061972992000000000000000000000 : Int) (by rfl)

private def e281 : MathExpr := MathExpr.rational (ScaledGrid.rational (100478237566499575626503332249244457601345362329600000000000000000000 : Int))
private theorem p281 : expression tape.fetch 281 = e281 :=
  at_literal tape.fetch 281 0 0 (100478237566499575626503332249244457601345362329600000000000000000000 : Int) (by rfl)

private def e282 : MathExpr := MathExpr.binary .add e0 e281
private theorem p282 : expression tape.fetch 282 = e282 :=
  at_add tape.fetch 282 0 281 (by rfl) (by decide) p0 (by decide) p281

private def e283 : MathExpr := MathExpr.binary .mul e280 e282
private theorem p283 : expression tape.fetch 283 = e283 :=
  at_mul tape.fetch 283 280 282 (by rfl) (by decide) p280 (by decide) p282

private def e284 : MathExpr := MathExpr.binary .mul e283 e283
private theorem p284 : expression tape.fetch 284 = e284 :=
  at_mul tape.fetch 284 283 283 (by rfl) (by decide) p283 (by decide) p283

private def e285 : MathExpr := MathExpr.binary .mul e284 e284
private theorem p285 : expression tape.fetch 285 = e285 :=
  at_mul tape.fetch 285 284 284 (by rfl) (by decide) p284 (by decide) p284

private def e286 : MathExpr := MathExpr.binary .mul e285 e283
private theorem p286 : expression tape.fetch 286 = e286 :=
  at_mul tape.fetch 286 285 283 (by rfl) (by decide) p285 (by decide) p283

private def e287 : MathExpr := MathExpr.binary .mul e286 e286
private theorem p287 : expression tape.fetch 287 = e287 :=
  at_mul tape.fetch 287 286 286 (by rfl) (by decide) p286 (by decide) p286

private def e288 : MathExpr := MathExpr.binary .mul e279 e287
private theorem p288 : expression tape.fetch 288 = e288 :=
  at_mul tape.fetch 288 279 287 (by rfl) (by decide) p279 (by decide) p287

private def e289 : MathExpr := MathExpr.rational (ScaledGrid.rational (3242706757827940849764425722589252949861600329728000000000000000000 : Int))
private theorem p289 : expression tape.fetch 289 = e289 :=
  at_literal tape.fetch 289 0 0 (3242706757827940849764425722589252949861600329728000000000000000000 : Int) (by rfl)

private def e290 : MathExpr := MathExpr.unary .inv e289
private theorem p290 : expression tape.fetch 290 = e290 :=
  at_inv tape.fetch 290 289 0 (by rfl) (by decide) p289

private def e291 : MathExpr := MathExpr.binary .mul e288 e290
private theorem p291 : expression tape.fetch 291 = e291 :=
  at_mul tape.fetch 291 288 290 (by rfl) (by decide) p288 (by decide) p290

private def e292 : MathExpr := MathExpr.unary .log e291
private theorem p292 : expression tape.fetch 292 = e292 :=
  at_log tape.fetch 292 291 0 (by rfl) (by decide) p291

private def e293 : MathExpr := MathExpr.binary .mul e267 e292
private theorem p293 : expression tape.fetch 293 = e293 :=
  at_mul tape.fetch 293 267 292 (by rfl) (by decide) p267 (by decide) p292

private def e294 : MathExpr := MathExpr.binary .mul e61 e258
private theorem p294 : expression tape.fetch 294 = e294 :=
  at_mul tape.fetch 294 61 258 (by rfl) (by decide) p61 (by decide) p258

private def e295 : MathExpr := MathExpr.unary .neg e294
private theorem p295 : expression tape.fetch 295 = e295 :=
  at_neg tape.fetch 295 294 0 (by rfl) (by decide) p294

private def e296 : MathExpr := MathExpr.unary .exp e295
private theorem p296 : expression tape.fetch 296 = e296 :=
  at_exp tape.fetch 296 295 0 (by rfl) (by decide) p295

private def e297 : MathExpr := MathExpr.binary .mul e4 e296
private theorem p297 : expression tape.fetch 297 = e297 :=
  at_mul tape.fetch 297 4 296 (by rfl) (by decide) p4 (by decide) p296

private def e298 : MathExpr := MathExpr.varRef 6
private theorem p298 : expression tape.fetch 298 = e298 :=
  at_input tape.fetch 298 0 0 6 (by rfl)

private def e299 : MathExpr := MathExpr.binary .mul e298 e8
private theorem p299 : expression tape.fetch 299 = e299 :=
  at_mul tape.fetch 299 298 8 (by rfl) (by decide) p298 (by decide) p8

private def e300 : MathExpr := MathExpr.binary .mul e299 e299
private theorem p300 : expression tape.fetch 300 = e300 :=
  at_mul tape.fetch 300 299 299 (by rfl) (by decide) p299 (by decide) p299

private def e301 : MathExpr := MathExpr.binary .add e48 e300
private theorem p301 : expression tape.fetch 301 = e301 :=
  at_add tape.fetch 301 48 300 (by rfl) (by decide) p48 (by decide) p300

private def e302 : MathExpr := MathExpr.unary .sqrt e301
private theorem p302 : expression tape.fetch 302 = e302 :=
  at_sqrt tape.fetch 302 301 0 (by rfl) (by decide) p301

private def e303 : MathExpr := MathExpr.unary .inv e302
private theorem p303 : expression tape.fetch 303 = e303 :=
  at_inv tape.fetch 303 302 0 (by rfl) (by decide) p302

private def e304 : MathExpr := MathExpr.binary .mul e47 e303
private theorem p304 : expression tape.fetch 304 = e304 :=
  at_mul tape.fetch 304 47 303 (by rfl) (by decide) p47 (by decide) p303

private def e305 : MathExpr := MathExpr.unary .log e304
private theorem p305 : expression tape.fetch 305 = e305 :=
  at_log tape.fetch 305 304 0 (by rfl) (by decide) p304

private def e306 : MathExpr := MathExpr.unary .inv e305
private theorem p306 : expression tape.fetch 306 = e306 :=
  at_inv tape.fetch 306 305 0 (by rfl) (by decide) p305

private def e307 : MathExpr := MathExpr.binary .mul e297 e306
private theorem p307 : expression tape.fetch 307 = e307 :=
  at_mul tape.fetch 307 297 306 (by rfl) (by decide) p297 (by decide) p306

private def e308 : MathExpr := MathExpr.binary .mul e61 e298
private theorem p308 : expression tape.fetch 308 = e308 :=
  at_mul tape.fetch 308 61 298 (by rfl) (by decide) p61 (by decide) p298

private def e309 : MathExpr := MathExpr.unary .neg e308
private theorem p309 : expression tape.fetch 309 = e309 :=
  at_neg tape.fetch 309 308 0 (by rfl) (by decide) p308

private def e310 : MathExpr := MathExpr.unary .exp e309
private theorem p310 : expression tape.fetch 310 = e310 :=
  at_exp tape.fetch 310 309 0 (by rfl) (by decide) p309

private def e311 : MathExpr := MathExpr.unary .neg e310
private theorem p311 : expression tape.fetch 311 = e311 :=
  at_neg tape.fetch 311 310 0 (by rfl) (by decide) p310

private def e312 : MathExpr := MathExpr.binary .add e5 e311
private theorem p312 : expression tape.fetch 312 = e312 :=
  at_add tape.fetch 312 5 311 (by rfl) (by decide) p5 (by decide) p311

private def e313 : MathExpr := MathExpr.unary .inv e312
private theorem p313 : expression tape.fetch 313 = e313 :=
  at_inv tape.fetch 313 312 0 (by rfl) (by decide) p312

private def e314 : MathExpr := MathExpr.binary .mul e307 e313
private theorem p314 : expression tape.fetch 314 = e314 :=
  at_mul tape.fetch 314 307 313 (by rfl) (by decide) p307 (by decide) p313

private def e315 : MathExpr := MathExpr.binary .add e258 e299
private theorem p315 : expression tape.fetch 315 = e315 :=
  at_add tape.fetch 315 258 299 (by rfl) (by decide) p258 (by decide) p299

private def e316 : MathExpr := MathExpr.unary .inv e61
private theorem p316 : expression tape.fetch 316 = e316 :=
  at_inv tape.fetch 316 61 0 (by rfl) (by decide) p61

private def e317 : MathExpr := MathExpr.binary .mul e5 e316
private theorem p317 : expression tape.fetch 317 = e317 :=
  at_mul tape.fetch 317 5 316 (by rfl) (by decide) p5 (by decide) p316

private def e318 : MathExpr := MathExpr.binary .max e315 e317
private theorem p318 : expression tape.fetch 318 = e318 :=
  at_max tape.fetch 318 315 317 (by rfl) (by decide) p315 (by decide) p317

private def e319 : MathExpr := MathExpr.binary .add e318 e277
private theorem p319 : expression tape.fetch 319 = e319 :=
  at_add tape.fetch 319 318 277 (by rfl) (by decide) p318 (by decide) p277

private def e320 : MathExpr := MathExpr.binary .mul e276 e319
private theorem p320 : expression tape.fetch 320 = e320 :=
  at_mul tape.fetch 320 276 319 (by rfl) (by decide) p276 (by decide) p319

private def e321 : MathExpr := MathExpr.binary .add e318 e281
private theorem p321 : expression tape.fetch 321 = e321 :=
  at_add tape.fetch 321 318 281 (by rfl) (by decide) p318 (by decide) p281

private def e322 : MathExpr := MathExpr.binary .mul e280 e321
private theorem p322 : expression tape.fetch 322 = e322 :=
  at_mul tape.fetch 322 280 321 (by rfl) (by decide) p280 (by decide) p321

private def e323 : MathExpr := MathExpr.binary .mul e322 e322
private theorem p323 : expression tape.fetch 323 = e323 :=
  at_mul tape.fetch 323 322 322 (by rfl) (by decide) p322 (by decide) p322

private def e324 : MathExpr := MathExpr.binary .mul e323 e323
private theorem p324 : expression tape.fetch 324 = e324 :=
  at_mul tape.fetch 324 323 323 (by rfl) (by decide) p323 (by decide) p323

private def e325 : MathExpr := MathExpr.binary .mul e324 e322
private theorem p325 : expression tape.fetch 325 = e325 :=
  at_mul tape.fetch 325 324 322 (by rfl) (by decide) p324 (by decide) p322

private def e326 : MathExpr := MathExpr.binary .mul e325 e325
private theorem p326 : expression tape.fetch 326 = e326 :=
  at_mul tape.fetch 326 325 325 (by rfl) (by decide) p325 (by decide) p325

private def e327 : MathExpr := MathExpr.binary .mul e320 e326
private theorem p327 : expression tape.fetch 327 = e327 :=
  at_mul tape.fetch 327 320 326 (by rfl) (by decide) p320 (by decide) p326

private def e328 : MathExpr := MathExpr.binary .mul e327 e290
private theorem p328 : expression tape.fetch 328 = e328 :=
  at_mul tape.fetch 328 327 290 (by rfl) (by decide) p327 (by decide) p290

private def e329 : MathExpr := MathExpr.unary .log e328
private theorem p329 : expression tape.fetch 329 = e329 :=
  at_log tape.fetch 329 328 0 (by rfl) (by decide) p328

private def e330 : MathExpr := MathExpr.binary .mul e281 e298
private theorem p330 : expression tape.fetch 330 = e330 :=
  at_mul tape.fetch 330 281 298 (by rfl) (by decide) p281 (by decide) p298

private def e331 : MathExpr := MathExpr.unary .inv e318
private theorem p331 : expression tape.fetch 331 = e331 :=
  at_inv tape.fetch 331 318 0 (by rfl) (by decide) p318

private def e332 : MathExpr := MathExpr.binary .mul e330 e331
private theorem p332 : expression tape.fetch 332 = e332 :=
  at_mul tape.fetch 332 330 331 (by rfl) (by decide) p330 (by decide) p331

private def e333 : MathExpr := MathExpr.binary .mul e332 e310
private theorem p333 : expression tape.fetch 333 = e333 :=
  at_mul tape.fetch 333 332 310 (by rfl) (by decide) p332 (by decide) p310

private def e334 : MathExpr := MathExpr.binary .mul e333 e313
private theorem p334 : expression tape.fetch 334 = e334 :=
  at_mul tape.fetch 334 333 313 (by rfl) (by decide) p333 (by decide) p313

private def e335 : MathExpr := MathExpr.binary .add e329 e334
private theorem p335 : expression tape.fetch 335 = e335 :=
  at_add tape.fetch 335 329 334 (by rfl) (by decide) p329 (by decide) p334

private def e336 : MathExpr := MathExpr.binary .mul e314 e335
private theorem p336 : expression tape.fetch 336 = e336 :=
  at_mul tape.fetch 336 314 335 (by rfl) (by decide) p314 (by decide) p335

private def e337 : MathExpr := MathExpr.binary .add e293 e336
private theorem p337 : expression tape.fetch 337 = e337 :=
  at_add tape.fetch 337 293 336 (by rfl) (by decide) p293 (by decide) p336

private def e338 : MathExpr := MathExpr.binary .mul e2 e8
private theorem p338 : expression tape.fetch 338 = e338 :=
  at_mul tape.fetch 338 2 8 (by rfl) (by decide) p2 (by decide) p8

private def e339 : MathExpr := MathExpr.binary .add e338 e38
private theorem p339 : expression tape.fetch 339 = e339 :=
  at_add tape.fetch 339 338 38 (by rfl) (by decide) p338 (by decide) p38

private def e340 : MathExpr := MathExpr.binary .mul e339 e258
private theorem p340 : expression tape.fetch 340 = e340 :=
  at_mul tape.fetch 340 339 258 (by rfl) (by decide) p339 (by decide) p258

private def e341 : MathExpr := MathExpr.unary .neg e340
private theorem p341 : expression tape.fetch 341 = e341 :=
  at_neg tape.fetch 341 340 0 (by rfl) (by decide) p340

private def e342 : MathExpr := MathExpr.unary .exp e341
private theorem p342 : expression tape.fetch 342 = e342 :=
  at_exp tape.fetch 342 341 0 (by rfl) (by decide) p341

private def e343 : MathExpr := MathExpr.binary .mul e4 e342
private theorem p343 : expression tape.fetch 343 = e343 :=
  at_mul tape.fetch 343 4 342 (by rfl) (by decide) p4 (by decide) p342

private def e344 : MathExpr := MathExpr.binary .mul e343 e306
private theorem p344 : expression tape.fetch 344 = e344 :=
  at_mul tape.fetch 344 343 306 (by rfl) (by decide) p343 (by decide) p306

private def e345 : MathExpr := MathExpr.binary .mul e339 e298
private theorem p345 : expression tape.fetch 345 = e345 :=
  at_mul tape.fetch 345 339 298 (by rfl) (by decide) p339 (by decide) p298

private def e346 : MathExpr := MathExpr.unary .neg e345
private theorem p346 : expression tape.fetch 346 = e346 :=
  at_neg tape.fetch 346 345 0 (by rfl) (by decide) p345

private def e347 : MathExpr := MathExpr.unary .exp e346
private theorem p347 : expression tape.fetch 347 = e347 :=
  at_exp tape.fetch 347 346 0 (by rfl) (by decide) p346

private def e348 : MathExpr := MathExpr.unary .neg e347
private theorem p348 : expression tape.fetch 348 = e348 :=
  at_neg tape.fetch 348 347 0 (by rfl) (by decide) p347

private def e349 : MathExpr := MathExpr.binary .add e5 e348
private theorem p349 : expression tape.fetch 349 = e349 :=
  at_add tape.fetch 349 5 348 (by rfl) (by decide) p5 (by decide) p348

private def e350 : MathExpr := MathExpr.unary .inv e349
private theorem p350 : expression tape.fetch 350 = e350 :=
  at_inv tape.fetch 350 349 0 (by rfl) (by decide) p349

private def e351 : MathExpr := MathExpr.binary .mul e344 e350
private theorem p351 : expression tape.fetch 351 = e351 :=
  at_mul tape.fetch 351 344 350 (by rfl) (by decide) p344 (by decide) p350

private def e352 : MathExpr := MathExpr.unary .inv e339
private theorem p352 : expression tape.fetch 352 = e352 :=
  at_inv tape.fetch 352 339 0 (by rfl) (by decide) p339

private def e353 : MathExpr := MathExpr.binary .mul e5 e352
private theorem p353 : expression tape.fetch 353 = e353 :=
  at_mul tape.fetch 353 5 352 (by rfl) (by decide) p5 (by decide) p352

private def e354 : MathExpr := MathExpr.binary .max e315 e353
private theorem p354 : expression tape.fetch 354 = e354 :=
  at_max tape.fetch 354 315 353 (by rfl) (by decide) p315 (by decide) p353

private def e355 : MathExpr := MathExpr.binary .add e354 e277
private theorem p355 : expression tape.fetch 355 = e355 :=
  at_add tape.fetch 355 354 277 (by rfl) (by decide) p354 (by decide) p277

private def e356 : MathExpr := MathExpr.binary .mul e276 e355
private theorem p356 : expression tape.fetch 356 = e356 :=
  at_mul tape.fetch 356 276 355 (by rfl) (by decide) p276 (by decide) p355

private def e357 : MathExpr := MathExpr.binary .add e354 e281
private theorem p357 : expression tape.fetch 357 = e357 :=
  at_add tape.fetch 357 354 281 (by rfl) (by decide) p354 (by decide) p281

private def e358 : MathExpr := MathExpr.binary .mul e280 e357
private theorem p358 : expression tape.fetch 358 = e358 :=
  at_mul tape.fetch 358 280 357 (by rfl) (by decide) p280 (by decide) p357

private def e359 : MathExpr := MathExpr.binary .mul e358 e358
private theorem p359 : expression tape.fetch 359 = e359 :=
  at_mul tape.fetch 359 358 358 (by rfl) (by decide) p358 (by decide) p358

private def e360 : MathExpr := MathExpr.binary .mul e359 e359
private theorem p360 : expression tape.fetch 360 = e360 :=
  at_mul tape.fetch 360 359 359 (by rfl) (by decide) p359 (by decide) p359

private def e361 : MathExpr := MathExpr.binary .mul e360 e358
private theorem p361 : expression tape.fetch 361 = e361 :=
  at_mul tape.fetch 361 360 358 (by rfl) (by decide) p360 (by decide) p358

private def e362 : MathExpr := MathExpr.binary .mul e361 e361
private theorem p362 : expression tape.fetch 362 = e362 :=
  at_mul tape.fetch 362 361 361 (by rfl) (by decide) p361 (by decide) p361

private def e363 : MathExpr := MathExpr.binary .mul e356 e362
private theorem p363 : expression tape.fetch 363 = e363 :=
  at_mul tape.fetch 363 356 362 (by rfl) (by decide) p356 (by decide) p362

private def e364 : MathExpr := MathExpr.binary .mul e363 e290
private theorem p364 : expression tape.fetch 364 = e364 :=
  at_mul tape.fetch 364 363 290 (by rfl) (by decide) p363 (by decide) p290

private def e365 : MathExpr := MathExpr.unary .log e364
private theorem p365 : expression tape.fetch 365 = e365 :=
  at_log tape.fetch 365 364 0 (by rfl) (by decide) p364

private def e366 : MathExpr := MathExpr.unary .inv e354
private theorem p366 : expression tape.fetch 366 = e366 :=
  at_inv tape.fetch 366 354 0 (by rfl) (by decide) p354

private def e367 : MathExpr := MathExpr.binary .mul e330 e366
private theorem p367 : expression tape.fetch 367 = e367 :=
  at_mul tape.fetch 367 330 366 (by rfl) (by decide) p330 (by decide) p366

private def e368 : MathExpr := MathExpr.binary .mul e367 e347
private theorem p368 : expression tape.fetch 368 = e368 :=
  at_mul tape.fetch 368 367 347 (by rfl) (by decide) p367 (by decide) p347

private def e369 : MathExpr := MathExpr.binary .mul e368 e350
private theorem p369 : expression tape.fetch 369 = e369 :=
  at_mul tape.fetch 369 368 350 (by rfl) (by decide) p368 (by decide) p350

private def e370 : MathExpr := MathExpr.binary .add e365 e369
private theorem p370 : expression tape.fetch 370 = e370 :=
  at_add tape.fetch 370 365 369 (by rfl) (by decide) p365 (by decide) p369

private def e371 : MathExpr := MathExpr.binary .mul e351 e370
private theorem p371 : expression tape.fetch 371 = e371 :=
  at_mul tape.fetch 371 351 370 (by rfl) (by decide) p351 (by decide) p370

private def e372 : MathExpr := MathExpr.binary .add e337 e371
private theorem p372 : expression tape.fetch 372 = e372 :=
  at_add tape.fetch 372 337 371 (by rfl) (by decide) p337 (by decide) p371

private def e373 : MathExpr := MathExpr.binary .mul e22 e22
private theorem p373 : expression tape.fetch 373 = e373 :=
  at_mul tape.fetch 373 22 22 (by rfl) (by decide) p22 (by decide) p22

private def e374 : MathExpr := MathExpr.binary .add e5 e373
private theorem p374 : expression tape.fetch 374 = e374 :=
  at_add tape.fetch 374 5 373 (by rfl) (by decide) p5 (by decide) p373

private def e375 : MathExpr := MathExpr.unary .sqrt e374
private theorem p375 : expression tape.fetch 375 = e375 :=
  at_sqrt tape.fetch 375 374 0 (by rfl) (by decide) p374

private def e376 : MathExpr := MathExpr.unary .sqrt e375
private theorem p376 : expression tape.fetch 376 = e376 :=
  at_sqrt tape.fetch 376 375 0 (by rfl) (by decide) p375

private def e377 : MathExpr := MathExpr.unary .inv e376
private theorem p377 : expression tape.fetch 377 = e377 :=
  at_inv tape.fetch 377 376 0 (by rfl) (by decide) p376

private def e378 : MathExpr := MathExpr.binary .mul e372 e377
private theorem p378 : expression tape.fetch 378 = e378 :=
  at_mul tape.fetch 378 372 377 (by rfl) (by decide) p372 (by decide) p377

private def e379 : MathExpr := MathExpr.varRef 0
private theorem p379 : expression tape.fetch 379 = e379 :=
  at_input tape.fetch 379 0 0 0 (by rfl)

private def e380 : MathExpr := MathExpr.varRef 1
private theorem p380 : expression tape.fetch 380 = e380 :=
  at_input tape.fetch 380 0 0 1 (by rfl)

private def e381 : MathExpr := MathExpr.varRef 2
private theorem p381 : expression tape.fetch 381 = e381 :=
  at_input tape.fetch 381 0 0 2 (by rfl)

private def e382 : MathExpr := MathExpr.varRef 3
private theorem p382 : expression tape.fetch 382 = e382 :=
  at_input tape.fetch 382 0 0 3 (by rfl)

private def e383 : MathExpr := MathExpr.binary .mul e379 e379
private theorem p383 : expression tape.fetch 383 = e383 :=
  at_mul tape.fetch 383 379 379 (by rfl) (by decide) p379 (by decide) p379

private def e384 : MathExpr := MathExpr.binary .mul e383 e379
private theorem p384 : expression tape.fetch 384 = e384 :=
  at_mul tape.fetch 384 383 379 (by rfl) (by decide) p383 (by decide) p379

private def e385 : MathExpr := MathExpr.binary .mul e381 e384
private theorem p385 : expression tape.fetch 385 = e385 :=
  at_mul tape.fetch 385 381 384 (by rfl) (by decide) p381 (by decide) p384

private def e386 : MathExpr := MathExpr.unary .sqrt e269
private theorem p386 : expression tape.fetch 386 = e386 :=
  at_sqrt tape.fetch 386 269 0 (by rfl) (by decide) p269

private def e387 : MathExpr := MathExpr.binary .mul e386 e379
private theorem p387 : expression tape.fetch 387 = e387 :=
  at_mul tape.fetch 387 386 379 (by rfl) (by decide) p386 (by decide) p379

private def e388 : MathExpr := MathExpr.binary .min e385 e387
private theorem p388 : expression tape.fetch 388 = e388 :=
  at_min tape.fetch 388 385 387 (by rfl) (by decide) p385 (by decide) p387

private def e389 : MathExpr := MathExpr.binary .mul e379 e8
private theorem p389 : expression tape.fetch 389 = e389 :=
  at_mul tape.fetch 389 379 8 (by rfl) (by decide) p379 (by decide) p8

private def e390 : MathExpr := MathExpr.unary .exp e389
private theorem p390 : expression tape.fetch 390 = e390 :=
  at_exp tape.fetch 390 389 0 (by rfl) (by decide) p389

private def e391 : MathExpr := MathExpr.unary .inv e390
private theorem p391 : expression tape.fetch 391 = e391 :=
  at_inv tape.fetch 391 390 0 (by rfl) (by decide) p390

private def e392 : MathExpr := MathExpr.binary .mul e388 e391
private theorem p392 : expression tape.fetch 392 = e392 :=
  at_mul tape.fetch 392 388 391 (by rfl) (by decide) p388 (by decide) p391

private def e393 : MathExpr := MathExpr.binary .mul e381 e379
private theorem p393 : expression tape.fetch 393 = e393 :=
  at_mul tape.fetch 393 381 379 (by rfl) (by decide) p381 (by decide) p379

private def e394 : MathExpr := MathExpr.unary .sqrt e21
private theorem p394 : expression tape.fetch 394 = e394 :=
  at_sqrt tape.fetch 394 21 0 (by rfl) (by decide) p21

private def e395 : MathExpr := MathExpr.binary .mul e393 e394
private theorem p395 : expression tape.fetch 395 = e395 :=
  at_mul tape.fetch 395 393 394 (by rfl) (by decide) p393 (by decide) p394

private def e396 : MathExpr := MathExpr.unary .inv e395
private theorem p396 : expression tape.fetch 396 = e396 :=
  at_inv tape.fetch 396 395 0 (by rfl) (by decide) p395

private def e397 : MathExpr := MathExpr.binary .mul e5 e396
private theorem p397 : expression tape.fetch 397 = e397 :=
  at_mul tape.fetch 397 5 396 (by rfl) (by decide) p5 (by decide) p396

private def e398 : MathExpr := MathExpr.binary .min e392 e397
private theorem p398 : expression tape.fetch 398 = e398 :=
  at_min tape.fetch 398 392 397 (by rfl) (by decide) p392 (by decide) p397

private def e399 : MathExpr := MathExpr.rational (ScaledGrid.rational (876900982398541750922210899629769811793559525785600000000000000000 : Int))
private theorem p399 : expression tape.fetch 399 = e399 :=
  at_literal tape.fetch 399 0 0 (876900982398541750922210899629769811793559525785600000000000000000 : Int) (by rfl)

private def e400 : MathExpr := MathExpr.unary .inv e382
private theorem p400 : expression tape.fetch 400 = e400 :=
  at_inv tape.fetch 400 382 0 (by rfl) (by decide) p382

private def e401 : MathExpr := MathExpr.binary .mul e1 e400
private theorem p401 : expression tape.fetch 401 = e401 :=
  at_mul tape.fetch 401 1 400 (by rfl) (by decide) p1 (by decide) p400

private def e402 : MathExpr := MathExpr.unary .sqrt e401
private theorem p402 : expression tape.fetch 402 = e402 :=
  at_sqrt tape.fetch 402 401 0 (by rfl) (by decide) p401

private def e403 : MathExpr := MathExpr.binary .mul e380 e402
private theorem p403 : expression tape.fetch 403 = e403 :=
  at_mul tape.fetch 403 380 402 (by rfl) (by decide) p380 (by decide) p402

private def e404 : MathExpr := MathExpr.unary .inv e375
private theorem p404 : expression tape.fetch 404 = e404 :=
  at_inv tape.fetch 404 375 0 (by rfl) (by decide) p375

private def e405 : MathExpr := MathExpr.binary .mul e403 e404
private theorem p405 : expression tape.fetch 405 = e405 :=
  at_mul tape.fetch 405 403 404 (by rfl) (by decide) p403 (by decide) p404

private def e406 : MathExpr := MathExpr.binary .min e399 e405
private theorem p406 : expression tape.fetch 406 = e406 :=
  at_min tape.fetch 406 399 405 (by rfl) (by decide) p399 (by decide) p405

private def e407 : MathExpr := MathExpr.rational (ScaledGrid.rational (27403155699954429716319090613430306618548735180800000000000000000 : Int))
private theorem p407 : expression tape.fetch 407 = e407 :=
  at_literal tape.fetch 407 0 0 (27403155699954429716319090613430306618548735180800000000000000000 : Int) (by rfl)

private def e408 : MathExpr := MathExpr.binary .add e406 e407
private theorem p408 : expression tape.fetch 408 = e408 :=
  at_add tape.fetch 408 406 407 (by rfl) (by decide) p406 (by decide) p407

private def e409 : MathExpr := MathExpr.binary .mul e398 e378
private theorem p409 : expression tape.fetch 409 = e409 :=
  at_mul tape.fetch 409 398 378 (by rfl) (by decide) p398 (by decide) p378

private def e410 : MathExpr := MathExpr.binary .add e408 e409
private theorem p410 : expression tape.fetch 410 = e410 :=
  at_add tape.fetch 410 408 409 (by rfl) (by decide) p408 (by decide) p409

theorem formula : expression tape.fetch 410 = profilePriceExpr 8 false :=
  p410.trans (by decide +kernel)
#print axioms formula
end ProfileTape8positive
