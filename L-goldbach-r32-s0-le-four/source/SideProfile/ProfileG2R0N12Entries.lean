module

import all Init.Data.Array.Basic

public import SideProfile.ScaledEntries
public import SideProfile.ProfileG2R0N12Data

public import SideProfile.ProfileG2R0N12EntriesBank00
public import SideProfile.ProfileG2R0N12EntriesBank01
public import SideProfile.ProfileG2R0N12EntriesBank02
public import SideProfile.ProfileG2R0N12EntriesBank03
public import SideProfile.ProfileG2R0N12EntriesBank04
@[expose] public section
open ScaledGrid ExpLookup
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private theorem bankOk : samples.all Sample.check = true :=
  all_of_checked_indices samples Sample.check (Checked.join (Checked.join (Checked.join bankSlice0 bankSlice16) (Checked.join bankSlice32 (Checked.join bankSlice48 bankSlice64))) (Checked.join (Checked.join bankSlice80 bankSlice96) (Checked.join bankSlice112 (Checked.join bankSlice128 bankSlice144))))

def bankIdsP0 : Array Nat := #[52,
53,
50,
51,
125,
126,
45,
44,
48,
49,
47,
46,
129,
130,
77,
76,
101,
100,
127,
128,
124,
124,
54,
55,
39,
38,
43,
42,
131,
132,
79,
78,
103,
102,
56,
57,
35,
34,
41,
40,
133,
134,
81,
80,
105,
104,
58,
59,
31,
30,
37,
36,
135,
136,
83,
82,
107,
106,
60,
61,
27,
26,
33,
32,
137,
138,
85,
84,
109,
108,
62,
63,
23,
22,
29,
28,
139,
140,
87,
86,
111,
110,
64,
65,
19,
18,
25,
24,
141,
142,
89,
88,
113,
112,
66,
67]
def bankIdsP96 : Array Nat := #[15,
14,
21,
20,
143,
144,
91,
90,
115,
114,
68,
69,
11,
10,
17,
16,
145,
146,
93,
92,
117,
116,
70,
71,
7,
6,
13,
12,
147,
148,
95,
94,
119,
118,
72,
73,
3,
2,
9,
8,
149,
150,
97,
96,
121,
120,
74,
75,
1,
0,
5,
4,
151,
152,
99,
98,
123,
122]
def bankIds : Table Nat := (.branch 96 (.leaf bankIdsP0) (.leaf bankIdsP96))
private def echeck := expTest (sampleAt samples) bankIds.fetch etab.fetch
private def acheck := atanTest atab.fetch
private theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
private theorem e48 : Checked echeck 48 96 := segment_sound (size:=48) (by decide +kernel)
private theorem e96 : Checked echeck 96 144 := segment_sound (size:=48) (by decide +kernel)
private theorem e144 : Checked echeck 144 154 := segment_sound (size:=10) (by decide +kernel)
private theorem a0 : Checked acheck 0 48 := segment_sound (size:=48) (by decide +kernel)
private theorem a48 : Checked acheck 48 49 := segment_sound (size:=1) (by decide +kernel)
private theorem ee : Checked echeck 0 154 := (Checked.join (Checked.join e0 e48) (Checked.join e96 e144))
private theorem aa : Checked acheck 0 49 := (Checked.join a0 a48)
theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (sampleAt_checked samples bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
theorem atanOK (i : Nat) (hi : i < 49) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
#print axioms expOK
#print axioms atanOK
end ProfileG2R0N12
