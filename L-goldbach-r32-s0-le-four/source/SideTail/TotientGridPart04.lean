module

public import SideTail.TotientGridPart03

@[expose] public section
namespace GoldbachEnergy.TailGrid
set_option maxRecDepth 5000
theorem cell985 : Covered 985 986 := singleton (i := 985) (by rw [show 2*985 = 1970 by decide, phi1970]; decide +kernel)
theorem phi1972 : Nat.totient 1972 = 896 := step (p := 2) (m := 986) (by decide +kernel) (by decide) phi986 (by decide +kernel)
theorem cell986 : Covered 986 987 := singleton (i := 986) (by rw [show 2*986 = 1972 by decide, phi1972]; decide +kernel)
theorem grid985x987 : Covered 985 987 := pair cell985 cell986
theorem grid983x987 : Covered 983 987 := pair grid983x985 grid985x987
theorem phi987 : Nat.totient 987 = 552 := step (p := 3) (m := 329) (by decide +kernel) (by decide) phi329 (by decide +kernel)
theorem phi1974 : Nat.totient 1974 = 552 := step (p := 2) (m := 987) (by decide +kernel) (by decide) phi987 (by decide +kernel)
theorem cell987 : Covered 987 988 := singleton (i := 987) (by rw [show 2*987 = 1974 by decide, phi1974]; decide +kernel)
theorem phi1976 : Nat.totient 1976 = 864 := step (p := 2) (m := 988) (by decide +kernel) (by decide) phi988 (by decide +kernel)
theorem cell988 : Covered 988 989 := singleton (i := 988) (by rw [show 2*988 = 1976 by decide, phi1976]; decide +kernel)
theorem grid987x989 : Covered 987 989 := pair cell987 cell988
theorem phi989 : Nat.totient 989 = 924 := step (p := 23) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1978 : Nat.totient 1978 = 924 := step (p := 2) (m := 989) (by decide +kernel) (by decide) phi989 (by decide +kernel)
theorem cell989 : Covered 989 990 := singleton (i := 989) (by rw [show 2*989 = 1978 by decide, phi1978]; decide +kernel)
theorem phi1980 : Nat.totient 1980 = 480 := step (p := 2) (m := 990) (by decide +kernel) (by decide) phi990 (by decide +kernel)
theorem cell990 : Covered 990 991 := singleton (i := 990) (by rw [show 2*990 = 1980 by decide, phi1980]; decide +kernel)
theorem phi991 : Nat.totient 991 = 990 := step (p := 991) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1982 : Nat.totient 1982 = 990 := step (p := 2) (m := 991) (by decide +kernel) (by decide) phi991 (by decide +kernel)
theorem cell991 : Covered 991 992 := singleton (i := 991) (by rw [show 2*991 = 1982 by decide, phi1982]; decide +kernel)
theorem grid990x992 : Covered 990 992 := pair cell990 cell991
theorem grid989x992 : Covered 989 992 := pair cell989 grid990x992
theorem grid987x992 : Covered 987 992 := pair grid987x989 grid989x992
theorem grid983x992 : Covered 983 992 := pair grid983x987 grid987x992
theorem phi1984 : Nat.totient 1984 = 960 := step (p := 2) (m := 992) (by decide +kernel) (by decide) phi992 (by decide +kernel)
theorem cell992 : Covered 992 993 := singleton (i := 992) (by rw [show 2*992 = 1984 by decide, phi1984]; decide +kernel)
theorem phi993 : Nat.totient 993 = 660 := step (p := 3) (m := 331) (by decide +kernel) (by decide) phi331 (by decide +kernel)
theorem phi1986 : Nat.totient 1986 = 660 := step (p := 2) (m := 993) (by decide +kernel) (by decide) phi993 (by decide +kernel)
theorem cell993 : Covered 993 994 := singleton (i := 993) (by rw [show 2*993 = 1986 by decide, phi1986]; decide +kernel)
theorem grid992x994 : Covered 992 994 := pair cell992 cell993
theorem phi1988 : Nat.totient 1988 = 840 := step (p := 2) (m := 994) (by decide +kernel) (by decide) phi994 (by decide +kernel)
theorem cell994 : Covered 994 995 := singleton (i := 994) (by rw [show 2*994 = 1988 by decide, phi1988]; decide +kernel)
theorem phi995 : Nat.totient 995 = 792 := step (p := 5) (m := 199) (by decide +kernel) (by decide) phi199 (by decide +kernel)
theorem phi1990 : Nat.totient 1990 = 792 := step (p := 2) (m := 995) (by decide +kernel) (by decide) phi995 (by decide +kernel)
theorem cell995 : Covered 995 996 := singleton (i := 995) (by rw [show 2*995 = 1990 by decide, phi1990]; decide +kernel)
theorem grid994x996 : Covered 994 996 := pair cell994 cell995
theorem grid992x996 : Covered 992 996 := pair grid992x994 grid994x996
theorem phi1992 : Nat.totient 1992 = 656 := step (p := 2) (m := 996) (by decide +kernel) (by decide) phi996 (by decide +kernel)
theorem cell996 : Covered 996 997 := singleton (i := 996) (by rw [show 2*996 = 1992 by decide, phi1992]; decide +kernel)
theorem phi997 : Nat.totient 997 = 996 := step (p := 997) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1994 : Nat.totient 1994 = 996 := step (p := 2) (m := 997) (by decide +kernel) (by decide) phi997 (by decide +kernel)
theorem cell997 : Covered 997 998 := singleton (i := 997) (by rw [show 2*997 = 1994 by decide, phi1994]; decide +kernel)
theorem grid996x998 : Covered 996 998 := pair cell996 cell997
theorem phi1996 : Nat.totient 1996 = 996 := step (p := 2) (m := 998) (by decide +kernel) (by decide) phi998 (by decide +kernel)
theorem cell998 : Covered 998 999 := singleton (i := 998) (by rw [show 2*998 = 1996 by decide, phi1996]; decide +kernel)
theorem phi999 : Nat.totient 999 = 648 := step (p := 3) (m := 333) (by decide +kernel) (by decide) phi333 (by decide +kernel)
theorem phi1998 : Nat.totient 1998 = 648 := step (p := 2) (m := 999) (by decide +kernel) (by decide) phi999 (by decide +kernel)
theorem cell999 : Covered 999 1000 := singleton (i := 999) (by rw [show 2*999 = 1998 by decide, phi1998]; decide +kernel)
theorem phi2000 : Nat.totient 2000 = 800 := step (p := 2) (m := 1000) (by decide +kernel) (by decide) phi1000 (by decide +kernel)
theorem cell1000 : Covered 1000 1001 := singleton (i := 1000) (by rw [show 2*1000 = 2000 by decide, phi2000]; decide +kernel)
theorem grid999x1001 : Covered 999 1001 := pair cell999 cell1000
theorem grid998x1001 : Covered 998 1001 := pair cell998 grid999x1001
theorem grid996x1001 : Covered 996 1001 := pair grid996x998 grid998x1001
theorem grid992x1001 : Covered 992 1001 := pair grid992x996 grid996x1001
theorem grid983x1001 : Covered 983 1001 := pair grid983x992 grid992x1001
theorem phi1001 : Nat.totient 1001 = 720 := step (p := 7) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi2002 : Nat.totient 2002 = 720 := step (p := 2) (m := 1001) (by decide +kernel) (by decide) phi1001 (by decide +kernel)
theorem cell1001 : Covered 1001 1002 := singleton (i := 1001) (by rw [show 2*1001 = 2002 by decide, phi2002]; decide +kernel)
theorem phi2004 : Nat.totient 2004 = 664 := step (p := 2) (m := 1002) (by decide +kernel) (by decide) phi1002 (by decide +kernel)
theorem cell1002 : Covered 1002 1003 := singleton (i := 1002) (by rw [show 2*1002 = 2004 by decide, phi2004]; decide +kernel)
theorem grid1001x1003 : Covered 1001 1003 := pair cell1001 cell1002
theorem phi1003 : Nat.totient 1003 = 928 := step (p := 17) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi2006 : Nat.totient 2006 = 928 := step (p := 2) (m := 1003) (by decide +kernel) (by decide) phi1003 (by decide +kernel)
theorem cell1003 : Covered 1003 1004 := singleton (i := 1003) (by rw [show 2*1003 = 2006 by decide, phi2006]; decide +kernel)
theorem phi2008 : Nat.totient 2008 = 1000 := step (p := 2) (m := 1004) (by decide +kernel) (by decide) phi1004 (by decide +kernel)
theorem cell1004 : Covered 1004 1005 := singleton (i := 1004) (by rw [show 2*1004 = 2008 by decide, phi2008]; decide +kernel)
theorem grid1003x1005 : Covered 1003 1005 := pair cell1003 cell1004
theorem grid1001x1005 : Covered 1001 1005 := pair grid1001x1003 grid1003x1005
theorem phi1005 : Nat.totient 1005 = 528 := step (p := 3) (m := 335) (by decide +kernel) (by decide) phi335 (by decide +kernel)
theorem phi2010 : Nat.totient 2010 = 528 := step (p := 2) (m := 1005) (by decide +kernel) (by decide) phi1005 (by decide +kernel)
theorem cell1005 : Covered 1005 1006 := singleton (i := 1005) (by rw [show 2*1005 = 2010 by decide, phi2010]; decide +kernel)
theorem phi2012 : Nat.totient 2012 = 1004 := step (p := 2) (m := 1006) (by decide +kernel) (by decide) phi1006 (by decide +kernel)
theorem cell1006 : Covered 1006 1007 := singleton (i := 1006) (by rw [show 2*1006 = 2012 by decide, phi2012]; decide +kernel)
theorem grid1005x1007 : Covered 1005 1007 := pair cell1005 cell1006
theorem phi1007 : Nat.totient 1007 = 936 := step (p := 19) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi2014 : Nat.totient 2014 = 936 := step (p := 2) (m := 1007) (by decide +kernel) (by decide) phi1007 (by decide +kernel)
theorem cell1007 : Covered 1007 1008 := singleton (i := 1007) (by rw [show 2*1007 = 2014 by decide, phi2014]; decide +kernel)
theorem phi2016 : Nat.totient 2016 = 576 := step (p := 2) (m := 1008) (by decide +kernel) (by decide) phi1008 (by decide +kernel)
theorem cell1008 : Covered 1008 1009 := singleton (i := 1008) (by rw [show 2*1008 = 2016 by decide, phi2016]; decide +kernel)
theorem phi1009 : Nat.totient 1009 = 1008 := step (p := 1009) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2018 : Nat.totient 2018 = 1008 := step (p := 2) (m := 1009) (by decide +kernel) (by decide) phi1009 (by decide +kernel)
theorem cell1009 : Covered 1009 1010 := singleton (i := 1009) (by rw [show 2*1009 = 2018 by decide, phi2018]; decide +kernel)
theorem grid1008x1010 : Covered 1008 1010 := pair cell1008 cell1009
theorem grid1007x1010 : Covered 1007 1010 := pair cell1007 grid1008x1010
theorem grid1005x1010 : Covered 1005 1010 := pair grid1005x1007 grid1007x1010
theorem grid1001x1010 : Covered 1001 1010 := pair grid1001x1005 grid1005x1010
theorem phi2020 : Nat.totient 2020 = 800 := step (p := 2) (m := 1010) (by decide +kernel) (by decide) phi1010 (by decide +kernel)
theorem cell1010 : Covered 1010 1011 := singleton (i := 1010) (by rw [show 2*1010 = 2020 by decide, phi2020]; decide +kernel)
theorem phi1011 : Nat.totient 1011 = 672 := step (p := 3) (m := 337) (by decide +kernel) (by decide) phi337 (by decide +kernel)
theorem phi2022 : Nat.totient 2022 = 672 := step (p := 2) (m := 1011) (by decide +kernel) (by decide) phi1011 (by decide +kernel)
theorem cell1011 : Covered 1011 1012 := singleton (i := 1011) (by rw [show 2*1011 = 2022 by decide, phi2022]; decide +kernel)
theorem grid1010x1012 : Covered 1010 1012 := pair cell1010 cell1011
theorem phi2024 : Nat.totient 2024 = 880 := step (p := 2) (m := 1012) (by decide +kernel) (by decide) phi1012 (by decide +kernel)
theorem cell1012 : Covered 1012 1013 := singleton (i := 1012) (by rw [show 2*1012 = 2024 by decide, phi2024]; decide +kernel)
theorem phi1013 : Nat.totient 1013 = 1012 := step (p := 1013) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2026 : Nat.totient 2026 = 1012 := step (p := 2) (m := 1013) (by decide +kernel) (by decide) phi1013 (by decide +kernel)
theorem cell1013 : Covered 1013 1014 := singleton (i := 1013) (by rw [show 2*1013 = 2026 by decide, phi2026]; decide +kernel)
theorem phi2028 : Nat.totient 2028 = 624 := step (p := 2) (m := 1014) (by decide +kernel) (by decide) phi1014 (by decide +kernel)
theorem cell1014 : Covered 1014 1015 := singleton (i := 1014) (by rw [show 2*1014 = 2028 by decide, phi2028]; decide +kernel)
theorem grid1013x1015 : Covered 1013 1015 := pair cell1013 cell1014
theorem grid1012x1015 : Covered 1012 1015 := pair cell1012 grid1013x1015
theorem grid1010x1015 : Covered 1010 1015 := pair grid1010x1012 grid1012x1015
theorem phi1015 : Nat.totient 1015 = 672 := step (p := 5) (m := 203) (by decide +kernel) (by decide) phi203 (by decide +kernel)
theorem phi2030 : Nat.totient 2030 = 672 := step (p := 2) (m := 1015) (by decide +kernel) (by decide) phi1015 (by decide +kernel)
theorem cell1015 : Covered 1015 1016 := singleton (i := 1015) (by rw [show 2*1015 = 2030 by decide, phi2030]; decide +kernel)
theorem phi2032 : Nat.totient 2032 = 1008 := step (p := 2) (m := 1016) (by decide +kernel) (by decide) phi1016 (by decide +kernel)
theorem cell1016 : Covered 1016 1017 := singleton (i := 1016) (by rw [show 2*1016 = 2032 by decide, phi2032]; decide +kernel)
theorem grid1015x1017 : Covered 1015 1017 := pair cell1015 cell1016
theorem phi1017 : Nat.totient 1017 = 672 := step (p := 3) (m := 339) (by decide +kernel) (by decide) phi339 (by decide +kernel)
theorem phi2034 : Nat.totient 2034 = 672 := step (p := 2) (m := 1017) (by decide +kernel) (by decide) phi1017 (by decide +kernel)
theorem cell1017 : Covered 1017 1018 := singleton (i := 1017) (by rw [show 2*1017 = 2034 by decide, phi2034]; decide +kernel)
theorem phi2036 : Nat.totient 2036 = 1016 := step (p := 2) (m := 1018) (by decide +kernel) (by decide) phi1018 (by decide +kernel)
theorem cell1018 : Covered 1018 1019 := singleton (i := 1018) (by rw [show 2*1018 = 2036 by decide, phi2036]; decide +kernel)
theorem phi1019 : Nat.totient 1019 = 1018 := step (p := 1019) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2038 : Nat.totient 2038 = 1018 := step (p := 2) (m := 1019) (by decide +kernel) (by decide) phi1019 (by decide +kernel)
theorem cell1019 : Covered 1019 1020 := singleton (i := 1019) (by rw [show 2*1019 = 2038 by decide, phi2038]; decide +kernel)
theorem grid1018x1020 : Covered 1018 1020 := pair cell1018 cell1019
theorem grid1017x1020 : Covered 1017 1020 := pair cell1017 grid1018x1020
theorem grid1015x1020 : Covered 1015 1020 := pair grid1015x1017 grid1017x1020
theorem grid1010x1020 : Covered 1010 1020 := pair grid1010x1015 grid1015x1020
theorem grid1001x1020 : Covered 1001 1020 := pair grid1001x1010 grid1010x1020
theorem grid983x1020 : Covered 983 1020 := pair grid983x1001 grid1001x1020
theorem grid947x1020 : Covered 947 1020 := pair grid947x983 grid983x1020
theorem grid874x1020 : Covered 874 1020 := pair grid874x947 grid947x1020
theorem phi2040 : Nat.totient 2040 = 512 := step (p := 2) (m := 1020) (by decide +kernel) (by decide) phi1020 (by decide +kernel)
theorem cell1020 : Covered 1020 1021 := singleton (i := 1020) (by rw [show 2*1020 = 2040 by decide, phi2040]; decide +kernel)
theorem phi1021 : Nat.totient 1021 = 1020 := step (p := 1021) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2042 : Nat.totient 2042 = 1020 := step (p := 2) (m := 1021) (by decide +kernel) (by decide) phi1021 (by decide +kernel)
theorem cell1021 : Covered 1021 1022 := singleton (i := 1021) (by rw [show 2*1021 = 2042 by decide, phi2042]; decide +kernel)
theorem grid1020x1022 : Covered 1020 1022 := pair cell1020 cell1021
theorem phi2044 : Nat.totient 2044 = 864 := step (p := 2) (m := 1022) (by decide +kernel) (by decide) phi1022 (by decide +kernel)
theorem cell1022 : Covered 1022 1023 := singleton (i := 1022) (by rw [show 2*1022 = 2044 by decide, phi2044]; decide +kernel)
theorem phi1023 : Nat.totient 1023 = 600 := step (p := 3) (m := 341) (by decide +kernel) (by decide) phi341 (by decide +kernel)
theorem phi2046 : Nat.totient 2046 = 600 := step (p := 2) (m := 1023) (by decide +kernel) (by decide) phi1023 (by decide +kernel)
theorem cell1023 : Covered 1023 1024 := singleton (i := 1023) (by rw [show 2*1023 = 2046 by decide, phi2046]; decide +kernel)
theorem grid1022x1024 : Covered 1022 1024 := pair cell1022 cell1023
theorem grid1020x1024 : Covered 1020 1024 := pair grid1020x1022 grid1022x1024
theorem phi2048 : Nat.totient 2048 = 1024 := step (p := 2) (m := 1024) (by decide +kernel) (by decide) phi1024 (by decide +kernel)
theorem cell1024 : Covered 1024 1025 := singleton (i := 1024) (by rw [show 2*1024 = 2048 by decide, phi2048]; decide +kernel)
theorem phi1025 : Nat.totient 1025 = 800 := step (p := 5) (m := 205) (by decide +kernel) (by decide) phi205 (by decide +kernel)
theorem phi2050 : Nat.totient 2050 = 800 := step (p := 2) (m := 1025) (by decide +kernel) (by decide) phi1025 (by decide +kernel)
theorem cell1025 : Covered 1025 1026 := singleton (i := 1025) (by rw [show 2*1025 = 2050 by decide, phi2050]; decide +kernel)
theorem grid1024x1026 : Covered 1024 1026 := pair cell1024 cell1025
theorem phi2052 : Nat.totient 2052 = 648 := step (p := 2) (m := 1026) (by decide +kernel) (by decide) phi1026 (by decide +kernel)
theorem cell1026 : Covered 1026 1027 := singleton (i := 1026) (by rw [show 2*1026 = 2052 by decide, phi2052]; decide +kernel)
theorem phi1027 : Nat.totient 1027 = 936 := step (p := 13) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi2054 : Nat.totient 2054 = 936 := step (p := 2) (m := 1027) (by decide +kernel) (by decide) phi1027 (by decide +kernel)
theorem cell1027 : Covered 1027 1028 := singleton (i := 1027) (by rw [show 2*1027 = 2054 by decide, phi2054]; decide +kernel)
theorem phi2056 : Nat.totient 2056 = 1024 := step (p := 2) (m := 1028) (by decide +kernel) (by decide) phi1028 (by decide +kernel)
theorem cell1028 : Covered 1028 1029 := singleton (i := 1028) (by rw [show 2*1028 = 2056 by decide, phi2056]; decide +kernel)
theorem grid1027x1029 : Covered 1027 1029 := pair cell1027 cell1028
theorem grid1026x1029 : Covered 1026 1029 := pair cell1026 grid1027x1029
theorem grid1024x1029 : Covered 1024 1029 := pair grid1024x1026 grid1026x1029
theorem grid1020x1029 : Covered 1020 1029 := pair grid1020x1024 grid1024x1029
theorem phi1029 : Nat.totient 1029 = 588 := step (p := 3) (m := 343) (by decide +kernel) (by decide) phi343 (by decide +kernel)
theorem phi2058 : Nat.totient 2058 = 588 := step (p := 2) (m := 1029) (by decide +kernel) (by decide) phi1029 (by decide +kernel)
theorem cell1029 : Covered 1029 1030 := singleton (i := 1029) (by rw [show 2*1029 = 2058 by decide, phi2058]; decide +kernel)
theorem phi2060 : Nat.totient 2060 = 816 := step (p := 2) (m := 1030) (by decide +kernel) (by decide) phi1030 (by decide +kernel)
theorem cell1030 : Covered 1030 1031 := singleton (i := 1030) (by rw [show 2*1030 = 2060 by decide, phi2060]; decide +kernel)
theorem grid1029x1031 : Covered 1029 1031 := pair cell1029 cell1030
theorem phi1031 : Nat.totient 1031 = 1030 := step (p := 1031) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2062 : Nat.totient 2062 = 1030 := step (p := 2) (m := 1031) (by decide +kernel) (by decide) phi1031 (by decide +kernel)
theorem cell1031 : Covered 1031 1032 := singleton (i := 1031) (by rw [show 2*1031 = 2062 by decide, phi2062]; decide +kernel)
theorem phi2064 : Nat.totient 2064 = 672 := step (p := 2) (m := 1032) (by decide +kernel) (by decide) phi1032 (by decide +kernel)
theorem cell1032 : Covered 1032 1033 := singleton (i := 1032) (by rw [show 2*1032 = 2064 by decide, phi2064]; decide +kernel)
theorem grid1031x1033 : Covered 1031 1033 := pair cell1031 cell1032
theorem grid1029x1033 : Covered 1029 1033 := pair grid1029x1031 grid1031x1033
theorem phi1033 : Nat.totient 1033 = 1032 := step (p := 1033) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2066 : Nat.totient 2066 = 1032 := step (p := 2) (m := 1033) (by decide +kernel) (by decide) phi1033 (by decide +kernel)
theorem cell1033 : Covered 1033 1034 := singleton (i := 1033) (by rw [show 2*1033 = 2066 by decide, phi2066]; decide +kernel)
theorem phi2068 : Nat.totient 2068 = 920 := step (p := 2) (m := 1034) (by decide +kernel) (by decide) phi1034 (by decide +kernel)
theorem cell1034 : Covered 1034 1035 := singleton (i := 1034) (by rw [show 2*1034 = 2068 by decide, phi2068]; decide +kernel)
theorem grid1033x1035 : Covered 1033 1035 := pair cell1033 cell1034
theorem phi1035 : Nat.totient 1035 = 528 := step (p := 3) (m := 345) (by decide +kernel) (by decide) phi345 (by decide +kernel)
theorem phi2070 : Nat.totient 2070 = 528 := step (p := 2) (m := 1035) (by decide +kernel) (by decide) phi1035 (by decide +kernel)
theorem cell1035 : Covered 1035 1036 := singleton (i := 1035) (by rw [show 2*1035 = 2070 by decide, phi2070]; decide +kernel)
theorem phi2072 : Nat.totient 2072 = 864 := step (p := 2) (m := 1036) (by decide +kernel) (by decide) phi1036 (by decide +kernel)
theorem cell1036 : Covered 1036 1037 := singleton (i := 1036) (by rw [show 2*1036 = 2072 by decide, phi2072]; decide +kernel)
theorem phi1037 : Nat.totient 1037 = 960 := step (p := 17) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi2074 : Nat.totient 2074 = 960 := step (p := 2) (m := 1037) (by decide +kernel) (by decide) phi1037 (by decide +kernel)
theorem cell1037 : Covered 1037 1038 := singleton (i := 1037) (by rw [show 2*1037 = 2074 by decide, phi2074]; decide +kernel)
theorem grid1036x1038 : Covered 1036 1038 := pair cell1036 cell1037
theorem grid1035x1038 : Covered 1035 1038 := pair cell1035 grid1036x1038
theorem grid1033x1038 : Covered 1033 1038 := pair grid1033x1035 grid1035x1038
theorem grid1029x1038 : Covered 1029 1038 := pair grid1029x1033 grid1033x1038
theorem grid1020x1038 : Covered 1020 1038 := pair grid1020x1029 grid1029x1038
theorem phi2076 : Nat.totient 2076 = 688 := step (p := 2) (m := 1038) (by decide +kernel) (by decide) phi1038 (by decide +kernel)
theorem cell1038 : Covered 1038 1039 := singleton (i := 1038) (by rw [show 2*1038 = 2076 by decide, phi2076]; decide +kernel)
theorem phi1039 : Nat.totient 1039 = 1038 := step (p := 1039) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2078 : Nat.totient 2078 = 1038 := step (p := 2) (m := 1039) (by decide +kernel) (by decide) phi1039 (by decide +kernel)
theorem cell1039 : Covered 1039 1040 := singleton (i := 1039) (by rw [show 2*1039 = 2078 by decide, phi2078]; decide +kernel)
theorem grid1038x1040 : Covered 1038 1040 := pair cell1038 cell1039
theorem phi2080 : Nat.totient 2080 = 768 := step (p := 2) (m := 1040) (by decide +kernel) (by decide) phi1040 (by decide +kernel)
theorem cell1040 : Covered 1040 1041 := singleton (i := 1040) (by rw [show 2*1040 = 2080 by decide, phi2080]; decide +kernel)
theorem phi1041 : Nat.totient 1041 = 692 := step (p := 3) (m := 347) (by decide +kernel) (by decide) phi347 (by decide +kernel)
theorem phi2082 : Nat.totient 2082 = 692 := step (p := 2) (m := 1041) (by decide +kernel) (by decide) phi1041 (by decide +kernel)
theorem cell1041 : Covered 1041 1042 := singleton (i := 1041) (by rw [show 2*1041 = 2082 by decide, phi2082]; decide +kernel)
theorem grid1040x1042 : Covered 1040 1042 := pair cell1040 cell1041
theorem grid1038x1042 : Covered 1038 1042 := pair grid1038x1040 grid1040x1042
theorem phi2084 : Nat.totient 2084 = 1040 := step (p := 2) (m := 1042) (by decide +kernel) (by decide) phi1042 (by decide +kernel)
theorem cell1042 : Covered 1042 1043 := singleton (i := 1042) (by rw [show 2*1042 = 2084 by decide, phi2084]; decide +kernel)
theorem phi1043 : Nat.totient 1043 = 888 := step (p := 7) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi2086 : Nat.totient 2086 = 888 := step (p := 2) (m := 1043) (by decide +kernel) (by decide) phi1043 (by decide +kernel)
theorem cell1043 : Covered 1043 1044 := singleton (i := 1043) (by rw [show 2*1043 = 2086 by decide, phi2086]; decide +kernel)
theorem grid1042x1044 : Covered 1042 1044 := pair cell1042 cell1043
theorem phi2088 : Nat.totient 2088 = 672 := step (p := 2) (m := 1044) (by decide +kernel) (by decide) phi1044 (by decide +kernel)
theorem cell1044 : Covered 1044 1045 := singleton (i := 1044) (by rw [show 2*1044 = 2088 by decide, phi2088]; decide +kernel)
theorem phi1045 : Nat.totient 1045 = 720 := step (p := 5) (m := 209) (by decide +kernel) (by decide) phi209 (by decide +kernel)
theorem phi2090 : Nat.totient 2090 = 720 := step (p := 2) (m := 1045) (by decide +kernel) (by decide) phi1045 (by decide +kernel)
theorem cell1045 : Covered 1045 1046 := singleton (i := 1045) (by rw [show 2*1045 = 2090 by decide, phi2090]; decide +kernel)
theorem phi2092 : Nat.totient 2092 = 1044 := step (p := 2) (m := 1046) (by decide +kernel) (by decide) phi1046 (by decide +kernel)
theorem cell1046 : Covered 1046 1047 := singleton (i := 1046) (by rw [show 2*1046 = 2092 by decide, phi2092]; decide +kernel)
theorem grid1045x1047 : Covered 1045 1047 := pair cell1045 cell1046
theorem grid1044x1047 : Covered 1044 1047 := pair cell1044 grid1045x1047
theorem grid1042x1047 : Covered 1042 1047 := pair grid1042x1044 grid1044x1047
theorem grid1038x1047 : Covered 1038 1047 := pair grid1038x1042 grid1042x1047
theorem phi1047 : Nat.totient 1047 = 696 := step (p := 3) (m := 349) (by decide +kernel) (by decide) phi349 (by decide +kernel)
theorem phi2094 : Nat.totient 2094 = 696 := step (p := 2) (m := 1047) (by decide +kernel) (by decide) phi1047 (by decide +kernel)
theorem cell1047 : Covered 1047 1048 := singleton (i := 1047) (by rw [show 2*1047 = 2094 by decide, phi2094]; decide +kernel)
theorem phi2096 : Nat.totient 2096 = 1040 := step (p := 2) (m := 1048) (by decide +kernel) (by decide) phi1048 (by decide +kernel)
theorem cell1048 : Covered 1048 1049 := singleton (i := 1048) (by rw [show 2*1048 = 2096 by decide, phi2096]; decide +kernel)
theorem grid1047x1049 : Covered 1047 1049 := pair cell1047 cell1048
theorem phi1049 : Nat.totient 1049 = 1048 := step (p := 1049) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2098 : Nat.totient 2098 = 1048 := step (p := 2) (m := 1049) (by decide +kernel) (by decide) phi1049 (by decide +kernel)
theorem cell1049 : Covered 1049 1050 := singleton (i := 1049) (by rw [show 2*1049 = 2098 by decide, phi2098]; decide +kernel)
theorem phi2100 : Nat.totient 2100 = 480 := step (p := 2) (m := 1050) (by decide +kernel) (by decide) phi1050 (by decide +kernel)
theorem cell1050 : Covered 1050 1051 := singleton (i := 1050) (by rw [show 2*1050 = 2100 by decide, phi2100]; decide +kernel)
theorem grid1049x1051 : Covered 1049 1051 := pair cell1049 cell1050
theorem grid1047x1051 : Covered 1047 1051 := pair grid1047x1049 grid1049x1051
theorem phi1051 : Nat.totient 1051 = 1050 := step (p := 1051) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2102 : Nat.totient 2102 = 1050 := step (p := 2) (m := 1051) (by decide +kernel) (by decide) phi1051 (by decide +kernel)
theorem cell1051 : Covered 1051 1052 := singleton (i := 1051) (by rw [show 2*1051 = 2102 by decide, phi2102]; decide +kernel)
theorem phi2104 : Nat.totient 2104 = 1048 := step (p := 2) (m := 1052) (by decide +kernel) (by decide) phi1052 (by decide +kernel)
theorem cell1052 : Covered 1052 1053 := singleton (i := 1052) (by rw [show 2*1052 = 2104 by decide, phi2104]; decide +kernel)
theorem grid1051x1053 : Covered 1051 1053 := pair cell1051 cell1052
theorem phi1053 : Nat.totient 1053 = 648 := step (p := 3) (m := 351) (by decide +kernel) (by decide) phi351 (by decide +kernel)
theorem phi2106 : Nat.totient 2106 = 648 := step (p := 2) (m := 1053) (by decide +kernel) (by decide) phi1053 (by decide +kernel)
theorem cell1053 : Covered 1053 1054 := singleton (i := 1053) (by rw [show 2*1053 = 2106 by decide, phi2106]; decide +kernel)
theorem phi2108 : Nat.totient 2108 = 960 := step (p := 2) (m := 1054) (by decide +kernel) (by decide) phi1054 (by decide +kernel)
theorem cell1054 : Covered 1054 1055 := singleton (i := 1054) (by rw [show 2*1054 = 2108 by decide, phi2108]; decide +kernel)
theorem phi1055 : Nat.totient 1055 = 840 := step (p := 5) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem phi2110 : Nat.totient 2110 = 840 := step (p := 2) (m := 1055) (by decide +kernel) (by decide) phi1055 (by decide +kernel)
theorem cell1055 : Covered 1055 1056 := singleton (i := 1055) (by rw [show 2*1055 = 2110 by decide, phi2110]; decide +kernel)
theorem grid1054x1056 : Covered 1054 1056 := pair cell1054 cell1055
theorem grid1053x1056 : Covered 1053 1056 := pair cell1053 grid1054x1056
theorem grid1051x1056 : Covered 1051 1056 := pair grid1051x1053 grid1053x1056
theorem grid1047x1056 : Covered 1047 1056 := pair grid1047x1051 grid1051x1056
theorem grid1038x1056 : Covered 1038 1056 := pair grid1038x1047 grid1047x1056
theorem grid1020x1056 : Covered 1020 1056 := pair grid1020x1038 grid1038x1056
theorem phi2112 : Nat.totient 2112 = 640 := step (p := 2) (m := 1056) (by decide +kernel) (by decide) phi1056 (by decide +kernel)
theorem cell1056 : Covered 1056 1057 := singleton (i := 1056) (by rw [show 2*1056 = 2112 by decide, phi2112]; decide +kernel)
theorem phi1057 : Nat.totient 1057 = 900 := step (p := 7) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi2114 : Nat.totient 2114 = 900 := step (p := 2) (m := 1057) (by decide +kernel) (by decide) phi1057 (by decide +kernel)
theorem cell1057 : Covered 1057 1058 := singleton (i := 1057) (by rw [show 2*1057 = 2114 by decide, phi2114]; decide +kernel)
theorem grid1056x1058 : Covered 1056 1058 := pair cell1056 cell1057
theorem phi2116 : Nat.totient 2116 = 1012 := step (p := 2) (m := 1058) (by decide +kernel) (by decide) phi1058 (by decide +kernel)
theorem cell1058 : Covered 1058 1059 := singleton (i := 1058) (by rw [show 2*1058 = 2116 by decide, phi2116]; decide +kernel)
theorem phi1059 : Nat.totient 1059 = 704 := step (p := 3) (m := 353) (by decide +kernel) (by decide) phi353 (by decide +kernel)
theorem phi2118 : Nat.totient 2118 = 704 := step (p := 2) (m := 1059) (by decide +kernel) (by decide) phi1059 (by decide +kernel)
theorem cell1059 : Covered 1059 1060 := singleton (i := 1059) (by rw [show 2*1059 = 2118 by decide, phi2118]; decide +kernel)
theorem grid1058x1060 : Covered 1058 1060 := pair cell1058 cell1059
theorem grid1056x1060 : Covered 1056 1060 := pair grid1056x1058 grid1058x1060
theorem phi2120 : Nat.totient 2120 = 832 := step (p := 2) (m := 1060) (by decide +kernel) (by decide) phi1060 (by decide +kernel)
theorem cell1060 : Covered 1060 1061 := singleton (i := 1060) (by rw [show 2*1060 = 2120 by decide, phi2120]; decide +kernel)
theorem phi1061 : Nat.totient 1061 = 1060 := step (p := 1061) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2122 : Nat.totient 2122 = 1060 := step (p := 2) (m := 1061) (by decide +kernel) (by decide) phi1061 (by decide +kernel)
theorem cell1061 : Covered 1061 1062 := singleton (i := 1061) (by rw [show 2*1061 = 2122 by decide, phi2122]; decide +kernel)
theorem grid1060x1062 : Covered 1060 1062 := pair cell1060 cell1061
theorem phi2124 : Nat.totient 2124 = 696 := step (p := 2) (m := 1062) (by decide +kernel) (by decide) phi1062 (by decide +kernel)
theorem cell1062 : Covered 1062 1063 := singleton (i := 1062) (by rw [show 2*1062 = 2124 by decide, phi2124]; decide +kernel)
theorem phi1063 : Nat.totient 1063 = 1062 := step (p := 1063) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2126 : Nat.totient 2126 = 1062 := step (p := 2) (m := 1063) (by decide +kernel) (by decide) phi1063 (by decide +kernel)
theorem cell1063 : Covered 1063 1064 := singleton (i := 1063) (by rw [show 2*1063 = 2126 by decide, phi2126]; decide +kernel)
theorem phi2128 : Nat.totient 2128 = 864 := step (p := 2) (m := 1064) (by decide +kernel) (by decide) phi1064 (by decide +kernel)
theorem cell1064 : Covered 1064 1065 := singleton (i := 1064) (by rw [show 2*1064 = 2128 by decide, phi2128]; decide +kernel)
theorem grid1063x1065 : Covered 1063 1065 := pair cell1063 cell1064
theorem grid1062x1065 : Covered 1062 1065 := pair cell1062 grid1063x1065
theorem grid1060x1065 : Covered 1060 1065 := pair grid1060x1062 grid1062x1065
theorem grid1056x1065 : Covered 1056 1065 := pair grid1056x1060 grid1060x1065
theorem phi1065 : Nat.totient 1065 = 560 := step (p := 3) (m := 355) (by decide +kernel) (by decide) phi355 (by decide +kernel)
theorem phi2130 : Nat.totient 2130 = 560 := step (p := 2) (m := 1065) (by decide +kernel) (by decide) phi1065 (by decide +kernel)
theorem cell1065 : Covered 1065 1066 := singleton (i := 1065) (by rw [show 2*1065 = 2130 by decide, phi2130]; decide +kernel)
theorem phi2132 : Nat.totient 2132 = 960 := step (p := 2) (m := 1066) (by decide +kernel) (by decide) phi1066 (by decide +kernel)
theorem cell1066 : Covered 1066 1067 := singleton (i := 1066) (by rw [show 2*1066 = 2132 by decide, phi2132]; decide +kernel)
theorem grid1065x1067 : Covered 1065 1067 := pair cell1065 cell1066
theorem phi1067 : Nat.totient 1067 = 960 := step (p := 11) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi2134 : Nat.totient 2134 = 960 := step (p := 2) (m := 1067) (by decide +kernel) (by decide) phi1067 (by decide +kernel)
theorem cell1067 : Covered 1067 1068 := singleton (i := 1067) (by rw [show 2*1067 = 2134 by decide, phi2134]; decide +kernel)
theorem phi2136 : Nat.totient 2136 = 704 := step (p := 2) (m := 1068) (by decide +kernel) (by decide) phi1068 (by decide +kernel)
theorem cell1068 : Covered 1068 1069 := singleton (i := 1068) (by rw [show 2*1068 = 2136 by decide, phi2136]; decide +kernel)
theorem grid1067x1069 : Covered 1067 1069 := pair cell1067 cell1068
theorem grid1065x1069 : Covered 1065 1069 := pair grid1065x1067 grid1067x1069
theorem phi1069 : Nat.totient 1069 = 1068 := step (p := 1069) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2138 : Nat.totient 2138 = 1068 := step (p := 2) (m := 1069) (by decide +kernel) (by decide) phi1069 (by decide +kernel)
theorem cell1069 : Covered 1069 1070 := singleton (i := 1069) (by rw [show 2*1069 = 2138 by decide, phi2138]; decide +kernel)
theorem phi2140 : Nat.totient 2140 = 848 := step (p := 2) (m := 1070) (by decide +kernel) (by decide) phi1070 (by decide +kernel)
theorem cell1070 : Covered 1070 1071 := singleton (i := 1070) (by rw [show 2*1070 = 2140 by decide, phi2140]; decide +kernel)
theorem grid1069x1071 : Covered 1069 1071 := pair cell1069 cell1070
theorem phi1071 : Nat.totient 1071 = 576 := step (p := 3) (m := 357) (by decide +kernel) (by decide) phi357 (by decide +kernel)
theorem phi2142 : Nat.totient 2142 = 576 := step (p := 2) (m := 1071) (by decide +kernel) (by decide) phi1071 (by decide +kernel)
theorem cell1071 : Covered 1071 1072 := singleton (i := 1071) (by rw [show 2*1071 = 2142 by decide, phi2142]; decide +kernel)
theorem phi2144 : Nat.totient 2144 = 1056 := step (p := 2) (m := 1072) (by decide +kernel) (by decide) phi1072 (by decide +kernel)
theorem cell1072 : Covered 1072 1073 := singleton (i := 1072) (by rw [show 2*1072 = 2144 by decide, phi2144]; decide +kernel)
theorem phi1073 : Nat.totient 1073 = 1008 := step (p := 29) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi2146 : Nat.totient 2146 = 1008 := step (p := 2) (m := 1073) (by decide +kernel) (by decide) phi1073 (by decide +kernel)
theorem cell1073 : Covered 1073 1074 := singleton (i := 1073) (by rw [show 2*1073 = 2146 by decide, phi2146]; decide +kernel)
theorem grid1072x1074 : Covered 1072 1074 := pair cell1072 cell1073
theorem grid1071x1074 : Covered 1071 1074 := pair cell1071 grid1072x1074
theorem grid1069x1074 : Covered 1069 1074 := pair grid1069x1071 grid1071x1074
theorem grid1065x1074 : Covered 1065 1074 := pair grid1065x1069 grid1069x1074
theorem grid1056x1074 : Covered 1056 1074 := pair grid1056x1065 grid1065x1074
theorem phi2148 : Nat.totient 2148 = 712 := step (p := 2) (m := 1074) (by decide +kernel) (by decide) phi1074 (by decide +kernel)
theorem cell1074 : Covered 1074 1075 := singleton (i := 1074) (by rw [show 2*1074 = 2148 by decide, phi2148]; decide +kernel)
theorem phi1075 : Nat.totient 1075 = 840 := step (p := 5) (m := 215) (by decide +kernel) (by decide) phi215 (by decide +kernel)
theorem phi2150 : Nat.totient 2150 = 840 := step (p := 2) (m := 1075) (by decide +kernel) (by decide) phi1075 (by decide +kernel)
theorem cell1075 : Covered 1075 1076 := singleton (i := 1075) (by rw [show 2*1075 = 2150 by decide, phi2150]; decide +kernel)
theorem grid1074x1076 : Covered 1074 1076 := pair cell1074 cell1075
theorem phi2152 : Nat.totient 2152 = 1072 := step (p := 2) (m := 1076) (by decide +kernel) (by decide) phi1076 (by decide +kernel)
theorem cell1076 : Covered 1076 1077 := singleton (i := 1076) (by rw [show 2*1076 = 2152 by decide, phi2152]; decide +kernel)
theorem phi1077 : Nat.totient 1077 = 716 := step (p := 3) (m := 359) (by decide +kernel) (by decide) phi359 (by decide +kernel)
theorem phi2154 : Nat.totient 2154 = 716 := step (p := 2) (m := 1077) (by decide +kernel) (by decide) phi1077 (by decide +kernel)
theorem cell1077 : Covered 1077 1078 := singleton (i := 1077) (by rw [show 2*1077 = 2154 by decide, phi2154]; decide +kernel)
theorem grid1076x1078 : Covered 1076 1078 := pair cell1076 cell1077
theorem grid1074x1078 : Covered 1074 1078 := pair grid1074x1076 grid1076x1078
theorem phi2156 : Nat.totient 2156 = 840 := step (p := 2) (m := 1078) (by decide +kernel) (by decide) phi1078 (by decide +kernel)
theorem cell1078 : Covered 1078 1079 := singleton (i := 1078) (by rw [show 2*1078 = 2156 by decide, phi2156]; decide +kernel)
theorem phi1079 : Nat.totient 1079 = 984 := step (p := 13) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi2158 : Nat.totient 2158 = 984 := step (p := 2) (m := 1079) (by decide +kernel) (by decide) phi1079 (by decide +kernel)
theorem cell1079 : Covered 1079 1080 := singleton (i := 1079) (by rw [show 2*1079 = 2158 by decide, phi2158]; decide +kernel)
theorem grid1078x1080 : Covered 1078 1080 := pair cell1078 cell1079
theorem phi2160 : Nat.totient 2160 = 576 := step (p := 2) (m := 1080) (by decide +kernel) (by decide) phi1080 (by decide +kernel)
theorem cell1080 : Covered 1080 1081 := singleton (i := 1080) (by rw [show 2*1080 = 2160 by decide, phi2160]; decide +kernel)
theorem phi1081 : Nat.totient 1081 = 1012 := step (p := 23) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi2162 : Nat.totient 2162 = 1012 := step (p := 2) (m := 1081) (by decide +kernel) (by decide) phi1081 (by decide +kernel)
theorem cell1081 : Covered 1081 1082 := singleton (i := 1081) (by rw [show 2*1081 = 2162 by decide, phi2162]; decide +kernel)
theorem phi2164 : Nat.totient 2164 = 1080 := step (p := 2) (m := 1082) (by decide +kernel) (by decide) phi1082 (by decide +kernel)
theorem cell1082 : Covered 1082 1083 := singleton (i := 1082) (by rw [show 2*1082 = 2164 by decide, phi2164]; decide +kernel)
theorem grid1081x1083 : Covered 1081 1083 := pair cell1081 cell1082
theorem grid1080x1083 : Covered 1080 1083 := pair cell1080 grid1081x1083
theorem grid1078x1083 : Covered 1078 1083 := pair grid1078x1080 grid1080x1083
theorem grid1074x1083 : Covered 1074 1083 := pair grid1074x1078 grid1078x1083
theorem phi1083 : Nat.totient 1083 = 684 := step (p := 3) (m := 361) (by decide +kernel) (by decide) phi361 (by decide +kernel)
theorem phi2166 : Nat.totient 2166 = 684 := step (p := 2) (m := 1083) (by decide +kernel) (by decide) phi1083 (by decide +kernel)
theorem cell1083 : Covered 1083 1084 := singleton (i := 1083) (by rw [show 2*1083 = 2166 by decide, phi2166]; decide +kernel)
theorem phi2168 : Nat.totient 2168 = 1080 := step (p := 2) (m := 1084) (by decide +kernel) (by decide) phi1084 (by decide +kernel)
theorem cell1084 : Covered 1084 1085 := singleton (i := 1084) (by rw [show 2*1084 = 2168 by decide, phi2168]; decide +kernel)
theorem grid1083x1085 : Covered 1083 1085 := pair cell1083 cell1084
theorem phi1085 : Nat.totient 1085 = 720 := step (p := 5) (m := 217) (by decide +kernel) (by decide) phi217 (by decide +kernel)
theorem phi2170 : Nat.totient 2170 = 720 := step (p := 2) (m := 1085) (by decide +kernel) (by decide) phi1085 (by decide +kernel)
theorem cell1085 : Covered 1085 1086 := singleton (i := 1085) (by rw [show 2*1085 = 2170 by decide, phi2170]; decide +kernel)
theorem phi2172 : Nat.totient 2172 = 720 := step (p := 2) (m := 1086) (by decide +kernel) (by decide) phi1086 (by decide +kernel)
theorem cell1086 : Covered 1086 1087 := singleton (i := 1086) (by rw [show 2*1086 = 2172 by decide, phi2172]; decide +kernel)
theorem phi1087 : Nat.totient 1087 = 1086 := step (p := 1087) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2174 : Nat.totient 2174 = 1086 := step (p := 2) (m := 1087) (by decide +kernel) (by decide) phi1087 (by decide +kernel)
theorem cell1087 : Covered 1087 1088 := singleton (i := 1087) (by rw [show 2*1087 = 2174 by decide, phi2174]; decide +kernel)
theorem grid1086x1088 : Covered 1086 1088 := pair cell1086 cell1087
theorem grid1085x1088 : Covered 1085 1088 := pair cell1085 grid1086x1088
theorem grid1083x1088 : Covered 1083 1088 := pair grid1083x1085 grid1085x1088
theorem phi2176 : Nat.totient 2176 = 1024 := step (p := 2) (m := 1088) (by decide +kernel) (by decide) phi1088 (by decide +kernel)
theorem cell1088 : Covered 1088 1089 := singleton (i := 1088) (by rw [show 2*1088 = 2176 by decide, phi2176]; decide +kernel)
theorem phi1089 : Nat.totient 1089 = 660 := step (p := 3) (m := 363) (by decide +kernel) (by decide) phi363 (by decide +kernel)
theorem phi2178 : Nat.totient 2178 = 660 := step (p := 2) (m := 1089) (by decide +kernel) (by decide) phi1089 (by decide +kernel)
theorem cell1089 : Covered 1089 1090 := singleton (i := 1089) (by rw [show 2*1089 = 2178 by decide, phi2178]; decide +kernel)
theorem grid1088x1090 : Covered 1088 1090 := pair cell1088 cell1089
theorem phi2180 : Nat.totient 2180 = 864 := step (p := 2) (m := 1090) (by decide +kernel) (by decide) phi1090 (by decide +kernel)
theorem cell1090 : Covered 1090 1091 := singleton (i := 1090) (by rw [show 2*1090 = 2180 by decide, phi2180]; decide +kernel)
theorem phi1091 : Nat.totient 1091 = 1090 := step (p := 1091) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2182 : Nat.totient 2182 = 1090 := step (p := 2) (m := 1091) (by decide +kernel) (by decide) phi1091 (by decide +kernel)
theorem cell1091 : Covered 1091 1092 := singleton (i := 1091) (by rw [show 2*1091 = 2182 by decide, phi2182]; decide +kernel)
theorem phi2184 : Nat.totient 2184 = 576 := step (p := 2) (m := 1092) (by decide +kernel) (by decide) phi1092 (by decide +kernel)
theorem cell1092 : Covered 1092 1093 := singleton (i := 1092) (by rw [show 2*1092 = 2184 by decide, phi2184]; decide +kernel)
theorem grid1091x1093 : Covered 1091 1093 := pair cell1091 cell1092
theorem grid1090x1093 : Covered 1090 1093 := pair cell1090 grid1091x1093
theorem grid1088x1093 : Covered 1088 1093 := pair grid1088x1090 grid1090x1093
theorem grid1083x1093 : Covered 1083 1093 := pair grid1083x1088 grid1088x1093
theorem grid1074x1093 : Covered 1074 1093 := pair grid1074x1083 grid1083x1093
theorem grid1056x1093 : Covered 1056 1093 := pair grid1056x1074 grid1074x1093
theorem grid1020x1093 : Covered 1020 1093 := pair grid1020x1056 grid1056x1093
theorem phi1093 : Nat.totient 1093 = 1092 := step (p := 1093) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2186 : Nat.totient 2186 = 1092 := step (p := 2) (m := 1093) (by decide +kernel) (by decide) phi1093 (by decide +kernel)
theorem cell1093 : Covered 1093 1094 := singleton (i := 1093) (by rw [show 2*1093 = 2186 by decide, phi2186]; decide +kernel)
theorem phi2188 : Nat.totient 2188 = 1092 := step (p := 2) (m := 1094) (by decide +kernel) (by decide) phi1094 (by decide +kernel)
theorem cell1094 : Covered 1094 1095 := singleton (i := 1094) (by rw [show 2*1094 = 2188 by decide, phi2188]; decide +kernel)
theorem grid1093x1095 : Covered 1093 1095 := pair cell1093 cell1094
theorem phi1095 : Nat.totient 1095 = 576 := step (p := 3) (m := 365) (by decide +kernel) (by decide) phi365 (by decide +kernel)
theorem phi2190 : Nat.totient 2190 = 576 := step (p := 2) (m := 1095) (by decide +kernel) (by decide) phi1095 (by decide +kernel)
theorem cell1095 : Covered 1095 1096 := singleton (i := 1095) (by rw [show 2*1095 = 2190 by decide, phi2190]; decide +kernel)
theorem phi2192 : Nat.totient 2192 = 1088 := step (p := 2) (m := 1096) (by decide +kernel) (by decide) phi1096 (by decide +kernel)
theorem cell1096 : Covered 1096 1097 := singleton (i := 1096) (by rw [show 2*1096 = 2192 by decide, phi2192]; decide +kernel)
theorem grid1095x1097 : Covered 1095 1097 := pair cell1095 cell1096
theorem grid1093x1097 : Covered 1093 1097 := pair grid1093x1095 grid1095x1097
theorem phi1097 : Nat.totient 1097 = 1096 := step (p := 1097) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2194 : Nat.totient 2194 = 1096 := step (p := 2) (m := 1097) (by decide +kernel) (by decide) phi1097 (by decide +kernel)
theorem cell1097 : Covered 1097 1098 := singleton (i := 1097) (by rw [show 2*1097 = 2194 by decide, phi2194]; decide +kernel)
theorem phi2196 : Nat.totient 2196 = 720 := step (p := 2) (m := 1098) (by decide +kernel) (by decide) phi1098 (by decide +kernel)
theorem cell1098 : Covered 1098 1099 := singleton (i := 1098) (by rw [show 2*1098 = 2196 by decide, phi2196]; decide +kernel)
theorem grid1097x1099 : Covered 1097 1099 := pair cell1097 cell1098
theorem phi1099 : Nat.totient 1099 = 936 := step (p := 7) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi2198 : Nat.totient 2198 = 936 := step (p := 2) (m := 1099) (by decide +kernel) (by decide) phi1099 (by decide +kernel)
theorem cell1099 : Covered 1099 1100 := singleton (i := 1099) (by rw [show 2*1099 = 2198 by decide, phi2198]; decide +kernel)
theorem phi2200 : Nat.totient 2200 = 800 := step (p := 2) (m := 1100) (by decide +kernel) (by decide) phi1100 (by decide +kernel)
theorem cell1100 : Covered 1100 1101 := singleton (i := 1100) (by rw [show 2*1100 = 2200 by decide, phi2200]; decide +kernel)
theorem phi1101 : Nat.totient 1101 = 732 := step (p := 3) (m := 367) (by decide +kernel) (by decide) phi367 (by decide +kernel)
theorem phi2202 : Nat.totient 2202 = 732 := step (p := 2) (m := 1101) (by decide +kernel) (by decide) phi1101 (by decide +kernel)
theorem cell1101 : Covered 1101 1102 := singleton (i := 1101) (by rw [show 2*1101 = 2202 by decide, phi2202]; decide +kernel)
theorem grid1100x1102 : Covered 1100 1102 := pair cell1100 cell1101
theorem grid1099x1102 : Covered 1099 1102 := pair cell1099 grid1100x1102
theorem grid1097x1102 : Covered 1097 1102 := pair grid1097x1099 grid1099x1102
theorem grid1093x1102 : Covered 1093 1102 := pair grid1093x1097 grid1097x1102
theorem phi2204 : Nat.totient 2204 = 1008 := step (p := 2) (m := 1102) (by decide +kernel) (by decide) phi1102 (by decide +kernel)
theorem cell1102 : Covered 1102 1103 := singleton (i := 1102) (by rw [show 2*1102 = 2204 by decide, phi2204]; decide +kernel)
theorem phi1103 : Nat.totient 1103 = 1102 := step (p := 1103) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2206 : Nat.totient 2206 = 1102 := step (p := 2) (m := 1103) (by decide +kernel) (by decide) phi1103 (by decide +kernel)
theorem cell1103 : Covered 1103 1104 := singleton (i := 1103) (by rw [show 2*1103 = 2206 by decide, phi2206]; decide +kernel)
theorem grid1102x1104 : Covered 1102 1104 := pair cell1102 cell1103
theorem phi2208 : Nat.totient 2208 = 704 := step (p := 2) (m := 1104) (by decide +kernel) (by decide) phi1104 (by decide +kernel)
theorem cell1104 : Covered 1104 1105 := singleton (i := 1104) (by rw [show 2*1104 = 2208 by decide, phi2208]; decide +kernel)
theorem phi1105 : Nat.totient 1105 = 768 := step (p := 5) (m := 221) (by decide +kernel) (by decide) phi221 (by decide +kernel)
theorem phi2210 : Nat.totient 2210 = 768 := step (p := 2) (m := 1105) (by decide +kernel) (by decide) phi1105 (by decide +kernel)
theorem cell1105 : Covered 1105 1106 := singleton (i := 1105) (by rw [show 2*1105 = 2210 by decide, phi2210]; decide +kernel)
theorem grid1104x1106 : Covered 1104 1106 := pair cell1104 cell1105
theorem grid1102x1106 : Covered 1102 1106 := pair grid1102x1104 grid1104x1106
theorem phi2212 : Nat.totient 2212 = 936 := step (p := 2) (m := 1106) (by decide +kernel) (by decide) phi1106 (by decide +kernel)
theorem cell1106 : Covered 1106 1107 := singleton (i := 1106) (by rw [show 2*1106 = 2212 by decide, phi2212]; decide +kernel)
theorem phi1107 : Nat.totient 1107 = 720 := step (p := 3) (m := 369) (by decide +kernel) (by decide) phi369 (by decide +kernel)
theorem phi2214 : Nat.totient 2214 = 720 := step (p := 2) (m := 1107) (by decide +kernel) (by decide) phi1107 (by decide +kernel)
theorem cell1107 : Covered 1107 1108 := singleton (i := 1107) (by rw [show 2*1107 = 2214 by decide, phi2214]; decide +kernel)
theorem grid1106x1108 : Covered 1106 1108 := pair cell1106 cell1107
theorem phi2216 : Nat.totient 2216 = 1104 := step (p := 2) (m := 1108) (by decide +kernel) (by decide) phi1108 (by decide +kernel)
theorem cell1108 : Covered 1108 1109 := singleton (i := 1108) (by rw [show 2*1108 = 2216 by decide, phi2216]; decide +kernel)
theorem phi1109 : Nat.totient 1109 = 1108 := step (p := 1109) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2218 : Nat.totient 2218 = 1108 := step (p := 2) (m := 1109) (by decide +kernel) (by decide) phi1109 (by decide +kernel)
theorem cell1109 : Covered 1109 1110 := singleton (i := 1109) (by rw [show 2*1109 = 2218 by decide, phi2218]; decide +kernel)
theorem phi2220 : Nat.totient 2220 = 576 := step (p := 2) (m := 1110) (by decide +kernel) (by decide) phi1110 (by decide +kernel)
theorem cell1110 : Covered 1110 1111 := singleton (i := 1110) (by rw [show 2*1110 = 2220 by decide, phi2220]; decide +kernel)
theorem grid1109x1111 : Covered 1109 1111 := pair cell1109 cell1110
theorem grid1108x1111 : Covered 1108 1111 := pair cell1108 grid1109x1111
theorem grid1106x1111 : Covered 1106 1111 := pair grid1106x1108 grid1108x1111
theorem grid1102x1111 : Covered 1102 1111 := pair grid1102x1106 grid1106x1111
theorem grid1093x1111 : Covered 1093 1111 := pair grid1093x1102 grid1102x1111
theorem phi1111 : Nat.totient 1111 = 1000 := step (p := 11) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi2222 : Nat.totient 2222 = 1000 := step (p := 2) (m := 1111) (by decide +kernel) (by decide) phi1111 (by decide +kernel)
theorem cell1111 : Covered 1111 1112 := singleton (i := 1111) (by rw [show 2*1111 = 2222 by decide, phi2222]; decide +kernel)
theorem phi2224 : Nat.totient 2224 = 1104 := step (p := 2) (m := 1112) (by decide +kernel) (by decide) phi1112 (by decide +kernel)
theorem cell1112 : Covered 1112 1113 := singleton (i := 1112) (by rw [show 2*1112 = 2224 by decide, phi2224]; decide +kernel)
theorem grid1111x1113 : Covered 1111 1113 := pair cell1111 cell1112
theorem phi1113 : Nat.totient 1113 = 624 := step (p := 3) (m := 371) (by decide +kernel) (by decide) phi371 (by decide +kernel)
theorem phi2226 : Nat.totient 2226 = 624 := step (p := 2) (m := 1113) (by decide +kernel) (by decide) phi1113 (by decide +kernel)
theorem cell1113 : Covered 1113 1114 := singleton (i := 1113) (by rw [show 2*1113 = 2226 by decide, phi2226]; decide +kernel)
theorem phi2228 : Nat.totient 2228 = 1112 := step (p := 2) (m := 1114) (by decide +kernel) (by decide) phi1114 (by decide +kernel)
theorem cell1114 : Covered 1114 1115 := singleton (i := 1114) (by rw [show 2*1114 = 2228 by decide, phi2228]; decide +kernel)
theorem grid1113x1115 : Covered 1113 1115 := pair cell1113 cell1114
theorem grid1111x1115 : Covered 1111 1115 := pair grid1111x1113 grid1113x1115
theorem phi1115 : Nat.totient 1115 = 888 := step (p := 5) (m := 223) (by decide +kernel) (by decide) phi223 (by decide +kernel)
theorem phi2230 : Nat.totient 2230 = 888 := step (p := 2) (m := 1115) (by decide +kernel) (by decide) phi1115 (by decide +kernel)
theorem cell1115 : Covered 1115 1116 := singleton (i := 1115) (by rw [show 2*1115 = 2230 by decide, phi2230]; decide +kernel)
theorem phi2232 : Nat.totient 2232 = 720 := step (p := 2) (m := 1116) (by decide +kernel) (by decide) phi1116 (by decide +kernel)
theorem cell1116 : Covered 1116 1117 := singleton (i := 1116) (by rw [show 2*1116 = 2232 by decide, phi2232]; decide +kernel)
theorem grid1115x1117 : Covered 1115 1117 := pair cell1115 cell1116
theorem phi1117 : Nat.totient 1117 = 1116 := step (p := 1117) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2234 : Nat.totient 2234 = 1116 := step (p := 2) (m := 1117) (by decide +kernel) (by decide) phi1117 (by decide +kernel)
theorem cell1117 : Covered 1117 1118 := singleton (i := 1117) (by rw [show 2*1117 = 2234 by decide, phi2234]; decide +kernel)
theorem phi2236 : Nat.totient 2236 = 1008 := step (p := 2) (m := 1118) (by decide +kernel) (by decide) phi1118 (by decide +kernel)
theorem cell1118 : Covered 1118 1119 := singleton (i := 1118) (by rw [show 2*1118 = 2236 by decide, phi2236]; decide +kernel)
theorem phi1119 : Nat.totient 1119 = 744 := step (p := 3) (m := 373) (by decide +kernel) (by decide) phi373 (by decide +kernel)
theorem phi2238 : Nat.totient 2238 = 744 := step (p := 2) (m := 1119) (by decide +kernel) (by decide) phi1119 (by decide +kernel)
theorem cell1119 : Covered 1119 1120 := singleton (i := 1119) (by rw [show 2*1119 = 2238 by decide, phi2238]; decide +kernel)
theorem grid1118x1120 : Covered 1118 1120 := pair cell1118 cell1119
theorem grid1117x1120 : Covered 1117 1120 := pair cell1117 grid1118x1120
theorem grid1115x1120 : Covered 1115 1120 := pair grid1115x1117 grid1117x1120
theorem grid1111x1120 : Covered 1111 1120 := pair grid1111x1115 grid1115x1120
theorem phi2240 : Nat.totient 2240 = 768 := step (p := 2) (m := 1120) (by decide +kernel) (by decide) phi1120 (by decide +kernel)
theorem cell1120 : Covered 1120 1121 := singleton (i := 1120) (by rw [show 2*1120 = 2240 by decide, phi2240]; decide +kernel)
theorem phi1121 : Nat.totient 1121 = 1044 := step (p := 19) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi2242 : Nat.totient 2242 = 1044 := step (p := 2) (m := 1121) (by decide +kernel) (by decide) phi1121 (by decide +kernel)
theorem cell1121 : Covered 1121 1122 := singleton (i := 1121) (by rw [show 2*1121 = 2242 by decide, phi2242]; decide +kernel)
theorem grid1120x1122 : Covered 1120 1122 := pair cell1120 cell1121
theorem phi2244 : Nat.totient 2244 = 640 := step (p := 2) (m := 1122) (by decide +kernel) (by decide) phi1122 (by decide +kernel)
theorem cell1122 : Covered 1122 1123 := singleton (i := 1122) (by rw [show 2*1122 = 2244 by decide, phi2244]; decide +kernel)
theorem phi1123 : Nat.totient 1123 = 1122 := step (p := 1123) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2246 : Nat.totient 2246 = 1122 := step (p := 2) (m := 1123) (by decide +kernel) (by decide) phi1123 (by decide +kernel)
theorem cell1123 : Covered 1123 1124 := singleton (i := 1123) (by rw [show 2*1123 = 2246 by decide, phi2246]; decide +kernel)
theorem grid1122x1124 : Covered 1122 1124 := pair cell1122 cell1123
theorem grid1120x1124 : Covered 1120 1124 := pair grid1120x1122 grid1122x1124
theorem phi2248 : Nat.totient 2248 = 1120 := step (p := 2) (m := 1124) (by decide +kernel) (by decide) phi1124 (by decide +kernel)
theorem cell1124 : Covered 1124 1125 := singleton (i := 1124) (by rw [show 2*1124 = 2248 by decide, phi2248]; decide +kernel)
theorem phi1125 : Nat.totient 1125 = 600 := step (p := 3) (m := 375) (by decide +kernel) (by decide) phi375 (by decide +kernel)
theorem phi2250 : Nat.totient 2250 = 600 := step (p := 2) (m := 1125) (by decide +kernel) (by decide) phi1125 (by decide +kernel)
theorem cell1125 : Covered 1125 1126 := singleton (i := 1125) (by rw [show 2*1125 = 2250 by decide, phi2250]; decide +kernel)
theorem grid1124x1126 : Covered 1124 1126 := pair cell1124 cell1125
theorem phi2252 : Nat.totient 2252 = 1124 := step (p := 2) (m := 1126) (by decide +kernel) (by decide) phi1126 (by decide +kernel)
theorem cell1126 : Covered 1126 1127 := singleton (i := 1126) (by rw [show 2*1126 = 2252 by decide, phi2252]; decide +kernel)
theorem phi1127 : Nat.totient 1127 = 924 := step (p := 7) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem phi2254 : Nat.totient 2254 = 924 := step (p := 2) (m := 1127) (by decide +kernel) (by decide) phi1127 (by decide +kernel)
theorem cell1127 : Covered 1127 1128 := singleton (i := 1127) (by rw [show 2*1127 = 2254 by decide, phi2254]; decide +kernel)
theorem phi2256 : Nat.totient 2256 = 736 := step (p := 2) (m := 1128) (by decide +kernel) (by decide) phi1128 (by decide +kernel)
theorem cell1128 : Covered 1128 1129 := singleton (i := 1128) (by rw [show 2*1128 = 2256 by decide, phi2256]; decide +kernel)
theorem grid1127x1129 : Covered 1127 1129 := pair cell1127 cell1128
theorem grid1126x1129 : Covered 1126 1129 := pair cell1126 grid1127x1129
theorem grid1124x1129 : Covered 1124 1129 := pair grid1124x1126 grid1126x1129
theorem grid1120x1129 : Covered 1120 1129 := pair grid1120x1124 grid1124x1129
theorem grid1111x1129 : Covered 1111 1129 := pair grid1111x1120 grid1120x1129
theorem grid1093x1129 : Covered 1093 1129 := pair grid1093x1111 grid1111x1129
theorem phi1129 : Nat.totient 1129 = 1128 := step (p := 1129) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2258 : Nat.totient 2258 = 1128 := step (p := 2) (m := 1129) (by decide +kernel) (by decide) phi1129 (by decide +kernel)
theorem cell1129 : Covered 1129 1130 := singleton (i := 1129) (by rw [show 2*1129 = 2258 by decide, phi2258]; decide +kernel)
theorem phi2260 : Nat.totient 2260 = 896 := step (p := 2) (m := 1130) (by decide +kernel) (by decide) phi1130 (by decide +kernel)
theorem cell1130 : Covered 1130 1131 := singleton (i := 1130) (by rw [show 2*1130 = 2260 by decide, phi2260]; decide +kernel)
theorem grid1129x1131 : Covered 1129 1131 := pair cell1129 cell1130
theorem phi1131 : Nat.totient 1131 = 672 := step (p := 3) (m := 377) (by decide +kernel) (by decide) phi377 (by decide +kernel)
theorem phi2262 : Nat.totient 2262 = 672 := step (p := 2) (m := 1131) (by decide +kernel) (by decide) phi1131 (by decide +kernel)
theorem cell1131 : Covered 1131 1132 := singleton (i := 1131) (by rw [show 2*1131 = 2262 by decide, phi2262]; decide +kernel)
theorem phi2264 : Nat.totient 2264 = 1128 := step (p := 2) (m := 1132) (by decide +kernel) (by decide) phi1132 (by decide +kernel)
theorem cell1132 : Covered 1132 1133 := singleton (i := 1132) (by rw [show 2*1132 = 2264 by decide, phi2264]; decide +kernel)
theorem grid1131x1133 : Covered 1131 1133 := pair cell1131 cell1132
theorem grid1129x1133 : Covered 1129 1133 := pair grid1129x1131 grid1131x1133
theorem phi1133 : Nat.totient 1133 = 1020 := step (p := 11) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi2266 : Nat.totient 2266 = 1020 := step (p := 2) (m := 1133) (by decide +kernel) (by decide) phi1133 (by decide +kernel)
theorem cell1133 : Covered 1133 1134 := singleton (i := 1133) (by rw [show 2*1133 = 2266 by decide, phi2266]; decide +kernel)
theorem phi2268 : Nat.totient 2268 = 648 := step (p := 2) (m := 1134) (by decide +kernel) (by decide) phi1134 (by decide +kernel)
theorem cell1134 : Covered 1134 1135 := singleton (i := 1134) (by rw [show 2*1134 = 2268 by decide, phi2268]; decide +kernel)
theorem grid1133x1135 : Covered 1133 1135 := pair cell1133 cell1134
theorem phi1135 : Nat.totient 1135 = 904 := step (p := 5) (m := 227) (by decide +kernel) (by decide) phi227 (by decide +kernel)
theorem phi2270 : Nat.totient 2270 = 904 := step (p := 2) (m := 1135) (by decide +kernel) (by decide) phi1135 (by decide +kernel)
theorem cell1135 : Covered 1135 1136 := singleton (i := 1135) (by rw [show 2*1135 = 2270 by decide, phi2270]; decide +kernel)
theorem phi2272 : Nat.totient 2272 = 1120 := step (p := 2) (m := 1136) (by decide +kernel) (by decide) phi1136 (by decide +kernel)
theorem cell1136 : Covered 1136 1137 := singleton (i := 1136) (by rw [show 2*1136 = 2272 by decide, phi2272]; decide +kernel)
theorem phi1137 : Nat.totient 1137 = 756 := step (p := 3) (m := 379) (by decide +kernel) (by decide) phi379 (by decide +kernel)
theorem phi2274 : Nat.totient 2274 = 756 := step (p := 2) (m := 1137) (by decide +kernel) (by decide) phi1137 (by decide +kernel)
theorem cell1137 : Covered 1137 1138 := singleton (i := 1137) (by rw [show 2*1137 = 2274 by decide, phi2274]; decide +kernel)
theorem grid1136x1138 : Covered 1136 1138 := pair cell1136 cell1137
theorem grid1135x1138 : Covered 1135 1138 := pair cell1135 grid1136x1138
theorem grid1133x1138 : Covered 1133 1138 := pair grid1133x1135 grid1135x1138
theorem grid1129x1138 : Covered 1129 1138 := pair grid1129x1133 grid1133x1138
theorem phi2276 : Nat.totient 2276 = 1136 := step (p := 2) (m := 1138) (by decide +kernel) (by decide) phi1138 (by decide +kernel)
theorem cell1138 : Covered 1138 1139 := singleton (i := 1138) (by rw [show 2*1138 = 2276 by decide, phi2276]; decide +kernel)
theorem phi1139 : Nat.totient 1139 = 1056 := step (p := 17) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi2278 : Nat.totient 2278 = 1056 := step (p := 2) (m := 1139) (by decide +kernel) (by decide) phi1139 (by decide +kernel)
theorem cell1139 : Covered 1139 1140 := singleton (i := 1139) (by rw [show 2*1139 = 2278 by decide, phi2278]; decide +kernel)
theorem grid1138x1140 : Covered 1138 1140 := pair cell1138 cell1139
theorem phi2280 : Nat.totient 2280 = 576 := step (p := 2) (m := 1140) (by decide +kernel) (by decide) phi1140 (by decide +kernel)
theorem cell1140 : Covered 1140 1141 := singleton (i := 1140) (by rw [show 2*1140 = 2280 by decide, phi2280]; decide +kernel)
theorem phi1141 : Nat.totient 1141 = 972 := step (p := 7) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi2282 : Nat.totient 2282 = 972 := step (p := 2) (m := 1141) (by decide +kernel) (by decide) phi1141 (by decide +kernel)
theorem cell1141 : Covered 1141 1142 := singleton (i := 1141) (by rw [show 2*1141 = 2282 by decide, phi2282]; decide +kernel)
theorem grid1140x1142 : Covered 1140 1142 := pair cell1140 cell1141
theorem grid1138x1142 : Covered 1138 1142 := pair grid1138x1140 grid1140x1142
theorem phi2284 : Nat.totient 2284 = 1140 := step (p := 2) (m := 1142) (by decide +kernel) (by decide) phi1142 (by decide +kernel)
theorem cell1142 : Covered 1142 1143 := singleton (i := 1142) (by rw [show 2*1142 = 2284 by decide, phi2284]; decide +kernel)
theorem phi1143 : Nat.totient 1143 = 756 := step (p := 3) (m := 381) (by decide +kernel) (by decide) phi381 (by decide +kernel)
theorem phi2286 : Nat.totient 2286 = 756 := step (p := 2) (m := 1143) (by decide +kernel) (by decide) phi1143 (by decide +kernel)
theorem cell1143 : Covered 1143 1144 := singleton (i := 1143) (by rw [show 2*1143 = 2286 by decide, phi2286]; decide +kernel)
theorem grid1142x1144 : Covered 1142 1144 := pair cell1142 cell1143
theorem phi2288 : Nat.totient 2288 = 960 := step (p := 2) (m := 1144) (by decide +kernel) (by decide) phi1144 (by decide +kernel)
theorem cell1144 : Covered 1144 1145 := singleton (i := 1144) (by rw [show 2*1144 = 2288 by decide, phi2288]; decide +kernel)
theorem phi1145 : Nat.totient 1145 = 912 := step (p := 5) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem phi2290 : Nat.totient 2290 = 912 := step (p := 2) (m := 1145) (by decide +kernel) (by decide) phi1145 (by decide +kernel)
theorem cell1145 : Covered 1145 1146 := singleton (i := 1145) (by rw [show 2*1145 = 2290 by decide, phi2290]; decide +kernel)
theorem phi2292 : Nat.totient 2292 = 760 := step (p := 2) (m := 1146) (by decide +kernel) (by decide) phi1146 (by decide +kernel)
theorem cell1146 : Covered 1146 1147 := singleton (i := 1146) (by rw [show 2*1146 = 2292 by decide, phi2292]; decide +kernel)
theorem grid1145x1147 : Covered 1145 1147 := pair cell1145 cell1146
theorem grid1144x1147 : Covered 1144 1147 := pair cell1144 grid1145x1147
theorem grid1142x1147 : Covered 1142 1147 := pair grid1142x1144 grid1144x1147
theorem grid1138x1147 : Covered 1138 1147 := pair grid1138x1142 grid1142x1147
theorem grid1129x1147 : Covered 1129 1147 := pair grid1129x1138 grid1138x1147
theorem phi1147 : Nat.totient 1147 = 1080 := step (p := 31) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi2294 : Nat.totient 2294 = 1080 := step (p := 2) (m := 1147) (by decide +kernel) (by decide) phi1147 (by decide +kernel)
theorem cell1147 : Covered 1147 1148 := singleton (i := 1147) (by rw [show 2*1147 = 2294 by decide, phi2294]; decide +kernel)
theorem phi2296 : Nat.totient 2296 = 960 := step (p := 2) (m := 1148) (by decide +kernel) (by decide) phi1148 (by decide +kernel)
theorem cell1148 : Covered 1148 1149 := singleton (i := 1148) (by rw [show 2*1148 = 2296 by decide, phi2296]; decide +kernel)
theorem grid1147x1149 : Covered 1147 1149 := pair cell1147 cell1148
theorem phi1149 : Nat.totient 1149 = 764 := step (p := 3) (m := 383) (by decide +kernel) (by decide) phi383 (by decide +kernel)
theorem phi2298 : Nat.totient 2298 = 764 := step (p := 2) (m := 1149) (by decide +kernel) (by decide) phi1149 (by decide +kernel)
theorem cell1149 : Covered 1149 1150 := singleton (i := 1149) (by rw [show 2*1149 = 2298 by decide, phi2298]; decide +kernel)
theorem phi2300 : Nat.totient 2300 = 880 := step (p := 2) (m := 1150) (by decide +kernel) (by decide) phi1150 (by decide +kernel)
theorem cell1150 : Covered 1150 1151 := singleton (i := 1150) (by rw [show 2*1150 = 2300 by decide, phi2300]; decide +kernel)
theorem grid1149x1151 : Covered 1149 1151 := pair cell1149 cell1150
theorem grid1147x1151 : Covered 1147 1151 := pair grid1147x1149 grid1149x1151
theorem phi1151 : Nat.totient 1151 = 1150 := step (p := 1151) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2302 : Nat.totient 2302 = 1150 := step (p := 2) (m := 1151) (by decide +kernel) (by decide) phi1151 (by decide +kernel)
theorem cell1151 : Covered 1151 1152 := singleton (i := 1151) (by rw [show 2*1151 = 2302 by decide, phi2302]; decide +kernel)
theorem phi2304 : Nat.totient 2304 = 768 := step (p := 2) (m := 1152) (by decide +kernel) (by decide) phi1152 (by decide +kernel)
theorem cell1152 : Covered 1152 1153 := singleton (i := 1152) (by rw [show 2*1152 = 2304 by decide, phi2304]; decide +kernel)
theorem grid1151x1153 : Covered 1151 1153 := pair cell1151 cell1152
theorem phi1153 : Nat.totient 1153 = 1152 := step (p := 1153) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2306 : Nat.totient 2306 = 1152 := step (p := 2) (m := 1153) (by decide +kernel) (by decide) phi1153 (by decide +kernel)
theorem cell1153 : Covered 1153 1154 := singleton (i := 1153) (by rw [show 2*1153 = 2306 by decide, phi2306]; decide +kernel)
theorem phi2308 : Nat.totient 2308 = 1152 := step (p := 2) (m := 1154) (by decide +kernel) (by decide) phi1154 (by decide +kernel)
theorem cell1154 : Covered 1154 1155 := singleton (i := 1154) (by rw [show 2*1154 = 2308 by decide, phi2308]; decide +kernel)
theorem phi1155 : Nat.totient 1155 = 480 := step (p := 3) (m := 385) (by decide +kernel) (by decide) phi385 (by decide +kernel)
theorem phi2310 : Nat.totient 2310 = 480 := step (p := 2) (m := 1155) (by decide +kernel) (by decide) phi1155 (by decide +kernel)
theorem cell1155 : Covered 1155 1156 := singleton (i := 1155) (by rw [show 2*1155 = 2310 by decide, phi2310]; decide +kernel)
theorem grid1154x1156 : Covered 1154 1156 := pair cell1154 cell1155
theorem grid1153x1156 : Covered 1153 1156 := pair cell1153 grid1154x1156
theorem grid1151x1156 : Covered 1151 1156 := pair grid1151x1153 grid1153x1156
theorem grid1147x1156 : Covered 1147 1156 := pair grid1147x1151 grid1151x1156
theorem phi2312 : Nat.totient 2312 = 1088 := step (p := 2) (m := 1156) (by decide +kernel) (by decide) phi1156 (by decide +kernel)
theorem cell1156 : Covered 1156 1157 := singleton (i := 1156) (by rw [show 2*1156 = 2312 by decide, phi2312]; decide +kernel)
theorem phi1157 : Nat.totient 1157 = 1056 := step (p := 13) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi2314 : Nat.totient 2314 = 1056 := step (p := 2) (m := 1157) (by decide +kernel) (by decide) phi1157 (by decide +kernel)
theorem cell1157 : Covered 1157 1158 := singleton (i := 1157) (by rw [show 2*1157 = 2314 by decide, phi2314]; decide +kernel)
theorem grid1156x1158 : Covered 1156 1158 := pair cell1156 cell1157
theorem phi2316 : Nat.totient 2316 = 768 := step (p := 2) (m := 1158) (by decide +kernel) (by decide) phi1158 (by decide +kernel)
theorem cell1158 : Covered 1158 1159 := singleton (i := 1158) (by rw [show 2*1158 = 2316 by decide, phi2316]; decide +kernel)
theorem phi1159 : Nat.totient 1159 = 1080 := step (p := 19) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi2318 : Nat.totient 2318 = 1080 := step (p := 2) (m := 1159) (by decide +kernel) (by decide) phi1159 (by decide +kernel)
theorem cell1159 : Covered 1159 1160 := singleton (i := 1159) (by rw [show 2*1159 = 2318 by decide, phi2318]; decide +kernel)
theorem phi2320 : Nat.totient 2320 = 896 := step (p := 2) (m := 1160) (by decide +kernel) (by decide) phi1160 (by decide +kernel)
theorem cell1160 : Covered 1160 1161 := singleton (i := 1160) (by rw [show 2*1160 = 2320 by decide, phi2320]; decide +kernel)
theorem grid1159x1161 : Covered 1159 1161 := pair cell1159 cell1160
theorem grid1158x1161 : Covered 1158 1161 := pair cell1158 grid1159x1161
theorem grid1156x1161 : Covered 1156 1161 := pair grid1156x1158 grid1158x1161
theorem phi1161 : Nat.totient 1161 = 756 := step (p := 3) (m := 387) (by decide +kernel) (by decide) phi387 (by decide +kernel)
theorem phi2322 : Nat.totient 2322 = 756 := step (p := 2) (m := 1161) (by decide +kernel) (by decide) phi1161 (by decide +kernel)
theorem cell1161 : Covered 1161 1162 := singleton (i := 1161) (by rw [show 2*1161 = 2322 by decide, phi2322]; decide +kernel)
theorem phi2324 : Nat.totient 2324 = 984 := step (p := 2) (m := 1162) (by decide +kernel) (by decide) phi1162 (by decide +kernel)
theorem cell1162 : Covered 1162 1163 := singleton (i := 1162) (by rw [show 2*1162 = 2324 by decide, phi2324]; decide +kernel)
theorem grid1161x1163 : Covered 1161 1163 := pair cell1161 cell1162
theorem phi1163 : Nat.totient 1163 = 1162 := step (p := 1163) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi2326 : Nat.totient 2326 = 1162 := step (p := 2) (m := 1163) (by decide +kernel) (by decide) phi1163 (by decide +kernel)
theorem cell1163 : Covered 1163 1164 := singleton (i := 1163) (by rw [show 2*1163 = 2326 by decide, phi2326]; decide +kernel)
theorem phi2328 : Nat.totient 2328 = 768 := step (p := 2) (m := 1164) (by decide +kernel) (by decide) phi1164 (by decide +kernel)
theorem cell1164 : Covered 1164 1165 := singleton (i := 1164) (by rw [show 2*1164 = 2328 by decide, phi2328]; decide +kernel)
theorem phi1165 : Nat.totient 1165 = 928 := step (p := 5) (m := 233) (by decide +kernel) (by decide) phi233 (by decide +kernel)
theorem phi2330 : Nat.totient 2330 = 928 := step (p := 2) (m := 1165) (by decide +kernel) (by decide) phi1165 (by decide +kernel)
theorem cell1165 : Covered 1165 1166 := singleton (i := 1165) (by rw [show 2*1165 = 2330 by decide, phi2330]; decide +kernel)
theorem grid1164x1166 : Covered 1164 1166 := pair cell1164 cell1165
theorem grid1163x1166 : Covered 1163 1166 := pair cell1163 grid1164x1166
theorem grid1161x1166 : Covered 1161 1166 := pair grid1161x1163 grid1163x1166
theorem grid1156x1166 : Covered 1156 1166 := pair grid1156x1161 grid1161x1166
theorem grid1147x1166 : Covered 1147 1166 := pair grid1147x1156 grid1156x1166
theorem grid1129x1166 : Covered 1129 1166 := pair grid1129x1147 grid1147x1166
theorem grid1093x1166 : Covered 1093 1166 := pair grid1093x1129 grid1129x1166
theorem grid1020x1166 : Covered 1020 1166 := pair grid1020x1093 grid1093x1166
theorem grid874x1166 : Covered 874 1166 := pair grid874x1020 grid1020x1166
theorem grid583x1166 : Covered 583 1166 := pair grid583x874 grid874x1166
theorem grid1x1166 : Covered 1 1166 := pair grid1x583 grid583x1166

end GoldbachEnergy.TailGrid
