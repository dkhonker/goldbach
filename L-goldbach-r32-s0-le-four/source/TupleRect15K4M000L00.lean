import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.TupleRect15K4M000L00
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v0 := unpack 8388608 61 0x7f66b8fe4da9f48353dd58afb8cbede5275b44c8b66335e9d803d026b58d4f93169575f02d9a88a234854ee8cac851306e9f89ef358852651f8cbaa759716c523359e3160444990787bbd5085ec9fb51bbd95ed69b6accc06ed8890e30ffa7617b44bf28f178ab8291d6d51e3709f730511c8b2113433f72ba7e7a34d11871798232dd2285a26b8b1b1e92910a22e3ea45b768830281052541de2b8353154387fd06a13c0a9b640b9c2414cad020aa5
theorem row0 (j : Fin 4) : ∀ i<8388608, Two ((4831838210+2*8388608*15*j.val)+2*i) ∨ Two ((4831838210+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4831838210) (W:=8388608) (d:=15) (K:=4) v0 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v1 := unpack 8388608 61 0x7ca66ef66275e5bb73b455c7368addf49eba4d57303d8eded609bd7dc170bc32cf1715922c8ac71c5508fb6890cd511fd6a0d273397a5a714064b0f73930f2cfa7049f2f98bd1a6d798c80ede681d1f0fb9970a7279f6df05e9b77f1b541a565029ac741458e571b0bc3e5f0d02b18c3158f49aa681852abaea3d72d3c997a74f6749282a90314ce83ae1ce0ce328dae620c20c34e297dad82e58024b73ac7e5078d9d03097fae0e96541a0c6028f91
theorem row1 (j : Fin 4) : ∀ i<8388608, Two ((4848615426+2*8388608*15*j.val)+2*i) ∨ Two ((4848615426+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4848615426) (W:=8388608) (d:=15) (K:=4) v1 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v2 := unpack 8388608 61 0x765edae55dcfc7e3938f136f12bbedd0229ad138752ebf66dd2ec852e781fdb2f87525d59d3b73cc7649616ae527d47e549fc76331d6325639cca919692e3d12240f240321c7fc6e8d8fa91136a205fa8c0ac8b7d2604e95d81c8f7cb90d876b2674ca84098f798310c9b601424bfa6e5513d128de9f50ff6c900b2cf52099e41d737d8466a6950cbf9f1821992c3b20567d38ac71f1151f71e6ab62800c8359a505f995054ea009817c12f7b81334e
theorem row2 (j : Fin 4) : ∀ i<8388608, Two ((4865392642+2*8388608*15*j.val)+2*i) ∨ Two ((4865392642+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4865392642) (W:=8388608) (d:=15) (K:=4) v2 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v3 := unpack 8388608 62 0x3d7002fa6ff4f43e71e4ea8fc05bf770492ed5c1dd49aaf99c636aa79cd5281fa950b35139ae923bad0bd61a16173410d6677ad8bab17d7517d6e03ff598fa1af5a135cb6eaaae1b50f64ba17abb3fa0c25ecb74b57e09492b311423e08969bfe29a7eae06f189b1e20883b8739752988e3a5c185a5caa672f4cc4a498ad712b7d7a4beec48782a8c6814f8c1a1a8dac2fdf4e58d460ab77e913a63128ed81ca18c374a70577820650740b0fe40fdab81cc44
theorem row3 (j : Fin 4) : ∀ i<8388608, Two ((4882169858+2*8388608*15*j.val)+2*i) ∨ Two ((4882169858+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4882169858) (W:=8388608) (d:=15) (K:=4) v3 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.TupleRect15K4M000L00
