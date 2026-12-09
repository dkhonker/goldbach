import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM013L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f5e96be76fc76cc69eb5ce7ca56b786c3d6deda1d6b8979a047f22a1fe35956c05a077890eecd430d140e69a91b32ba4c25537a4093157ec7e0ddfd85bb8b3362d8a6ba38cce8d21766252cac1358be7eaa09515180aaa27d8513bca9e97793cc9e2770ea4c83a896dbdd2d96a24efa943d2ac7da66cf0eea1d0faf39b71e5e1a58baff514b23d2855f04eba049cd1c0f57d51e7d1c3b9ae8750018c4c0c0a4acc0f054c1ae8a81c897
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((122087800834+2*8388608*105*j.val)+2*i) ∨ Two ((122087800834+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=122087800834) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM013L13
