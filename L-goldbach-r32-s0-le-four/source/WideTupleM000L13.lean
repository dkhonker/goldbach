import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM000L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 60 0xfe47dbf8435fe40097b90afece5ffd3114b9167f719c88dde4d7bac51370b1e6b29ddd52035a90eef2c0a864c69cba35416ff896d35a25a5527ad98ef5625cea3edf530f89a2b9014469ce826aa4f7a409cf09f17aaae2a02cc3dbd77d392adc18b58ea88b183f962a3f2b310f5649bea80bc74bee5c945de12584a9d85723a14ae70f72cdfd0619418e2fe6c459b5d8aedcf956ec4266d1a4908586a4600ba8a11615d629f3743de25825839
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((7583301634+2*8388608*105*j.val)+2*i) ∨ Two ((7583301634+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=7583301634) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM000L13
