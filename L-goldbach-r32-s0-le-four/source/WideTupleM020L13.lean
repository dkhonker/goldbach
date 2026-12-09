import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM020L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f8f36fd73e0f91f1df1512fe02befb9bc1765ea4e85d33cded677887e6efe7edc7b05accb473c25b664384cb1bfb8f753ed012259b441ac0edb4d5096482cec7f4cc8eb8171785622094942303a7bdc7cf71c09c91db389d8d6ca8ccd780bd7ea25aee79b4de3dc91fe851cd0822856b4120ce7a5c20eb3609bcecb336bf062b578b821d143b3020826e3cafa4742b18deb85199c442a5efc46f2d88b55a0c8ca212549c0ed3d803865
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((183744069634+2*8388608*105*j.val)+2*i) ∨ Two ((183744069634+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=183744069634) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM020L13
