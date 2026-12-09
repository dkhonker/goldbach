import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM008L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1fcb90fe06647b2f10f42927e5e3efaa68a750e08e7beb3c952cb82ca8eddf0ece3ccb8bff8f1311660ea5bb9724f671f6eb17d6d338269cb9b9359d2e683c249584c90143b1f812a3be144769a389e77efeb595faa783d7f6b7821d2e8c415d16dd399d4e6e24b8ca566d9077ab14dc460d590bc032177202ae6d9d587bb2aae0693e1ffa726c74a6a9e8eeca1092601f3609379194676018ccbac1569a02043743f80b81762a015ec8
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((78047608834+2*8388608*105*j.val)+2*i) ∨ Two ((78047608834+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=78047608834) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM008L13
