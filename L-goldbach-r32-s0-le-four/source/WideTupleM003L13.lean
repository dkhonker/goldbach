import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM003L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3cc319f81c72e758bdb152f75f69d68b501cfdcbf8bcb62f8018de80a9b765af61abe2bebb3d7c654abfed1560c86a6ca852de15a24a8f439b26770b3cba61594a09727a31640b4cc6c35c88e71d07d7b205539bfc5797bdb8af20acd95f2f328b0c5eb596acb6254f85928c44a4f986699eac5090779d485e35da226b2098cad229835402c2b144806648a4ec8f6bfa1e11d82b9174565038746e00e3c6413dfec1778b805ceb
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((34007416834+2*8388608*105*j.val)+2*i) ∨ Two ((34007416834+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=34007416834) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM003L13
