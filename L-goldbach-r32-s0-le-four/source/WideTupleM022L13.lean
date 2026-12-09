import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM022L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3f7e76fdb9e3fadcf5f4f187e520af9bccfeaa627cf26eb8c1576ef2efd98bc1ad415359719e6aec1c004097dc28af6e855bde9fad9d7b4f7cfe8ee56ce27458830ef0eec1e19a6741ed117608d4e3f9ad82aa6ad6ad85578b8a93129255b32046613f4d2872c684db7471ab3752b801a569ff49f85c93b6c42419d046837c8ab71900cc01b7fdc3403545fac30b5fa413de221ac14831153852f1708ef8c0f78f01a31201f5c3
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((201360146434+2*8388608*105*j.val)+2*i) ∨ Two ((201360146434+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=201360146434) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM022L13
