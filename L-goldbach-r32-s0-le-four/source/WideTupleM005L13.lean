import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM005L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 60 0xf905e3c553fb6c372e8d898cd52c790a38316992e16af4be952d71b56ae2a5fd66dc7a328834533a684d16ce84229c5413234f564107ac6ee0b8aca7b116722189ca42a257828b6d02b9d5f8f6abeaf55795260ec19e5ced6eb904726cb85cce194188e39b05626596558b1b2155710da88caf4dd24c9811d51c158a3826343b1a06ea0dcd9fe61b3b762b4436563a709741691583d1e4b143c7308597a707d6e005f2d405c3a00774900b0fb
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((51623493634+2*8388608*105*j.val)+2*i) ∨ Two ((51623493634+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=51623493634) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM005L13
