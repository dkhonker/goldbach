import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM010L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3e440efb867af2b80dd69adf9ce3ef1000ddffd55bd031753976695b9cc73ef982ae8af7e8edc4b11b73dcf63e63e97522d146699411f11b6baa2fa6dc5c4b187921d035841ce4c6b799db6dfdc4dbb299b672033f5b863aa18c48d5d76e1dae80755be71cb72e79603e4a8c18650d0968abdacfd3f41d3f19346f7066a734b14611462092154203b2d28691ac0c828018dc6a2fea5c535188900f00fb9301d18082eb0f02b506
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((95663685634+2*8388608*105*j.val)+2*i) ∨ Two ((95663685634+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=95663685634) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM010L13
