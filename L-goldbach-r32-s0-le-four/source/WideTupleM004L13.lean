import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM004L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3db6cb773db4e9fb6bd14e6392c7071c518daafd39d1037162ef60be87bcc803702d46d8137dad85db2935f4e67be8e36cd15d85a2b665355f0651065ca17e18579d8fe0b75ed0853c7cc876adf8ebac5db9a65b6f0126b28a2bfba957020b2c28915620649b64052f942a4067c477cae87e59d0229c203baa3e575e6f8d24bbd24174c1b2b52ee4cee98971300ec6701794ae2f0ce053fb806da0709ad5205de9409a6f8075a9
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((42815455234+2*8388608*105*j.val)+2*i) ∨ Two ((42815455234+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=42815455234) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM004L13
