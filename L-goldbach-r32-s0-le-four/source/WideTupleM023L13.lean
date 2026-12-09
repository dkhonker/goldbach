import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM023L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 58 0x3ebe8afbba69e56815c710938229feed8a4dcfdcbaf749b5c4abe94cabcef03189eb770b140e09043b875576f8372a510053f3109f0a4b39e1f270f9f4c0542973cd12d7bd64930f4623c4850c8703cf3202b49bf289c7d26faf1bea1e01b53ba1a276d79ceafed1ce412b530dd654212c0019d30c4ea5d8124ad99e8bc189109b09f5d4e26ee0c47eb308f67b0e1ae01ac95a342a6058bdf8a16cb047f760862c005779803c70
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((210168184834+2*8388608*105*j.val)+2*i) ∨ Two ((210168184834+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=210168184834) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM023L13
