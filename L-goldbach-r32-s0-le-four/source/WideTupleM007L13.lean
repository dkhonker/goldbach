import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM007L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f48bb7cb031f8f4adf0738dce91339429f716d9dddbf71bb3b276ed746c3d39d3fa91a04a273864363c8d4c5946d6e1092957e8d11ac8a08f9d3857067037d4de90e9298e32345963f520bdeddb78d40adfb355bda7cb4124d5c0138b5d83146ae7244183474c508094f0fe8e21c62c137ecc66ef530d07dc18009c29de004f58bc8f1a0913d271f306e32e164657d20b52d912b6001c43bc1ecab03967b06a8540d3e240d0fe819cda
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((69239570434+2*8388608*105*j.val)+2*i) ∨ Two ((69239570434+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=69239570434) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM007L13
