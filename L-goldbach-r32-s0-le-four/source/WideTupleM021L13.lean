import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.WideTupleM021L13
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
private def v104 := unpack 8388608 59 0x1f75f0bdae8974bc9ee6c9e3ccfbf3721eaecdbb1d76acda84b574b8436050a3be1c376921e2cb87fd87983adf91d51b1da9a67b52d610a28d5729db3e4d61bc8d84f8aaa65109b322111441cfd781ae0f010742002f13dbe50735ac8dd1e09af00bb4e3a364320cbdd63970371adee0e5172a4a2c439393f724496c40f2867fa86cf83929d3988399fae65d8449d1a790fb641ef8b435014c5754b08e2f6108bcc1d24582e31a80cc4c
theorem row104 (j : Fin 5) : ∀ i<8388608, Two ((192552108034+2*8388608*105*j.val)+2*i) ∨ Two ((192552108034+2*8388608*105*j.val)+2*i-2) :=
  common_shift_packet (A:=192552108034) (W:=8388608) (d:=105) (K:=5) v104 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.WideTupleM021L13
