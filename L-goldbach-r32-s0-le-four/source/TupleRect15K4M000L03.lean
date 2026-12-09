import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.TupleRect15K4M000L03
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v12 := unpack 8388608 61 0x7fc20ffacafbe85bfbcc667f96b8cf0275fd5965f3b9c2e1fd46c29b9f6fcc8ad17405a20f6af3f135dee7ab2183531ab0a48b4f4330327c65d4f461698e835277eca43fe44830838f00271d21e63961147227e87656b0639edf2a75bc035767480ccd4f3188a02b02daa5fad12b1b7b55ab64a66f814b49f8946c411e978232aa2459d2482abb903c889de133378e0a6be748ce0279907f62c3a5a56dfe48542c907f1915f67c23601c36353866aca
theorem row12 (j : Fin 4) : ∀ i<8388608, Two ((5033164802+2*8388608*15*j.val)+2*i) ∨ Two ((5033164802+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=5033164802) (W:=8388608) (d:=15) (K:=4) v12 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v13 := unpack 8388608 62 0x3f56cb78d012e1ccf5b5f417632186acffad509a5a9f6874df84694b0ed27afda114873960ee427f4c7b6998e9fcb1640fde35c2b30dbf59c6d29d0f752eefb9bd71120797221a21bde2727461e6e424f9aeb78b54f6d64b0dcc779b183fd62ec2ca4ccd30992be51c1c9a205d742f074819dad009089da51e39908c6aec8cc8bd917b62125eb743199705666e0a8b3f1098e02018483c834877a1d0edbea1d31c83398305169508aeec112e8c140bd0098d1
theorem row13 (j : Fin 4) : ∀ i<8388608, Two ((5049942018+2*8388608*15*j.val)+2*i) ∨ Two ((5049942018+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=5049942018) (W:=8388608) (d:=15) (K:=4) v13 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v14 := unpack 8388608 62 0x3fe307795873e9e303d0e0e76c2b76905b3cd79cd8e62b71240ee22dd3c05c7980889efc51d5f86f3beb7e174a8cee2450db5e2fb4a099567452a56e5d2647da1b9b7362882540f8c9dd24927ae3241eb22b0b0423b7c843e2efd85a1fa0813e93477ce02cf78a01e525b35cb5d642a80c28705744efa9d76e51192c97438d1de50a2cea04484d0879d68e414f1bbc5c3629304a8734866e98fd5881e98943b5068728e98df0121afa2026464c484488414c6
theorem row14 (j : Fin 4) : ∀ i<8388608, Two ((5066719234+2*8388608*15*j.val)+2*i) ∨ Two ((5066719234+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=5066719234) (W:=8388608) (d:=15) (K:=4) v14 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.TupleRect15K4M000L03
