import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.TupleRect15K4M000L02
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v8 := unpack 8388608 62 0x3dcdd57908deea72d3cc0c5f891eef0e13bdf40d7bd20ff6fe016d456cd9c9efa69c834a3e6e770e0cb612795748f0fa9b5f6f8fbba6bb752722e172ed8472bae5b6b5b79cea952e52665ca45ea53e7c3a2f335c492548791350e39fe142b4c18993801e40fd188de27fcbb2a2e7299e0c3dce55aec9a885194e1a909b5c3d0ac259bcc6732b6dc5280d8a42711411c82191d640f4106ddea0d684b1a49b4327dec5d597097ce40fb0a21da37033ec900fe95
theorem row8 (j : Fin 4) : ∀ i<8388608, Two ((4966055938+2*8388608*15*j.val)+2*i) ∨ Two ((4966055938+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4966055938) (W:=8388608) (d:=15) (K:=4) v8 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v9 := unpack 8388608 61 0x793845f030cbe02ebf462d1e8b4afcdc5319b798b2c21d636095c2cac573039eaff83d51ebea1fc8d32912a6504e4aabba93276125cc1a49b7bc7e5688f18111b9c9a1d2c14228fb71e2a6e1054dbeeaa3687b66cb4dcd755a99d641b29a2161947cc18d7567697293de35274bea08d5115591a1d5423cf6ea7881fce7d451c0e8f34ce72397d486d5840ad2be15959825b3144450f06360e0b297a158c542a42d04cc0d0879280fef4c1932d81cda9
theorem row9 (j : Fin 4) : ∀ i<8388608, Two ((4982833154+2*8388608*15*j.val)+2*i) ∨ Two ((4982833154+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4982833154) (W:=8388608) (d:=15) (K:=4) v9 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v10 := unpack 8388608 61 0x7f8dbbf74819ed4fabcf30ef8b207ed4ee1d7d5c79bf3e7290e5e43983b9066b6cedfe8117fce002d98659f1d9d25c0f9cb6459f6042d2ba34e545fada64fe54b11e2917d5495b418b6ad314c58611bdab2510e635770bc63ed6af36acdeda58e236b00b1d5ff2e27e08c4cdfd290b1391d6a5a25a8840c7b07cdcbcf006c9d8f153687525f3d10be6f1103abf1fab343c7f9c71a4789f3dd13a6d8245ad43538a83ee4f07d4b60f206c10c8b81bb42
theorem row10 (j : Fin 4) : ∀ i<8388608, Two ((4999610370+2*8388608*15*j.val)+2*i) ∨ Two ((4999610370+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4999610370) (W:=8388608) (d:=15) (K:=4) v10 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v11 := unpack 8388608 62 0x3fa3d77e1d9efbcda5da2f1fa8ed4f3d5e0e0fb9bba52df57654619410bf3409627f6ac43b5d53f5da877eb4dee6e967e051eaca9f87c9252f5648be9c90b498ab7790e0a8e04d3d3eb2fa7b905ae684f9c6dd63788fe6e4eb8cca7b170ac62ccfcd587754ae87d121c14a3579a40299879b4bcee4251d96e5372fde69ca08cb0ee99192b30f6d85ec098bb07f1718fb2bc262555fb4a9c7e9517f229bf0a50cf4498f661102351a57f6340a1c5afff06b49a
theorem row11 (j : Fin 4) : ∀ i<8388608, Two ((5016387586+2*8388608*15*j.val)+2*i) ∨ Two ((5016387586+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=5016387586) (W:=8388608) (d:=15) (K:=4) v11 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.TupleRect15K4M000L02
