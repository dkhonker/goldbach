import TupleSharedCover
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.TupleRect15K4M000L01
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v4 := unpack 8388608 61 0x7fa936fed9f3f1df4fc62b774a215e86e47c218bb6dc04ebf74dd4eb899ba30f352cae490b1ba48a16cdde2c0d6d548749a18d6f37a5b663229ca9fdd94c3c122047e3ffe647964e87c4850bfb09fc910be0a32773e22e45bddbcdbd347d345ea4c8bb8eb562dd0ab5ce656a692a0699535adca6779f4cba3a95f165287d622285c43bc7c82fcccff39b17aa342d36044c75fc9661a12342524038043991c70fda8c4d5c17b1c02c197c54c4e88c584
theorem row4 (j : Fin 4) : ∀ i<8388608, Two ((4898947074+2*8388608*15*j.val)+2*i) ∨ Two ((4898947074+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4898947074) (W:=8388608) (d:=15) (K:=4) v4 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v5 := unpack 8388608 61 0x7fc5e2fdf755eb7b13cc3f9797269eceb45d26d0b8aeff712ef9df0ca1b73c0b5a43168698fd0b0c996efaf26817e4b946c88c8786f8dee502c5c41e9b8809f6e3cc6b8e6a566908a6632f43b4727b5564e3dcc9797a92582322b850c4c04d886fb90cb6121602041d1db7ec456f1f8b9a5c0bae606e5ca0bab1cad94f1812512963fdbcc6745f0cabab984b542ef8b45354948c4af8de249193b983013745057289b85112e5fe0c518411cac00c846
theorem row5 (j : Fin 4) : ∀ i<8388608, Two ((4915724290+2*8388608*15*j.val)+2*i) ∨ Two ((4915724290+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4915724290) (W:=8388608) (d:=15) (K:=4) v5 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v6 := unpack 8388608 61 0x7eab4af6acfde6a343ac49ff52583e98d83be71bf7ca026b2796d4f09ba6262341f44e4f7bdc78e2f89be72f9a4b5dcf23bae447731cbecd1995809a4af89cd5c8e6699a82c87c3790c41920242e2736fc4325986cbd50901960cbf5414dcd804b08e2d311c4db5b30e91620f94c2629965bb1a81c9d3acdb6743b80de11e9998ad30ef805a3428ab31e15255929129e5010d89d2d993216d25fb8a46880c6931f0c1eda143fca244af42698a843a82
theorem row6 (j : Fin 4) : ∀ i<8388608, Two ((4932501506+2*8388608*15*j.val)+2*i) ∨ Two ((4932501506+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4932501506) (W:=8388608) (d:=15) (K:=4) v6 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
private def v7 := unpack 8388608 61 0x7e3fc7fbd1e5d46d6f7c3fc6dd2a2d611ed9d1413149b2e013d6bf66697cefe6f7641dd425bb8a5d96e344edb0e75b323aa9ec3551635a91ec6d209b19f0dd13000e649d1f48518987f1190fbafe0884140f8e38092aefaefe9f553f3e8738708d64e0624185bae2e83a758b428b03b0d55e3627202639c2966cb000d66c71847922e39705130bc8a13a8cfe8419f73c2d6ab84897908fe5e101e401b1ea02f36a85d9e007315a0cf5fc153fa004991
theorem row7 (j : Fin 4) : ∀ i<8388608, Two ((4949278722+2*8388608*15*j.val)+2*i) ∨ Two ((4949278722+2*8388608*15*j.val)+2*i-2) :=
  common_shift_packet (A:=4949278722) (W:=8388608) (d:=15) (K:=4) v7 DenseShared23.sound TopRadical.sound (by decide +kernel) (by decide +kernel) j
end R32S0Four.Dense.TupleRect15K4M000L01
