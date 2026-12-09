import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S01
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v4 := unpack 8388608 60 0xfd7cd7ee293bc6b1b76b1a8e99a8bc6d3d779c4468804dcbfd798b7a870c613df43f6b0a05556f222a97e354d0fb9fd8e53a960a6b2d5ccc1748fef811283ba21541c3dedb86ca07076dba0c6afbf0f3d7dfa5adf767dbe1fc37bbbf615702b34b21542ce2a7d884c4604924ac11c02ea07c2d40648a7a523ce6f4199097e319f1c5d315cb023715ca8f17fb1a2aea6c4e83189944e12448423a8a4365ae06abde086cd80cb23c0638000498a
private theorem row4 : ∀ i<8388608, Two (4362076162+2*i) ∨ Two (4362076162+2*i-2) :=
  block_sound (A:=4362076162) (W:=8388608) v4 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v5 := unpack 8388608 58 0x3f00287b5348edd571d9e9cba206073846de41553c6eec371094695201d26931a45b174060f67d37ccf10739263030b31d5cbbcfb65a036734b2ba4cf532e80a1ff83425e4e6cc4dc67b918c16cb15b1b9faf6bbe47887944b8e1e6f5bd2a6b5fe7c689554c3cc8577dabae80214c2f4c95cab528c15a34e4241fcd46edef0db5141a843a300cca5b7e68b629515e23824f1d2454f4c705b284d58b07e37c064c2c028b8801ecb
private theorem row5 : ∀ i<8388608, Two (4378853378+2*i) ∨ Two (4378853378+2*i-2) :=
  block_sound (A:=4378853378) (W:=8388608) v5 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v6 := unpack 8388608 58 0x3cfbff791384e2061dc0751366e78eb8e71d12c0593a17f1dc0ae18124bcbc357108e2c49925414ed98c32124efde3b1d9c4ad0f87cb54fe3559f3c843da47f781832eeb4a9bd19b33e1bf624452c26d8d4516ca8957d4b4c04946701283a424a3fd49436c92026504d891fcb473f130c734914d223519c190333b806531a0beaeb92ff9e1f634834adb05b7cb0b5bbb15c6bc28a594311d685372e096a120f597816c33021dae
private theorem row6 : ∀ i<8388608, Two (4395630594+2*i) ∨ Two (4395630594+2*i-2) :=
  block_sound (A:=4395630594) (W:=8388608) v6 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v7 := unpack 8388608 57 0x7f5c9cf02b17dc3e8fb3901750b4fe9b34dc108636459cebf64dc76f2f8b9ce3089875fa811bd9d8768f4fad090fd4064ea0616b37f7566551d49d7758e4e771a6c2a1ddc33fce497f2aa4f4cab1e4f203a8caf6b044ecc94f9988782fd1ef5de624b7e8f9617baa6e11d4a8e267fba14eceeb19459531c42e6234dcbe7be166b0024cb463520006092e8bf7270d318e1a38d82bf958533980780f80e82a80ebe30189c0
private theorem row7 : ∀ i<8388608, Two (4412407810+2*i) ∨ Two (4412407810+2*i-2) :=
  block_sound (A:=4412407810) (W:=8388608) v7 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4362076160) : BinaryOrPrevious 4429185024 := by
  have p4 : BinaryOrPrevious 4378853376 := extend (A:=4362076162) (W:=8388608) (by decide) pre row4
  have p5 : BinaryOrPrevious 4395630592 := extend (A:=4378853378) (W:=8388608) (by decide) p4 row5
  have p6 : BinaryOrPrevious 4412407808 := extend (A:=4395630594) (W:=8388608) (by decide) p5 row6
  have p7 : BinaryOrPrevious 4429185024 := extend (A:=4412407810) (W:=8388608) (by decide) p6 row7
  exact p7
end R32S0Four.Dense.Dense23Panel0000S01
