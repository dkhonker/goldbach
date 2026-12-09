import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S02
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v8 := unpack 8388608 60 0xfedecff596dbe1cf37623bde6fe21c0b9637feca6eb42bce18239be92b3446ce0e3d6bf0fed73cfb6d4b2259eeb4ab6eb34cc45e6255bcafc9f95525929b3c2450024782508d0d63092d2dfe3cd3e89ec79112af07fddd0ef3b847eb6e7490bff271795932db6d053e0d4a69e394c1f8a810974885748e72410c6ec1ebf96397ba66fa724c19da1630292b85a056eb60ac9078fa26f1d543e326a304700588914a0dea181b1a3434694856a6f
private theorem row8 : ∀ i<8388608, Two (4429185026+2*i) ∨ Two (4429185026+2*i-2) :=
  block_sound (A:=4429185026) (W:=8388608) v8 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v9 := unpack 8388608 59 0x1f97033e9edcfcb701f8c7abee7d27b5448f09711d16a759a32431624ee28d38be8f1772789edbde2568c37a7f8d14bab7291927d0404c9e49f33c335a72b04cce6f296227721446633f74450115846f5f066ba1f80fd3df954771fa6d09ce57d267abbf014dbd0295283519bc2a2f83e456dea86b13cdfeb99982ec3193c4577b70963a01240c7243c144137106cecd8cf9dc154c7c26d9b84ab1308be2e10dbde1ea4f0360290696ac
private theorem row9 : ∀ i<8388608, Two (4445962242+2*i) ∨ Two (4445962242+2*i-2) :=
  block_sound (A:=4445962242) (W:=8388608) v9 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v10 := unpack 8388608 57 0x7da7c8f02125d7c62b52af4e9c333cfe1eb9d686324aa1e3c952c7427785d522f445dddad50b4867d5e074aa2771540859a5b78146122283f145050bd9f80dd2fe68e5f293cbbb9f91d7cf0fe7e212b27c007897c4d02f13385db3cbb6d9576c11e4ccb4a199174acd5d955c7d2a2f9ad24782233194447de288f69903f8c182f012e12625923849164c0ec4f719516e2a599839d7886e28c0c76d41157d41e738002d1f
private theorem row10 : ∀ i<8388608, Two (4462739458+2*i) ∨ Two (4462739458+2*i-2) :=
  block_sound (A:=4462739458) (W:=8388608) v10 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v11 := unpack 8388608 58 0x3d80d0726e9ce31503c2340b7e898ec8447d841c3add1df54f00650d80c9a57f7c7a6ae9d59d95910ad189958d63ea94b44f56c29928c32c944e54bf846e72b872f270463ba0710b40d35a7e491af2a769e4376b744d4695f34d1d0499e1032d58045656baaa3f0d4e78b29c5dd4ccb22842688f6bf41a81eb339144504dd49e7da91a7322082643662245b3a7091e500eadf81a14a42a83f84f25a07f1160a55c4144d6806ebb
private theorem row11 : ∀ i<8388608, Two (4479516674+2*i) ∨ Two (4479516674+2*i-2) :=
  block_sound (A:=4479516674) (W:=8388608) v11 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4429185024) : BinaryOrPrevious 4496293888 := by
  have p8 : BinaryOrPrevious 4445962240 := extend (A:=4429185026) (W:=8388608) (by decide) pre row8
  have p9 : BinaryOrPrevious 4462739456 := extend (A:=4445962242) (W:=8388608) (by decide) p8 row9
  have p10 : BinaryOrPrevious 4479516672 := extend (A:=4462739458) (W:=8388608) (by decide) p9 row10
  have p11 : BinaryOrPrevious 4496293888 := extend (A:=4479516674) (W:=8388608) (by decide) p10 row11
  exact p11
end R32S0Four.Dense.Dense23Panel0000S02
