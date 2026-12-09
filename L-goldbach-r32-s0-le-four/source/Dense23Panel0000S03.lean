import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S03
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v12 := unpack 8388608 60 0xfcad91f73b03e08c2f38664e1c60bb8a65f650ed6c7cf3d74687a61a73454dde7eda3c73fe98163eaf550d590cf3b19eb560317ab94a5d72234ad15d550764a8beed4d5834985b272e5d8256c67c936dc915cd50ef65e1bfb93b556772c8cee3ca89a9b18343b715b6426afa655418a0a7a7c64ed5b287f2d8ff0f21d8fd33a060c73a5e4d8f9716de1323f3a246eae8743ae8e4f4d16422a2c0aa45217c8868150c3b2c16fba01d3cd802807
private theorem row12 : ∀ i<8388608, Two (4496293890+2*i) ∨ Two (4496293890+2*i-2) :=
  block_sound (A:=4496293890) (W:=8388608) v12 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v13 := unpack 8388608 58 0x3d9fdc7ab7a0ec5c3fd433e7a5228723375e0f161b6660f47653e8e7b5ceb70b9bfc7f29acce37dbfc386a37d463ae8c9f5ccc1fb41d6b51c88aa15c653f69597833d16ba522aaedc3df3286e4410c96ce04d74401b747c54b2ec2205a9556b4859767ea20c8ab5d779232eae965b40d6b2ad7d5bf41ab44194f06049d3bd115ab2a24ad94276447b87ace3d2c1963442181023f2b087698f07e20d0eddb01cdde4367800465c1
private theorem row13 : ∀ i<8388608, Two (4513071106+2*i) ∨ Two (4513071106+2*i-2) :=
  block_sound (A:=4513071106) (W:=8388608) v13 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v14 := unpack 8388608 60 0xfff15dfdb497e9ebbfcfd5ef89339e38c4bb1171718c38dcdafba5aec724f6362c3e4c426eb81faa2c41ec55efcca38f0d462e3e8c08450e37a9981d92d9b464c3fec54377869c80ffc501fb54c3f17ee7987f2e30901ba8d1b6474668a44acba11195115afa7655e2c78b1f1415f11e2b39cd50ea6295a7592b1fd23e8f242586c7a5f40e6aef9c1a5737ecdc6d3f14c1fbd16b6f229143837bd9852be885f13e0906d00813c00ef2e002f7e
private theorem row14 : ∀ i<8388608, Two (4529848322+2*i) ∨ Two (4529848322+2*i-2) :=
  block_sound (A:=4529848322) (W:=8388608) v14 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v15 := unpack 8388608 57 0x7ff4f8ec04add3a5777f1fb66c26eca0373901bff0c0f260ea9dc1a4bf829176fca595e8623add5795aa81e9f7fb5036399c02d32f959a5d9dec67f6688549b064a15fab103ba8a571885ce05cddaf8be33d4a4678c50cbd1d9944d5add70e5b3fcaa694fd3efbfa72d804597708975490c99da135c34216887d6444b7da316f04f27c76c4f25b495f2a90ffb41e844c38310458f4389b91411236609cff80bc8100a2b3
private theorem row15 : ∀ i<8388608, Two (4546625538+2*i) ∨ Two (4546625538+2*i-2) :=
  block_sound (A:=4546625538) (W:=8388608) v15 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4496293888) : BinaryOrPrevious 4563402752 := by
  have p12 : BinaryOrPrevious 4513071104 := extend (A:=4496293890) (W:=8388608) (by decide) pre row12
  have p13 : BinaryOrPrevious 4529848320 := extend (A:=4513071106) (W:=8388608) (by decide) p12 row13
  have p14 : BinaryOrPrevious 4546625536 := extend (A:=4529848322) (W:=8388608) (by decide) p13 row14
  have p15 : BinaryOrPrevious 4563402752 := extend (A:=4546625538) (W:=8388608) (by decide) p14 row15
  exact p15
end R32S0Four.Dense.Dense23Panel0000S03
