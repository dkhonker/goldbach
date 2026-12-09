import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S04
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v16 := unpack 8388608 58 0x3e0146fb32b8f65f49d618ebaae0d71e9dddbfcb7b556ff63442ea0783cfa7839f40f73e3c1625e82c253ef80bd02e8aa4dcdbe6b14e2d4ef506966315094d39dcc23257a1626171c2ab78852c3307d991eb15abbcaab742d66e21d59a8f9eb4077a671838b15ebd5808caad59d4b570693c6d92632d21541241d714754b7ce39d19a1cfd2c3e2251b2cc8b4b410ac10209fea39bff856d2e8989790b977a13d02c276c7833d26
private theorem row16 : ∀ i<8388608, Two (4563402754+2*i) ∨ Two (4563402754+2*i-2) :=
  block_sound (A:=4563402754) (W:=8388608) v16 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v17 := unpack 8388608 60 0xfeeaf9fa3163eb7d979bae3ec422fd52197a85f3f37d8fe0a9a7bf53a3783426e2efed001359e93272d5b265a6d5ca832b8e0ae6d575bda0581b203136220a2c407cd50145a8c5b14241aa26ceac4b92888fc96f163f9c322e37745667e4d2c809316fcc62d8f7c58b700af41d94ca41a959404c8dd89634dd1746221a9ad402bc27d0dbcf75409e1da83bf196771e54d40c9962a852bebac554c4ca1dfd8f29ac1e274832b4281c09f8210b3
private theorem row17 : ∀ i<8388608, Two (4580179970+2*i) ∨ Two (4580179970+2*i-2) :=
  block_sound (A:=4580179970) (W:=8388608) v17 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v18 := unpack 8388608 59 0x1fee69bfaab77d3e24f1ae1fe2ae779039169a13bcf199599d8ff2b7b4e46d17c592cd85d0eb04526600676b9f40b656412c9c8a58b976b132db5ded7eaf350d1ab4aa1de2b41241681636cd9efc9970053140de572d4c7d4168f7cb71bc4aa12189be7bb174917cde1791a17a03110fc621eb6acf02550bfc269cf9435da2837f2cfdc619e658d30fd30507c88819c68db70f18ead02f86885df7a0b1f1c1586f21679241b2678160ea
private theorem row18 : ∀ i<8388608, Two (4596957186+2*i) ∨ Two (4596957186+2*i-2) :=
  block_sound (A:=4596957186) (W:=8388608) v18 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v19 := unpack 8388608 59 0x1ffef43f6a57f8de9cf04477c1c4a365af36813e8cd43839a29833237ce44c34c194b979eff2ed86b5a6c1eb312435d35ceb7aead67039ac7dc353089a94b53d1d6ffa104573b7ad6584f6ca9a918e177517590a2415bc3a3b080a25af8d8e96da632b797056efaca9e7ed4d89928ca6b4cfaca900ac91c1351faa4938c9f65b4554910b611280921d6623fe53c682a60b68ba12e35a1c9458384ac86b82d0b56281250ac1938602a237
private theorem row19 : ∀ i<8388608, Two (4613734402+2*i) ∨ Two (4613734402+2*i-2) :=
  block_sound (A:=4613734402) (W:=8388608) v19 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4563402752) : BinaryOrPrevious 4630511616 := by
  have p16 : BinaryOrPrevious 4580179968 := extend (A:=4563402754) (W:=8388608) (by decide) pre row16
  have p17 : BinaryOrPrevious 4596957184 := extend (A:=4580179970) (W:=8388608) (by decide) p16 row17
  have p18 : BinaryOrPrevious 4613734400 := extend (A:=4596957186) (W:=8388608) (by decide) p17 row18
  have p19 : BinaryOrPrevious 4630511616 := extend (A:=4613734402) (W:=8388608) (by decide) p18 row19
  exact p19
end R32S0Four.Dense.Dense23Panel0000S04
