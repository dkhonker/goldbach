import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S06
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v24 := unpack 8388608 58 0x3ea6897b9f86f56631e1fc33a7ef9749252e8d4c3c16eb77e8cb6a0339cf84a59d584f15aae62a5a5c33b93804c7af6c1fd8fa8ab13f895b99daab3e4d34af4a252c544a0267c7314cc58f7f8ac0f78ebde9dd9b943f06fddccdc7fa9b86fb369fdc69fd54d2e4c5948b12f713d5cf0feb817d16e0172ba1a0505ab6991eb9142b79f97ec31e9e063bdb8b89b59449bb1ff72037cbf8512a7084d04106e921e71bc2ed2c02c8fd
private theorem row24 : ∀ i<8388608, Two (4697620482+2*i) ∨ Two (4697620482+2*i-2) :=
  block_sound (A:=4697620482) (W:=8388608) v24 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v25 := unpack 8388608 58 0x3eadd2fd256ff6db49e5c91f880a36f201dd83c45ab14875582f6a9923d2a9459ef7c316b2d58991baf0a6b5b88d2a13644fef3d9fcf673ddc026b3894b207493fd4b0ac4a1e87b5bbf8ed769a28e7b7b9c1c55b40fe7681060ccf4c98fcbdb199e6501b24975d6d2159f9f423937f1766e8260acfb6942b2424a7ea4923648f31690c91b210d9e3ab6e873da68db1e31adc2420290833403844e9f0828320d0ea01499401b71e
private theorem row25 : ∀ i<8388608, Two (4714397698+2*i) ∨ Two (4714397698+2*i-2) :=
  block_sound (A:=4714397698) (W:=8388608) v25 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v26 := unpack 8388608 58 0x3f9e0efe76a6f39cefe02577af5e4704e8edf5c8fbaf5476c2e56d33b9d89b1795e56b1cc91e258fbbf458f767e9ebf2add75bb5a2c1f9422502804ee4f4fe79d186135943a56acec5e46881195b00e6a5f77433e79657c14b4f46659c727fb789786ca348cc52599777b3224975fbf80b1af09588142ad05e4fd850861cb1056b59efc183b46d86e0f78bf205178a0a2af2b25141c07c0110eb8331c8fc62b1a48530338a2561
private theorem row26 : ∀ i<8388608, Two (4731174914+2*i) ∨ Two (4731174914+2*i-2) :=
  block_sound (A:=4731174914) (W:=8388608) v26 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v27 := unpack 8388608 58 0x3f50187ca140f7ee09ed7f03d5695f8d135e9dd47c8df136097deb4724d5312b9dea6f34dbc66371ec875db8328d30021cdb420da8b80d4d97c696f6dd1dcd3a185153fd836584be456a1c86d4dd060f8a02bfcbe2fb47b3446eff6bddcdd937c40e6a214cc88bd584989ae880c5c344cb656f1592cb2ae73d514d06889e750335f9a266028bbd44fa4ac94642121c662163b233b7982c401055f5408583e0f1dbc1d76e80f091
private theorem row27 : ∀ i<8388608, Two (4747952130+2*i) ∨ Two (4747952130+2*i-2) :=
  block_sound (A:=4747952130) (W:=8388608) v27 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4697620480) : BinaryOrPrevious 4764729344 := by
  have p24 : BinaryOrPrevious 4714397696 := extend (A:=4697620482) (W:=8388608) (by decide) pre row24
  have p25 : BinaryOrPrevious 4731174912 := extend (A:=4714397698) (W:=8388608) (by decide) p24 row25
  have p26 : BinaryOrPrevious 4747952128 := extend (A:=4731174914) (W:=8388608) (by decide) p25 row26
  have p27 : BinaryOrPrevious 4764729344 := extend (A:=4747952130) (W:=8388608) (by decide) p26 row27
  exact p27
end R32S0Four.Dense.Dense23Panel0000S06
