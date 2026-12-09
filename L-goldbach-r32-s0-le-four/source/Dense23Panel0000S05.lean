import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S05
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v20 := unpack 8388608 60 0xf81725de2803a0dd9715689e2776bc095577834b6c43c7d5060d99f9a32ad70e40aa3c4f4598252dafbaa15df25bbb243975daeed34fdd5abe2a7e9554b21a28c76b50f2959837a12e45e6578d14acab99348b923264a419ebc73dc889b56af83d6debd8a3b77a47553b8df8de9be5beb679f15f85fabe78056d6e22c6f1854b458a8a74d50869a74c174afcf892b20cf435196e7b32a51f03d226c5c1fd8af69d151e6c24faa03e3c203f4eb
private theorem row20 : ∀ i<8388608, Two (4630511618+2*i) ∨ Two (4630511618+2*i-2) :=
  block_sound (A:=4630511618) (W:=8388608) v20 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v21 := unpack 8388608 57 0x7b1a4df4a9b5e7c133c4263f76d47e752ebc6d65f85559709154d6dd03936e0b02e46d8e4eba1b15d32ae4e58fa34360f6847d5cf53cf9e6bfcbb9b61769c5eecdf2dd25ec380f126ddcf6d36715a175432ded4658c54c6100d8bd24ac4a434b10e4957dc119cda219b8f3ea1e8708608d73771838742e649e57bad4a28fc92bbaf24123244976880ac88e1e14160b5c282cdc42dd187edd30e6e5e1c852c2ab780103b2
private theorem row21 : ∀ i<8388608, Two (4647288834+2*i) ∨ Two (4647288834+2*i-2) :=
  block_sound (A:=4647288834) (W:=8388608) v21 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v22 := unpack 8388608 59 0x1f89ae7e8512f9c2fceab16dcd203f99189ec6a44d777adadddaf5209568f236d0f7379af80316d6de16e57c1afc58135aafcdd75f665cbd30997a47f6e9bb75c5cb7b05267570b0e88fd84f98049ce8b7374296593d7c93c568a1609109b6e1016141fb3882f15ee48c95c4b18b3eda665a3a4c509a18572d2e84685650faa0b5ed321c9a41b5e47b0888a3880fef769b54e5324d7a62c2e0c08ca98065225c9103d0df82aaba8350a4
private theorem row22 : ∀ i<8388608, Two (4664066050+2*i) ∨ Two (4664066050+2*i-2) :=
  block_sound (A:=4664066050) (W:=8388608) v22 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v23 := unpack 8388608 59 0x1fe0863f7ef7fde272fac1e9f0aea3cb6bb757326eae431c62f2763d6968e131d19dd39f0b3b3c1bae63b36cc3ff5932112d901b57c572ae68c348eb7a5de3349862c916f191e99463307dc3748c85c54d041fe2039e9bfb9187c22b2f65025d289d3a50e071f952e1ccb1a8bb534143363e74cc6de198be592fc17b56d3dcad180d54c83249e244779905b0e847446a8e66ea198c8e2bced83fe9686eee906862e0b7b60163d70147d8
private theorem row23 : ∀ i<8388608, Two (4680843266+2*i) ∨ Two (4680843266+2*i-2) :=
  block_sound (A:=4680843266) (W:=8388608) v23 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4630511616) : BinaryOrPrevious 4697620480 := by
  have p20 : BinaryOrPrevious 4647288832 := extend (A:=4630511618) (W:=8388608) (by decide) pre row20
  have p21 : BinaryOrPrevious 4664066048 := extend (A:=4647288834) (W:=8388608) (by decide) p20 row21
  have p22 : BinaryOrPrevious 4680843264 := extend (A:=4664066050) (W:=8388608) (by decide) p21 row22
  have p23 : BinaryOrPrevious 4697620480 := extend (A:=4680843266) (W:=8388608) (by decide) p22 row23
  exact p23
end R32S0Four.Dense.Dense23Panel0000S05
