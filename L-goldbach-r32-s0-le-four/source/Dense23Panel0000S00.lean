import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S00
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v0 := unpack 8388608 59 0x1fb614be69a8fc6db3f332d9c42a4b63a7f689102ca6f838cc3fb0709c5f4d72be6b2179b002eae665a74b0b29b756389aeaf45fd3f90ea704e745224a57c9c4a190d91d1b9235b66364e245865d810df0fee019fd2b73eb6b871ffdae364e1a3802b3288565d626cb332d9463dae9a295885b6ae9389454cf24132445c26e8980fd00eb61f2b503ceb24684770acd3f93517c2382f23e4484764128ce866107b0c15140024e26036b71
private theorem row0 : ∀ i<8388608, Two (4294967298+2*i) ∨ Two (4294967298+2*i-2) :=
  block_sound (A:=4294967298) (W:=8388608) v0 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v1 := unpack 8388608 58 0x3fdd437cdb54f92499cdbb879654dee56cbdaecbfaf889350c2be91153c9d2678da38b19129df2f5fbe382b7bed5ee35245bbc58ac095345e4be7f012cf77549c24b134b812649a2cbb39d97284d027709fbbeb3f309c7bf69ef67df5d0fbb364cbf6ad01cd2410999f582d1c7e574eb4ab654d53add2675c74bef4c92d6f52377aa192ad410f1c8206f8e05531b323b362b1a678facc798695b3111b8180273d3c449ff021057
private theorem row1 : ∀ i<8388608, Two (4311744514+2*i) ∨ Two (4311744514+2*i-2) :=
  block_sound (A:=4311744514) (W:=8388608) v1 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v2 := unpack 8388608 59 0x1fc64e7f54697d97b1f7b539ea1ed3d29f2f7ef9ae79ad9c7d22b8604f6cfe46d9ad7dac67534f4c465bceccb67798c590306c2b5c00eeb697676c54d2d3a36d4a28fa7adbb3d0822789444e621f9bfea5340dca6473fc8f7aa8e48b119eb920eee8bee6557b024af4d205e2f083b565272a228dd9c3daba27b2405062f10aaa9bed4bcf82455583e68364761e0876418f820a1eb1f438d18861aac0afd9015d9742867843e16700a1d5
private theorem row2 : ∀ i<8388608, Two (4328521730+2*i) ∨ Two (4328521730+2*i-2) :=
  block_sound (A:=4328521730) (W:=8388608) v2 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v3 := unpack 8388608 59 0x1fbcbe3e2e20fb889cef4741ddbd3ba1480edd848d9d9c99ea9c725df8616082c014017ad7c2f2d2ddd5239b74ff16a2ae6bbae9d6f2a9ac4af54d10b696a27d155dba1905b41f8da797f1c9783c89f829060f2a09ff53f78ef77fbbae2a831adf51b4e2cf63dbdab5b2b567f45ac6c2c57c0bea2d75d3df5c26fb154d39de9233512049d21d9c340904c6bdfe0c206097e1202baf843cb7dc575f18a1b3613763c1d0d741f970803cac
private theorem row3 : ∀ i<8388608, Two (4345298946+2*i) ∨ Two (4345298946+2*i-2) :=
  block_sound (A:=4345298946) (W:=8388608) v3 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4294967296) : BinaryOrPrevious 4362076160 := by
  have p0 : BinaryOrPrevious 4311744512 := extend (A:=4294967298) (W:=8388608) (by decide) pre row0
  have p1 : BinaryOrPrevious 4328521728 := extend (A:=4311744514) (W:=8388608) (by decide) p0 row1
  have p2 : BinaryOrPrevious 4345298944 := extend (A:=4328521730) (W:=8388608) (by decide) p1 row2
  have p3 : BinaryOrPrevious 4362076160 := extend (A:=4345298946) (W:=8388608) (by decide) p2 row3
  exact p3
end R32S0Four.Dense.Dense23Panel0000S00
