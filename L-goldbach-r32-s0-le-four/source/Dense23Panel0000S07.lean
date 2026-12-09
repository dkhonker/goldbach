import PairedDenseRows
import DenseShared23
import DenseTopRadical
namespace R32S0Four.Dense.Dense23Panel0000S07
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private def v28 := unpack 8388608 60 0xfca97df6f4bfedd347960e1f18f97e2134f99637f047c0dfff3b962a9f20dc86208ecc09645810712f98b0df0b0fbe0137791dced8a8eda1836b2bd3b4d1032774784e6a1599e3df320f62634154a438892ede923ae2a23e64c429a483a270f4e5e9bdb3cb73fe364a046be06e179d6c2e71f35b8c38af42d95e70aa8fdc15164469d83fd0ab6a1f26273b64b675ee20e87a497a8bb2e36985b3f4486a9f8deece0b62521300b020ad68216f1
private theorem row28 : ∀ i<8388608, Two (4764729346+2*i) ∨ Two (4764729346+2*i-2) :=
  block_sound (A:=4764729346) (W:=8388608) v28 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v29 := unpack 8388608 58 0x3c89aa78941cf0da69ce533795616727d52df6229bd4c9f582256a52edd2c6599e0c33362dedf6c6ab31e395ed76ab137355a1cca738c74588da87a95c9fd709381c119da52336bc46350889db99017a65ea71c3bf29d729be8d0c1d98cc0bb1741450149e9b502127ea1a10fe13d95e27590e0e694c1c78bf35b4ca60df70bd95b93a4bf2536564a47e8918780d3ebc14bae8277fc434b9306527109ed5a0b27dc1353d00c3fe
private theorem row29 : ∀ i<8388608, Two (4781506562+2*i) ∨ Two (4781506562+2*i-2) :=
  block_sound (A:=4781506562) (W:=8388608) v29 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v30 := unpack 8388608 58 0x3fdfebfe9914f82ca1db49e77acf66e94d6db0303b561cb4b81e677cd1caea43813182fc2f35da55fb5c9655e6c3ebb55c55c660a8a9d74af62a7c4164e5ddd96a6b528a9ea4d54344d18788593f0f31a5fd1a4bf1e587c2706eaf9a1cd307b6cf176c6fc2d558e547d1c2710764bb146888b690b3bb2103e8402604793e7cdb0f21ade87330a4c5e2afcb1a6b8f46d81e1d6e3a6b0870a38091f9d0d7c56105e4409aee00a47a
private theorem row30 : ∀ i<8388608, Two (4798283778+2*i) ∨ Two (4798283778+2*i-2) :=
  block_sound (A:=4798283778) (W:=8388608) v30 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
private def v31 := unpack 8388608 59 0x1f074bbe08f0fb2f7ff208ffd74e1b8d69ff031addc0f5db6e5b351d6865b27eca6bd9908282e13cada150db37c7966987ec39ca4e24d3991fdb3237fa3fe90c54f388363eefe7de1f7ad8be28217be9c4ebc4f5bd3e036aa7166c1c8c875b17a36b2e2f40527946a4c671487b6a7819a4df7aa94eb991ad47234fff45a4a08ad9ecffd689ff6173aca04727cc0a63340f9bdc1ddfd8333c3c5ba8d09c1b90e54ea0b3fdc08327001db9
private theorem row31 : ∀ i<8388608, Two (4815060994+2*i) ∨ Two (4815060994+2*i-2) :=
  block_sound (A:=4815060994) (W:=8388608) v31 DenseShared23.sound (batchCheck_sound TopRadical.sound (by decide) (by decide +kernel)) (by decide +kernel)
theorem step (pre : BinaryOrPrevious 4764729344) : BinaryOrPrevious 4831838208 := by
  have p28 : BinaryOrPrevious 4781506560 := extend (A:=4764729346) (W:=8388608) (by decide) pre row28
  have p29 : BinaryOrPrevious 4798283776 := extend (A:=4781506562) (W:=8388608) (by decide) p28 row29
  have p30 : BinaryOrPrevious 4815060992 := extend (A:=4798283778) (W:=8388608) (by decide) p29 row30
  have p31 : BinaryOrPrevious 4831838208 := extend (A:=4815060994) (W:=8388608) (by decide) p30 row31
  exact p31
end R32S0Four.Dense.Dense23Panel0000S07
