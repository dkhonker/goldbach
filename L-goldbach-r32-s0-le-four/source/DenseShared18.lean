import DenseShared18L000
import DenseShared18L001
import DenseShared18L002
import DenseShared18L003
import PairedDenseSieve
namespace R32S0Four.Dense.DenseShared18
def bits : ℕ := (DenseShared18L000.value+((DenseShared18L001.value+((DenseShared18L002.value+(DenseShared18L003.value <<< 131072)) <<< 131072)) <<< 131072))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem sound : Source 3 bits :=
  small_source_of_sieve (B:=1024) (U:=524288) (K:=19) (oddDivs 1024) (by decide) (by decide)
    (oddDivs_cover 1024) (by decide +kernel) (by decide +kernel)
#print axioms sound
end R32S0Four.Dense.DenseShared18
