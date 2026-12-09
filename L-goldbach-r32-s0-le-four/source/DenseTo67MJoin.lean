import DensePrefixMillion
import DenseTo67MBlock000
namespace R32S0Four.Dense
theorem paired_to_67108864 : BinaryOrPrevious 67108864 := by
  have h0 := paired_prefix_1048576
  have h1 := DenseTo67MBlock000.step h0
  exact h1
#print axioms paired_to_67108864
end R32S0Four.Dense
