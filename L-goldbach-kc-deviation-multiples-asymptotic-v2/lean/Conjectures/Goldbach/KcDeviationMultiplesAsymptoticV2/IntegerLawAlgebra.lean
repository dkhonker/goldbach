import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.EntropyDifferenceKernel
namespace GoldbachWork
namespace IntegerLaw
open scoped BigOperators Pointwise

theorem eq_of_support_mass (X Y : IntegerLaw)
    (hS : X.support=Y.support) (hM : X.mass=Y.mass) : X=Y := by
  cases X
  cases Y
  simp_all

theorem convolve_comm (X Y : IntegerLaw) :
    X.convolve Y=Y.convolve X :=
  eq_of_support_mass _ _ (convolve_support_comm X Y) (funext (convolve_mass_comm X Y))

theorem convolve_assoc (X Y Z : IntegerLaw) :
    (X.convolve Y).convolve Z=X.convolve (Y.convolve Z) := by
  refine eq_of_support_mass _ _ (convolve_assoc_support X Y Z) ?_
  funext n
  by_cases hn : n∈((X.convolve Y).convolve Z).support
  · exact convolve_assoc_mass X Y Z n hn
  · rw [convolve_mass_zero_off (X.convolve Y) Z n hn,
      convolve_mass_zero_off X (Y.convolve Z) n (by rwa [←convolve_assoc_support X Y Z])]

theorem reflect_reflect (X : IntegerLaw) : X.reflect.reflect=X := by
  apply eq_of_support_mass
  · change (X.support.image (fun z => -z)).image (fun z => -z)=X.support
    rw [Finset.image_image]
    simp
  · funext n
    change X.mass (-(-n))=X.mass n
    rw [neg_neg]

/-- Reflection commutes with convolution because addition and the
coordinate negation commute. -/
theorem reflect_convolve (X Y : IntegerLaw) :
    (X.convolve Y).reflect=X.reflect.convolve Y.reflect := by
  apply eq_of_support_mass
  · change (X.convolve Y).support.image (fun z => -z)=(X.reflect.convolve Y.reflect).support
    rw [convolve_support,convolve_support]
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hu
      exact Finset.mem_add.mpr ⟨-a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,
        -b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,(neg_add _ _).symm⟩
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨x+y,Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩,neg_add _ _⟩
  · funext z
    change (X.convolve Y).mass (-z) = (X.reflect.convolve Y.reflect).mass z
    rw [convolve_mass_left,convolve_mass_left]
    change (∑ a∈X.support, X.mass a*Y.atPoint (-z-a)) =
      ∑ b∈X.support.image (fun x => -x), X.mass (-b)*Y.reflect.atPoint (z-b)
    rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
    apply Finset.sum_congr rfl
    intro a _
    rw [neg_neg,reflect_atPoint,show -(z - -a)= -z-a by omega]

theorem distance_comm (X Y : IntegerLaw) : X.distance Y=Y.distance X := by
  have h : (X.convolve Y.reflect).reflect=Y.convolve X.reflect := by
    rw [reflect_convolve,reflect_reflect,convolve_comm]
  have hE := entropy_reflect (X.convolve Y.reflect)
  rw [h] at hE
  unfold distance
  rw [hE.symm,add_comm X.entropy Y.entropy]

end IntegerLaw
end GoldbachWork
