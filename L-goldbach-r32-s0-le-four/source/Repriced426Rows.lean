module
public import Near426G0R0To4
public import Near426G0R4To9
public import Near426G1R0To5
public import Near426G1R5To10
public import Near426G1R10To13
public import Near426G1R13To19
public import Near426G1R19To25
public import Near426G1R25To26
public import RadialReprice426
public import SideLow.ProfileGroup0
public import SideLow.ProfileGroup1
@[expose] public section
open GoldbachEnergy
namespace GoldbachEnergy.Profile
set_option maxRecDepth 4096
theorem all_reprice426_group0 : ∀ p∈pieces0,Near426Price 1 100000000 p := by
  intro p hp
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hp
  by_cases hl : i<9
  · have hh : Between (Near426Price 1 100000000) pieces0 0 9 := (Between.join Near426G0R0To4.span Near426G0R4To9.span)
    have v := hh i (Nat.zero_le _) hl
    rwa [getElem!_pos pieces0 i hi,eq] at v
  have size : pieces0.length=56 := by decide +kernel
  have allrad : ∀ j : Fin 56, 9≤j.val → 274877906944≤(pieces0[j.val]!).low := by decide +kernel
  have idx : 9 ≤ i := by omega
  have rn := allrad ⟨i,by omega⟩ idx
  change 274877906944≤(pieces0[i]!).low at rn
  rw [getElem!_pos pieces0 i hi,eq] at rn
  have hr : 64≤point p.low := by
    unfold point;rw [le_div_iff₀ (by norm_num)];norm_num;exact_mod_cast rn
  exact price426_radial_low hr (ProfileGroup0.rows p hp)
#print axioms all_reprice426_group0
theorem all_reprice426_group1 : ∀ p∈pieces1,Near426Price 100000000 4047962620 p := by
  intro p hp
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hp
  by_cases hl : i<26
  · have hh : Between (Near426Price 100000000 4047962620) pieces1 0 26 := (Between.join (Between.join Near426G1R0To5.span (Between.join Near426G1R5To10.span Near426G1R10To13.span)) (Between.join Near426G1R13To19.span (Between.join Near426G1R19To25.span Near426G1R25To26.span)))
    have v := hh i (Nat.zero_le _) hl
    rwa [getElem!_pos pieces1 i hi,eq] at v
  have size : pieces1.length=102 := by decide +kernel
  have allrad : ∀ j : Fin 102, 26≤j.val → 8589934592≤(pieces1[j.val]!).low := by decide +kernel
  have idx : 26 ≤ i := by omega
  have rn := allrad ⟨i,by omega⟩ idx
  change 8589934592≤(pieces1[i]!).low at rn
  rw [getElem!_pos pieces1 i hi,eq] at rn
  have hr : 2≤point p.low := by
    unfold point;rw [le_div_iff₀ (by norm_num)];norm_num;exact_mod_cast rn
  exact price426_radial_high hr (ProfileGroup1.rows p hp)
#print axioms all_reprice426_group1
end GoldbachEnergy.Profile
