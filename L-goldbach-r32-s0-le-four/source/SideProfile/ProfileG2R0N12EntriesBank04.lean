module
import all Init.Data.Array.Basic
public import SideProfile.ProfileG2R0N12EntriesBankData
@[expose] public section
open ScaledGrid ExpLookup
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankSlice128 : Checked (sampleIndexPass samples Sample.check) 128 144 :=
  segment_sound (size:=16) (by decide +kernel)
theorem bankSlice144 : Checked (sampleIndexPass samples Sample.check) 144 153 :=
  segment_sound (size:=9) (by decide +kernel)
end ProfileG2R0N12
