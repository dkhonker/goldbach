module
import all Init.Data.Array.Basic
public import SideProfile.ProfileG2R0N12EntriesBankData
@[expose] public section
open ScaledGrid ExpLookup
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankSlice96 : Checked (sampleIndexPass samples Sample.check) 96 112 :=
  segment_sound (size:=16) (by decide +kernel)
theorem bankSlice112 : Checked (sampleIndexPass samples Sample.check) 112 128 :=
  segment_sound (size:=16) (by decide +kernel)
end ProfileG2R0N12
