import TupleRect15K4M000L00
import TupleRect15K4M000L01
import TupleRect15K4M000L02
import TupleRect15K4M000L03
namespace R32S0Four.Dense.TupleRect15K4M000
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem part0 (prev : BinaryOrPrevious 4831838208) : BinaryOrPrevious 5033164800 := by
  have h0 : BinaryOrPrevious 4848615424 := extend (A:=4831838210) (W:=8388608) (by decide) prev (TupleRect15K4M000L00.row0 ⟨0,by decide⟩)
  have h1 : BinaryOrPrevious 4865392640 := extend (A:=4848615426) (W:=8388608) (by decide) h0 (TupleRect15K4M000L00.row1 ⟨0,by decide⟩)
  have h2 : BinaryOrPrevious 4882169856 := extend (A:=4865392642) (W:=8388608) (by decide) h1 (TupleRect15K4M000L00.row2 ⟨0,by decide⟩)
  have h3 : BinaryOrPrevious 4898947072 := extend (A:=4882169858) (W:=8388608) (by decide) h2 (TupleRect15K4M000L00.row3 ⟨0,by decide⟩)
  have h4 : BinaryOrPrevious 4915724288 := extend (A:=4898947074) (W:=8388608) (by decide) h3 (TupleRect15K4M000L01.row4 ⟨0,by decide⟩)
  have h5 : BinaryOrPrevious 4932501504 := extend (A:=4915724290) (W:=8388608) (by decide) h4 (TupleRect15K4M000L01.row5 ⟨0,by decide⟩)
  have h6 : BinaryOrPrevious 4949278720 := extend (A:=4932501506) (W:=8388608) (by decide) h5 (TupleRect15K4M000L01.row6 ⟨0,by decide⟩)
  have h7 : BinaryOrPrevious 4966055936 := extend (A:=4949278722) (W:=8388608) (by decide) h6 (TupleRect15K4M000L01.row7 ⟨0,by decide⟩)
  have h8 : BinaryOrPrevious 4982833152 := extend (A:=4966055938) (W:=8388608) (by decide) h7 (TupleRect15K4M000L02.row8 ⟨0,by decide⟩)
  have h9 : BinaryOrPrevious 4999610368 := extend (A:=4982833154) (W:=8388608) (by decide) h8 (TupleRect15K4M000L02.row9 ⟨0,by decide⟩)
  have h10 : BinaryOrPrevious 5016387584 := extend (A:=4999610370) (W:=8388608) (by decide) h9 (TupleRect15K4M000L02.row10 ⟨0,by decide⟩)
  have h11 : BinaryOrPrevious 5033164800 := extend (A:=5016387586) (W:=8388608) (by decide) h10 (TupleRect15K4M000L02.row11 ⟨0,by decide⟩)
  exact h11
private theorem part12 (prev : BinaryOrPrevious 5033164800) : BinaryOrPrevious 5234491392 := by
  have h12 : BinaryOrPrevious 5049942016 := extend (A:=5033164802) (W:=8388608) (by decide) prev (TupleRect15K4M000L03.row12 ⟨0,by decide⟩)
  have h13 : BinaryOrPrevious 5066719232 := extend (A:=5049942018) (W:=8388608) (by decide) h12 (TupleRect15K4M000L03.row13 ⟨0,by decide⟩)
  have h14 : BinaryOrPrevious 5083496448 := extend (A:=5066719234) (W:=8388608) (by decide) h13 (TupleRect15K4M000L03.row14 ⟨0,by decide⟩)
  have h15 : BinaryOrPrevious 5100273664 := extend (A:=5083496450) (W:=8388608) (by decide) h14 (TupleRect15K4M000L00.row0 ⟨1,by decide⟩)
  have h16 : BinaryOrPrevious 5117050880 := extend (A:=5100273666) (W:=8388608) (by decide) h15 (TupleRect15K4M000L00.row1 ⟨1,by decide⟩)
  have h17 : BinaryOrPrevious 5133828096 := extend (A:=5117050882) (W:=8388608) (by decide) h16 (TupleRect15K4M000L00.row2 ⟨1,by decide⟩)
  have h18 : BinaryOrPrevious 5150605312 := extend (A:=5133828098) (W:=8388608) (by decide) h17 (TupleRect15K4M000L00.row3 ⟨1,by decide⟩)
  have h19 : BinaryOrPrevious 5167382528 := extend (A:=5150605314) (W:=8388608) (by decide) h18 (TupleRect15K4M000L01.row4 ⟨1,by decide⟩)
  have h20 : BinaryOrPrevious 5184159744 := extend (A:=5167382530) (W:=8388608) (by decide) h19 (TupleRect15K4M000L01.row5 ⟨1,by decide⟩)
  have h21 : BinaryOrPrevious 5200936960 := extend (A:=5184159746) (W:=8388608) (by decide) h20 (TupleRect15K4M000L01.row6 ⟨1,by decide⟩)
  have h22 : BinaryOrPrevious 5217714176 := extend (A:=5200936962) (W:=8388608) (by decide) h21 (TupleRect15K4M000L01.row7 ⟨1,by decide⟩)
  have h23 : BinaryOrPrevious 5234491392 := extend (A:=5217714178) (W:=8388608) (by decide) h22 (TupleRect15K4M000L02.row8 ⟨1,by decide⟩)
  exact h23
private theorem part24 (prev : BinaryOrPrevious 5234491392) : BinaryOrPrevious 5435817984 := by
  have h24 : BinaryOrPrevious 5251268608 := extend (A:=5234491394) (W:=8388608) (by decide) prev (TupleRect15K4M000L02.row9 ⟨1,by decide⟩)
  have h25 : BinaryOrPrevious 5268045824 := extend (A:=5251268610) (W:=8388608) (by decide) h24 (TupleRect15K4M000L02.row10 ⟨1,by decide⟩)
  have h26 : BinaryOrPrevious 5284823040 := extend (A:=5268045826) (W:=8388608) (by decide) h25 (TupleRect15K4M000L02.row11 ⟨1,by decide⟩)
  have h27 : BinaryOrPrevious 5301600256 := extend (A:=5284823042) (W:=8388608) (by decide) h26 (TupleRect15K4M000L03.row12 ⟨1,by decide⟩)
  have h28 : BinaryOrPrevious 5318377472 := extend (A:=5301600258) (W:=8388608) (by decide) h27 (TupleRect15K4M000L03.row13 ⟨1,by decide⟩)
  have h29 : BinaryOrPrevious 5335154688 := extend (A:=5318377474) (W:=8388608) (by decide) h28 (TupleRect15K4M000L03.row14 ⟨1,by decide⟩)
  have h30 : BinaryOrPrevious 5351931904 := extend (A:=5335154690) (W:=8388608) (by decide) h29 (TupleRect15K4M000L00.row0 ⟨2,by decide⟩)
  have h31 : BinaryOrPrevious 5368709120 := extend (A:=5351931906) (W:=8388608) (by decide) h30 (TupleRect15K4M000L00.row1 ⟨2,by decide⟩)
  have h32 : BinaryOrPrevious 5385486336 := extend (A:=5368709122) (W:=8388608) (by decide) h31 (TupleRect15K4M000L00.row2 ⟨2,by decide⟩)
  have h33 : BinaryOrPrevious 5402263552 := extend (A:=5385486338) (W:=8388608) (by decide) h32 (TupleRect15K4M000L00.row3 ⟨2,by decide⟩)
  have h34 : BinaryOrPrevious 5419040768 := extend (A:=5402263554) (W:=8388608) (by decide) h33 (TupleRect15K4M000L01.row4 ⟨2,by decide⟩)
  have h35 : BinaryOrPrevious 5435817984 := extend (A:=5419040770) (W:=8388608) (by decide) h34 (TupleRect15K4M000L01.row5 ⟨2,by decide⟩)
  exact h35
private theorem part36 (prev : BinaryOrPrevious 5435817984) : BinaryOrPrevious 5637144576 := by
  have h36 : BinaryOrPrevious 5452595200 := extend (A:=5435817986) (W:=8388608) (by decide) prev (TupleRect15K4M000L01.row6 ⟨2,by decide⟩)
  have h37 : BinaryOrPrevious 5469372416 := extend (A:=5452595202) (W:=8388608) (by decide) h36 (TupleRect15K4M000L01.row7 ⟨2,by decide⟩)
  have h38 : BinaryOrPrevious 5486149632 := extend (A:=5469372418) (W:=8388608) (by decide) h37 (TupleRect15K4M000L02.row8 ⟨2,by decide⟩)
  have h39 : BinaryOrPrevious 5502926848 := extend (A:=5486149634) (W:=8388608) (by decide) h38 (TupleRect15K4M000L02.row9 ⟨2,by decide⟩)
  have h40 : BinaryOrPrevious 5519704064 := extend (A:=5502926850) (W:=8388608) (by decide) h39 (TupleRect15K4M000L02.row10 ⟨2,by decide⟩)
  have h41 : BinaryOrPrevious 5536481280 := extend (A:=5519704066) (W:=8388608) (by decide) h40 (TupleRect15K4M000L02.row11 ⟨2,by decide⟩)
  have h42 : BinaryOrPrevious 5553258496 := extend (A:=5536481282) (W:=8388608) (by decide) h41 (TupleRect15K4M000L03.row12 ⟨2,by decide⟩)
  have h43 : BinaryOrPrevious 5570035712 := extend (A:=5553258498) (W:=8388608) (by decide) h42 (TupleRect15K4M000L03.row13 ⟨2,by decide⟩)
  have h44 : BinaryOrPrevious 5586812928 := extend (A:=5570035714) (W:=8388608) (by decide) h43 (TupleRect15K4M000L03.row14 ⟨2,by decide⟩)
  have h45 : BinaryOrPrevious 5603590144 := extend (A:=5586812930) (W:=8388608) (by decide) h44 (TupleRect15K4M000L00.row0 ⟨3,by decide⟩)
  have h46 : BinaryOrPrevious 5620367360 := extend (A:=5603590146) (W:=8388608) (by decide) h45 (TupleRect15K4M000L00.row1 ⟨3,by decide⟩)
  have h47 : BinaryOrPrevious 5637144576 := extend (A:=5620367362) (W:=8388608) (by decide) h46 (TupleRect15K4M000L00.row2 ⟨3,by decide⟩)
  exact h47
private theorem part48 (prev : BinaryOrPrevious 5637144576) : BinaryOrPrevious 5838471168 := by
  have h48 : BinaryOrPrevious 5653921792 := extend (A:=5637144578) (W:=8388608) (by decide) prev (TupleRect15K4M000L00.row3 ⟨3,by decide⟩)
  have h49 : BinaryOrPrevious 5670699008 := extend (A:=5653921794) (W:=8388608) (by decide) h48 (TupleRect15K4M000L01.row4 ⟨3,by decide⟩)
  have h50 : BinaryOrPrevious 5687476224 := extend (A:=5670699010) (W:=8388608) (by decide) h49 (TupleRect15K4M000L01.row5 ⟨3,by decide⟩)
  have h51 : BinaryOrPrevious 5704253440 := extend (A:=5687476226) (W:=8388608) (by decide) h50 (TupleRect15K4M000L01.row6 ⟨3,by decide⟩)
  have h52 : BinaryOrPrevious 5721030656 := extend (A:=5704253442) (W:=8388608) (by decide) h51 (TupleRect15K4M000L01.row7 ⟨3,by decide⟩)
  have h53 : BinaryOrPrevious 5737807872 := extend (A:=5721030658) (W:=8388608) (by decide) h52 (TupleRect15K4M000L02.row8 ⟨3,by decide⟩)
  have h54 : BinaryOrPrevious 5754585088 := extend (A:=5737807874) (W:=8388608) (by decide) h53 (TupleRect15K4M000L02.row9 ⟨3,by decide⟩)
  have h55 : BinaryOrPrevious 5771362304 := extend (A:=5754585090) (W:=8388608) (by decide) h54 (TupleRect15K4M000L02.row10 ⟨3,by decide⟩)
  have h56 : BinaryOrPrevious 5788139520 := extend (A:=5771362306) (W:=8388608) (by decide) h55 (TupleRect15K4M000L02.row11 ⟨3,by decide⟩)
  have h57 : BinaryOrPrevious 5804916736 := extend (A:=5788139522) (W:=8388608) (by decide) h56 (TupleRect15K4M000L03.row12 ⟨3,by decide⟩)
  have h58 : BinaryOrPrevious 5821693952 := extend (A:=5804916738) (W:=8388608) (by decide) h57 (TupleRect15K4M000L03.row13 ⟨3,by decide⟩)
  have h59 : BinaryOrPrevious 5838471168 := extend (A:=5821693954) (W:=8388608) (by decide) h58 (TupleRect15K4M000L03.row14 ⟨3,by decide⟩)
  exact h59
theorem step (pre : BinaryOrPrevious 4831838208) : BinaryOrPrevious 5838471168 := part48 (part36 (part24 (part12 (part0 (pre)))))
end R32S0Four.Dense.TupleRect15K4M000
