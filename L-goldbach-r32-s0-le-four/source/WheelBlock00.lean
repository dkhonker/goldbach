import WheelBank
namespace R32S0Four.WheelData.WheelBlock00
private def W : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230
private def t0 : ℕ := 1
private theorem ht0 : WheelRange W 0 128 t0 := by
  have h : wheelChunk W 0 128 = t0 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t128 : ℕ := 1
private theorem ht128 : WheelRange W 128 128 t128 := by
  have h : wheelChunk W 128 128 = t128 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t256 : ℕ := 10248204479447545517534210200481462005366494849369607931
private theorem ht256 : WheelRange W 256 128 t256 := by
  have h : wheelChunk W 256 128 = t256 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t384 : ℕ := 48532307242311916334510762859014429206072204803514555231
private theorem ht384 : WheelRange W 384 128 t384 := by
  have h : wheelChunk W 384 128 = t384 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t512 : ℕ := 53267241665821279119688654089874204196464281224011
private theorem ht512 : WheelRange W 512 128 t512 := by
  have h : wheelChunk W 512 128 = t512 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t640 : ℕ := 737838099338791527410199528103914348474525938120371632649
private theorem ht640 : WheelRange W 640 128 t640 := by
  have h : wheelChunk W 640 128 = t640 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t768 : ℕ := 31179338314453303173248741298808486669825274917947521683
private theorem ht768 : WheelRange W 768 128 t768 := by
  have h : wheelChunk W 768 128 = t768 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t896 : ℕ := 531853619799786682770119002443272952974367658571396623
private theorem ht896 : WheelRange W 896 128 t896 := by
  have h : wheelChunk W 896 128 = t896 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1024 : ℕ := 4170320471350962969515387866179883541646044785410860671
private theorem ht1024 : WheelRange W 1024 128 t1024 := by
  have h : wheelChunk W 1024 128 = t1024 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1152 : ℕ := 27368882592322244261692499003258018218749095969553563
private theorem ht1152 : WheelRange W 1152 128 t1152 := by
  have h : wheelChunk W 1152 128 = t1152 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1280 : ℕ := 70011631465422424471030687984533543693440882473
private theorem ht1280 : WheelRange W 1280 128 t1280 := by
  have h : wheelChunk W 1280 128 = t1280 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1408 : ℕ := 2116661822631549061435912820609044066250679331057531239346327367
private theorem ht1408 : WheelRange W 1408 128 t1408 := by
  have h : wheelChunk W 1408 128 = t1408 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1536 : ℕ := 7313521307451431107668513506938524668302370407828675205916293
private theorem ht1536 : WheelRange W 1536 128 t1536 := by
  have h : wheelChunk W 1536 128 = t1536 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1664 : ℕ := 11330367194835009743332861277376710630880235351921248259
private theorem ht1664 : WheelRange W 1664 128 t1664 := by
  have h : wheelChunk W 1664 128 = t1664 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1792 : ℕ := 11312201125484120454710612868165762297973842913097
private theorem ht1792 : WheelRange W 1792 128 t1792 := by
  have h : wheelChunk W 1792 128 = t1792 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t1920 : ℕ := 59690343782058438707635233794272350736328901141553699
private theorem ht1920 : WheelRange W 1920 128 t1920 := by
  have h : wheelChunk W 1920 128 = t1920 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2048 : ℕ := 320901941406134852879498909411702621476508283111264785111
private theorem ht2048 : WheelRange W 2048 128 t2048 := by
  have h : wheelChunk W 2048 128 = t2048 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2176 : ℕ := 423029672255734615085143849221153345932074786095250289
private theorem ht2176 : WheelRange W 2176 128 t2176 := by
  have h : wheelChunk W 2176 128 = t2176 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2304 : ℕ := 5489794637625162162162512594000450677849280142215025912720551
private theorem ht2304 : WheelRange W 2304 128 t2304 := by
  have h : wheelChunk W 2304 128 = t2304 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2432 : ℕ := 927429706624588587309909734863836822323785913154521
private theorem ht2432 : WheelRange W 2432 128 t2432 := by
  have h : wheelChunk W 2432 128 = t2432 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2560 : ℕ := 2095861362629732908660396997540487918873197207777533
private theorem ht2560 : WheelRange W 2560 128 t2560 := by
  have h : wheelChunk W 2560 128 = t2560 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2688 : ℕ := 214854324830944310704684878100334327832732045327933455067980941181
private theorem ht2688 : WheelRange W 2688 128 t2688 := by
  have h : wheelChunk W 2688 128 = t2688 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2816 : ℕ := 7659309165734989373706776797195078014757195666265593
private theorem ht2816 : WheelRange W 2816 128 t2816 := by
  have h : wheelChunk W 2816 128 = t2816 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t2944 : ℕ := 14921397201861443649216421796781739543144098199892231
private theorem ht2944 : WheelRange W 2944 128 t2944 := by
  have h : wheelChunk W 2944 128 = t2944 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3072 : ℕ := 2858824776587788869302023620774405949841756443
private theorem ht3072 : WheelRange W 3072 128 t3072 := by
  have h : wheelChunk W 3072 128 = t3072 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3200 : ℕ := 166165648483990233958541315655081967952401483412663768537
private theorem ht3200 : WheelRange W 3200 128 t3200 := by
  have h : wheelChunk W 3200 128 = t3200 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3328 : ℕ := 25200485343987169866437084110829371735348582537879
private theorem ht3328 : WheelRange W 3328 128 t3328 := by
  have h : wheelChunk W 3328 128 = t3328 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3456 : ℕ := 85217711441351134472898991249660614122070843414202928948333143947218587
private theorem ht3456 : WheelRange W 3456 128 t3456 := by
  have h : wheelChunk W 3456 128 = t3456 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3584 : ℕ := 1003107901784068431169262812941177996183263975102234412431
private theorem ht3584 : WheelRange W 3584 128 t3584 := by
  have h : wheelChunk W 3584 128 = t3584 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3712 : ℕ := 119721163654025310185390817682930370289968293860679
private theorem ht3712 : WheelRange W 3712 128 t3712 := by
  have h : wheelChunk W 3712 128 = t3712 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3840 : ℕ := 11321822865511248295133455122268137516403620547683081068666911
private theorem ht3840 : WheelRange W 3840 128 t3840 := by
  have h : wheelChunk W 3840 128 = t3840 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t3968 : ℕ := 1237641193867520335266967167220460923682664973117651643
private theorem ht3968 : WheelRange W 3968 128 t3968 := by
  have h : wheelChunk W 3968 128 = t3968 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4096 : ℕ := 463673183388661943279128513171839147312720108482071
private theorem ht4096 : WheelRange W 4096 128 t4096 := by
  have h : wheelChunk W 4096 128 = t4096 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4224 : ℕ := 12677215862979726614592458531172727871344608594732363242927
private theorem ht4224 : WheelRange W 4224 128 t4224 := by
  have h : wheelChunk W 4224 128 = t4224 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4352 : ℕ := 241949497197477740927069360382117823231453512769
private theorem ht4352 : WheelRange W 4352 128 t4352 := by
  have h : wheelChunk W 4352 128 = t4352 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4480 : ℕ := 32512967965900596483169211431200769943262463055308059342763
private theorem ht4480 : WheelRange W 4480 128 t4480 := by
  have h : wheelChunk W 4480 128 = t4480 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4608 : ℕ := 52169979021223474697392194043922741736219827277367146130781
private theorem ht4608 : WheelRange W 4608 128 t4608 := by
  have h : wheelChunk W 4608 128 = t4608 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4736 : ℕ := 149057705626810634179202683734233558615531417
private theorem ht4736 : WheelRange W 4736 128 t4736 := by
  have h : wheelChunk W 4736 128 = t4736 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4864 : ℕ := 122618318275894858473409020922028832902855555962922378929637
private theorem ht4864 : WheelRange W 4864 128 t4864 := by
  have h : wheelChunk W 4864 128 = t4864 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t4992 : ℕ := 4643822992806897436632488720047076420766496059423970080766989394843
private theorem ht4992 : WheelRange W 4992 128 t4992 := by
  have h : wheelChunk W 4992 128 = t4992 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t5120 : ℕ := 386308705184211279906455060713274754267247237
private theorem ht5120 : WheelRange W 5120 128 t5120 := by
  have h : wheelChunk W 5120 128 = t5120 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t5248 : ℕ := 93676663274625885942501634822693513298539
private theorem ht5248 : WheelRange W 5248 128 t5248 := by
  have h : wheelChunk W 5248 128 = t5248 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t5376 : ℕ := 94160609781805635837430546100536481414541282206933899312666310031056581
private theorem ht5376 : WheelRange W 5376 128 t5376 := by
  have h : wheelChunk W 5376 128 = t5376 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t5504 : ℕ := 863518520632116080251636892047995096589199951
private theorem ht5504 : WheelRange W 5504 128 t5504 := by
  have h : wheelChunk W 5504 128 = t5504 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t5632 : ℕ := 38797370586530564354180920288621973822906651379663652717107619230079
private theorem ht5632 : WheelRange W 5632 128 t5632 := by
  have h : wheelChunk W 5632 128 = t5632 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t5760 : ℕ := 61337341296470325543990619470030637106327139209395061307432419835413
private theorem ht5760 : WheelRange W 5760 128 t5760 := by
  have h : wheelChunk W 5760 128 = t5760 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t5888 : ℕ := 55862092444845778997379792628398070403
private theorem ht5888 : WheelRange W 5888 128 t5888 := by
  have h : wheelChunk W 5888 128 = t5888 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6016 : ℕ := 3526438269585746844035577787480187496535962321274197280303483
private theorem ht6016 : WheelRange W 6016 128 t6016 := by
  have h : wheelChunk W 6016 128 = t6016 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6144 : ℕ := 802999282928197471139687613892011288619605670419766935569
private theorem ht6144 : WheelRange W 6144 128 t6144 := by
  have h : wheelChunk W 6144 128 = t6144 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6272 : ℕ := 273058760996810125791988094894091926179070697531009804870375200936621
private theorem ht6272 : WheelRange W 6272 128 t6272 := by
  have h : wheelChunk W 6272 128 = t6272 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6400 : ℕ := 19721546940339996191681412478735411
private theorem ht6400 : WheelRange W 6400 128 t6400 := by
  have h : wheelChunk W 6400 128 = t6400 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6528 : ℕ := 286717235274951994900732916987203476696686950436922067
private theorem ht6528 : WheelRange W 6528 128 t6528 := by
  have h : wheelChunk W 6528 128 = t6528 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6656 : ℕ := 17080059389853216813997767525931958762262732252811748777072387
private theorem ht6656 : WheelRange W 6656 128 t6656 := by
  have h : wheelChunk W 6656 128 = t6656 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6784 : ℕ := 23493357680590646436128660606162210414464854563067999355937693
private theorem ht6784 : WheelRange W 6784 128 t6784 := by
  have h : wheelChunk W 6784 128 = t6784 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t6912 : ℕ := 31913818333099523333658143428819422012697973466248784480437591
private theorem ht6912 : WheelRange W 6912 128 t6912 := by
  have h : wheelChunk W 6912 128 = t6912 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7040 : ℕ := 2326234693187272950304236600926523342688349
private theorem ht7040 : WheelRange W 7040 128 t7040 := by
  have h : wheelChunk W 7040 128 = t7040 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7168 : ℕ := 145641510437481772595346161481230490869058096391211
private theorem ht7168 : WheelRange W 7168 128 t7168 := by
  have h : wheelChunk W 7168 128 = t7168 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7296 : ℕ := 24812227355216520135264564018885859530957440273
private theorem ht7296 : WheelRange W 7296 128 t7296 := by
  have h : wheelChunk W 7296 128 = t7296 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7424 : ℕ := 749852865865139432508143027165038020352627369147918859447846830103
private theorem ht7424 : WheelRange W 7424 128 t7424 := by
  have h : wheelChunk W 7424 128 = t7424 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7552 : ℕ := 16594064070471209942060451560491419305211688848202151284663
private theorem ht7552 : WheelRange W 7552 128 t7552 := by
  have h : wheelChunk W 7552 128 = t7552 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7680 : ℕ := 2719254758414427940756133303003873503443567765686252459
private theorem ht7680 : WheelRange W 7680 128 t7680 := by
  have h : wheelChunk W 7680 128 = t7680 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7808 : ℕ := 27791380271034843995718175633020780705322645116688923685159
private theorem ht7808 : WheelRange W 7808 128 t7808 := by
  have h : wheelChunk W 7808 128 = t7808 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t7936 : ℕ := 8568305682418850365797730228093796487913483
private theorem ht7936 : WheelRange W 7936 128 t7936 := by
  have h : wheelChunk W 7936 128 = t7936 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t8064 : ℕ := 44454698415819458692547259320438830721593274368586628356801
private theorem ht8064 : WheelRange W 8064 128 t8064 := by
  have h : wheelChunk W 8064 128 = t8064 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def m0w256 := t0*t128
private theorem hm0w256 : WheelRange W 0 256 m0w256 := join_wheel (wl:=128) (wr:=128) ht0 ht128
private def m256w256 := t256*t384
private theorem hm256w256 : WheelRange W 256 256 m256w256 := join_wheel (wl:=128) (wr:=128) ht256 ht384
private def m512w256 := t512*t640
private theorem hm512w256 : WheelRange W 512 256 m512w256 := join_wheel (wl:=128) (wr:=128) ht512 ht640
private def m768w256 := t768*t896
private theorem hm768w256 : WheelRange W 768 256 m768w256 := join_wheel (wl:=128) (wr:=128) ht768 ht896
private def m1024w256 := t1024*t1152
private theorem hm1024w256 : WheelRange W 1024 256 m1024w256 := join_wheel (wl:=128) (wr:=128) ht1024 ht1152
private def m1280w256 := t1280*t1408
private theorem hm1280w256 : WheelRange W 1280 256 m1280w256 := join_wheel (wl:=128) (wr:=128) ht1280 ht1408
private def m1536w256 := t1536*t1664
private theorem hm1536w256 : WheelRange W 1536 256 m1536w256 := join_wheel (wl:=128) (wr:=128) ht1536 ht1664
private def m1792w256 := t1792*t1920
private theorem hm1792w256 : WheelRange W 1792 256 m1792w256 := join_wheel (wl:=128) (wr:=128) ht1792 ht1920
private def m2048w256 := t2048*t2176
private theorem hm2048w256 : WheelRange W 2048 256 m2048w256 := join_wheel (wl:=128) (wr:=128) ht2048 ht2176
private def m2304w256 := t2304*t2432
private theorem hm2304w256 : WheelRange W 2304 256 m2304w256 := join_wheel (wl:=128) (wr:=128) ht2304 ht2432
private def m2560w256 := t2560*t2688
private theorem hm2560w256 : WheelRange W 2560 256 m2560w256 := join_wheel (wl:=128) (wr:=128) ht2560 ht2688
private def m2816w256 := t2816*t2944
private theorem hm2816w256 : WheelRange W 2816 256 m2816w256 := join_wheel (wl:=128) (wr:=128) ht2816 ht2944
private def m3072w256 := t3072*t3200
private theorem hm3072w256 : WheelRange W 3072 256 m3072w256 := join_wheel (wl:=128) (wr:=128) ht3072 ht3200
private def m3328w256 := t3328*t3456
private theorem hm3328w256 : WheelRange W 3328 256 m3328w256 := join_wheel (wl:=128) (wr:=128) ht3328 ht3456
private def m3584w256 := t3584*t3712
private theorem hm3584w256 : WheelRange W 3584 256 m3584w256 := join_wheel (wl:=128) (wr:=128) ht3584 ht3712
private def m3840w256 := t3840*t3968
private theorem hm3840w256 : WheelRange W 3840 256 m3840w256 := join_wheel (wl:=128) (wr:=128) ht3840 ht3968
private def m4096w256 := t4096*t4224
private theorem hm4096w256 : WheelRange W 4096 256 m4096w256 := join_wheel (wl:=128) (wr:=128) ht4096 ht4224
private def m4352w256 := t4352*t4480
private theorem hm4352w256 : WheelRange W 4352 256 m4352w256 := join_wheel (wl:=128) (wr:=128) ht4352 ht4480
private def m4608w256 := t4608*t4736
private theorem hm4608w256 : WheelRange W 4608 256 m4608w256 := join_wheel (wl:=128) (wr:=128) ht4608 ht4736
private def m4864w256 := t4864*t4992
private theorem hm4864w256 : WheelRange W 4864 256 m4864w256 := join_wheel (wl:=128) (wr:=128) ht4864 ht4992
private def m5120w256 := t5120*t5248
private theorem hm5120w256 : WheelRange W 5120 256 m5120w256 := join_wheel (wl:=128) (wr:=128) ht5120 ht5248
private def m5376w256 := t5376*t5504
private theorem hm5376w256 : WheelRange W 5376 256 m5376w256 := join_wheel (wl:=128) (wr:=128) ht5376 ht5504
private def m5632w256 := t5632*t5760
private theorem hm5632w256 : WheelRange W 5632 256 m5632w256 := join_wheel (wl:=128) (wr:=128) ht5632 ht5760
private def m5888w256 := t5888*t6016
private theorem hm5888w256 : WheelRange W 5888 256 m5888w256 := join_wheel (wl:=128) (wr:=128) ht5888 ht6016
private def m6144w256 := t6144*t6272
private theorem hm6144w256 : WheelRange W 6144 256 m6144w256 := join_wheel (wl:=128) (wr:=128) ht6144 ht6272
private def m6400w256 := t6400*t6528
private theorem hm6400w256 : WheelRange W 6400 256 m6400w256 := join_wheel (wl:=128) (wr:=128) ht6400 ht6528
private def m6656w256 := t6656*t6784
private theorem hm6656w256 : WheelRange W 6656 256 m6656w256 := join_wheel (wl:=128) (wr:=128) ht6656 ht6784
private def m6912w256 := t6912*t7040
private theorem hm6912w256 : WheelRange W 6912 256 m6912w256 := join_wheel (wl:=128) (wr:=128) ht6912 ht7040
private def m7168w256 := t7168*t7296
private theorem hm7168w256 : WheelRange W 7168 256 m7168w256 := join_wheel (wl:=128) (wr:=128) ht7168 ht7296
private def m7424w256 := t7424*t7552
private theorem hm7424w256 : WheelRange W 7424 256 m7424w256 := join_wheel (wl:=128) (wr:=128) ht7424 ht7552
private def m7680w256 := t7680*t7808
private theorem hm7680w256 : WheelRange W 7680 256 m7680w256 := join_wheel (wl:=128) (wr:=128) ht7680 ht7808
private def m7936w256 := t7936*t8064
private theorem hm7936w256 : WheelRange W 7936 256 m7936w256 := join_wheel (wl:=128) (wr:=128) ht7936 ht8064
private def m0w512 := m0w256*m256w256
private theorem hm0w512 : WheelRange W 0 512 m0w512 := join_wheel (wl:=256) (wr:=256) hm0w256 hm256w256
private def m512w512 := m512w256*m768w256
private theorem hm512w512 : WheelRange W 512 512 m512w512 := join_wheel (wl:=256) (wr:=256) hm512w256 hm768w256
private def m1024w512 := m1024w256*m1280w256
private theorem hm1024w512 : WheelRange W 1024 512 m1024w512 := join_wheel (wl:=256) (wr:=256) hm1024w256 hm1280w256
private def m1536w512 := m1536w256*m1792w256
private theorem hm1536w512 : WheelRange W 1536 512 m1536w512 := join_wheel (wl:=256) (wr:=256) hm1536w256 hm1792w256
private def m2048w512 := m2048w256*m2304w256
private theorem hm2048w512 : WheelRange W 2048 512 m2048w512 := join_wheel (wl:=256) (wr:=256) hm2048w256 hm2304w256
private def m2560w512 := m2560w256*m2816w256
private theorem hm2560w512 : WheelRange W 2560 512 m2560w512 := join_wheel (wl:=256) (wr:=256) hm2560w256 hm2816w256
private def m3072w512 := m3072w256*m3328w256
private theorem hm3072w512 : WheelRange W 3072 512 m3072w512 := join_wheel (wl:=256) (wr:=256) hm3072w256 hm3328w256
private def m3584w512 := m3584w256*m3840w256
private theorem hm3584w512 : WheelRange W 3584 512 m3584w512 := join_wheel (wl:=256) (wr:=256) hm3584w256 hm3840w256
private def m4096w512 := m4096w256*m4352w256
private theorem hm4096w512 : WheelRange W 4096 512 m4096w512 := join_wheel (wl:=256) (wr:=256) hm4096w256 hm4352w256
private def m4608w512 := m4608w256*m4864w256
private theorem hm4608w512 : WheelRange W 4608 512 m4608w512 := join_wheel (wl:=256) (wr:=256) hm4608w256 hm4864w256
private def m5120w512 := m5120w256*m5376w256
private theorem hm5120w512 : WheelRange W 5120 512 m5120w512 := join_wheel (wl:=256) (wr:=256) hm5120w256 hm5376w256
private def m5632w512 := m5632w256*m5888w256
private theorem hm5632w512 : WheelRange W 5632 512 m5632w512 := join_wheel (wl:=256) (wr:=256) hm5632w256 hm5888w256
private def m6144w512 := m6144w256*m6400w256
private theorem hm6144w512 : WheelRange W 6144 512 m6144w512 := join_wheel (wl:=256) (wr:=256) hm6144w256 hm6400w256
private def m6656w512 := m6656w256*m6912w256
private theorem hm6656w512 : WheelRange W 6656 512 m6656w512 := join_wheel (wl:=256) (wr:=256) hm6656w256 hm6912w256
private def m7168w512 := m7168w256*m7424w256
private theorem hm7168w512 : WheelRange W 7168 512 m7168w512 := join_wheel (wl:=256) (wr:=256) hm7168w256 hm7424w256
private def m7680w512 := m7680w256*m7936w256
private theorem hm7680w512 : WheelRange W 7680 512 m7680w512 := join_wheel (wl:=256) (wr:=256) hm7680w256 hm7936w256
private def m0w1024 := m0w512*m512w512
private theorem hm0w1024 : WheelRange W 0 1024 m0w1024 := join_wheel (wl:=512) (wr:=512) hm0w512 hm512w512
private def m1024w1024 := m1024w512*m1536w512
private theorem hm1024w1024 : WheelRange W 1024 1024 m1024w1024 := join_wheel (wl:=512) (wr:=512) hm1024w512 hm1536w512
private def m2048w1024 := m2048w512*m2560w512
private theorem hm2048w1024 : WheelRange W 2048 1024 m2048w1024 := join_wheel (wl:=512) (wr:=512) hm2048w512 hm2560w512
private def m3072w1024 := m3072w512*m3584w512
private theorem hm3072w1024 : WheelRange W 3072 1024 m3072w1024 := join_wheel (wl:=512) (wr:=512) hm3072w512 hm3584w512
private def m4096w1024 := m4096w512*m4608w512
private theorem hm4096w1024 : WheelRange W 4096 1024 m4096w1024 := join_wheel (wl:=512) (wr:=512) hm4096w512 hm4608w512
private def m5120w1024 := m5120w512*m5632w512
private theorem hm5120w1024 : WheelRange W 5120 1024 m5120w1024 := join_wheel (wl:=512) (wr:=512) hm5120w512 hm5632w512
private def m6144w1024 := m6144w512*m6656w512
private theorem hm6144w1024 : WheelRange W 6144 1024 m6144w1024 := join_wheel (wl:=512) (wr:=512) hm6144w512 hm6656w512
private def m7168w1024 := m7168w512*m7680w512
private theorem hm7168w1024 : WheelRange W 7168 1024 m7168w1024 := join_wheel (wl:=512) (wr:=512) hm7168w512 hm7680w512
private def m0w2048 := m0w1024*m1024w1024
private theorem hm0w2048 : WheelRange W 0 2048 m0w2048 := join_wheel (wl:=1024) (wr:=1024) hm0w1024 hm1024w1024
private def m2048w2048 := m2048w1024*m3072w1024
private theorem hm2048w2048 : WheelRange W 2048 2048 m2048w2048 := join_wheel (wl:=1024) (wr:=1024) hm2048w1024 hm3072w1024
private def m4096w2048 := m4096w1024*m5120w1024
private theorem hm4096w2048 : WheelRange W 4096 2048 m4096w2048 := join_wheel (wl:=1024) (wr:=1024) hm4096w1024 hm5120w1024
private def m6144w2048 := m6144w1024*m7168w1024
private theorem hm6144w2048 : WheelRange W 6144 2048 m6144w2048 := join_wheel (wl:=1024) (wr:=1024) hm6144w1024 hm7168w1024
private def m0w4096 := m0w2048*m2048w2048
private theorem hm0w4096 : WheelRange W 0 4096 m0w4096 := join_wheel (wl:=2048) (wr:=2048) hm0w2048 hm2048w2048
private def m4096w4096 := m4096w2048*m6144w2048
private theorem hm4096w4096 : WheelRange W 4096 4096 m4096w4096 := join_wheel (wl:=2048) (wr:=2048) hm4096w2048 hm6144w2048
private def m0w8192 := m0w4096*m4096w4096
private theorem hm0w8192 : WheelRange W 0 8192 m0w8192 := join_wheel (wl:=4096) (wr:=4096) hm0w4096 hm4096w4096
def value : ℕ := m0w8192
theorem sound : WheelRange 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 0 8192 value := hm0w8192
end R32S0Four.WheelData.WheelBlock00
