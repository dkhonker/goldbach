import WheelBank
namespace R32S0Four.WheelData.WheelBlock04
private def W : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230
private def t32768 : ℕ := 51207691664019499052446708799889112495133686473539209814389
private theorem ht32768 : WheelRange W 32768 128 t32768 := by
  have h : wheelChunk W 32768 128 = t32768 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t32896 : ℕ := 58938236742741305879832503814382995963103260073709655283291213642619
private theorem ht32896 : WheelRange W 32896 128 t32896 := by
  have h : wheelChunk W 32896 128 = t32896 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33024 : ℕ := 56946045128452030546368884430817166632307890295746473879349
private theorem ht33024 : WheelRange W 33024 128 t33024 := by
  have h : wheelChunk W 33024 128 = t33024 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33152 : ℕ := 48997769339463680258998156978565705020423
private theorem ht33152 : WheelRange W 33152 128 t33152 := by
  have h : wheelChunk W 33152 128 = t33152 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33280 : ℕ := 69873299065484059791864835476114403236449596707611821259552792018737
private theorem ht33280 : WheelRange W 33280 128 t33280 := by
  have h : wheelChunk W 33280 128 = t33280 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33408 : ℕ := 66288995719200205858411407308923656182603005232124543760033
private theorem ht33408 : WheelRange W 33408 128 t33408 := by
  have h : wheelChunk W 33408 128 = t33408 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33536 : ℕ := 88770600790578848450549585297995236369365754142753901568104933537802295282027
private theorem ht33536 : WheelRange W 33536 128 t33536 := by
  have h : wheelChunk W 33536 128 = t33536 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33664 : ℕ := 2178464866797829907711699663904508966647242828615150153
private theorem ht33664 : WheelRange W 33664 128 t33664 := by
  have h : wheelChunk W 33664 128 = t33664 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33792 : ℕ := 2263622095115453862272858935607985249532954424390101033
private theorem ht33792 : WheelRange W 33792 128 t33792 := by
  have h : wheelChunk W 33792 128 = t33792 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t33920 : ℕ := 69733350251960580046982730722292013264775267252317
private theorem ht33920 : WheelRange W 33920 128 t33920 := by
  have h : wheelChunk W 33920 128 = t33920 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34048 : ℕ := 2142910408124400461081604807377312767393537103
private theorem ht34048 : WheelRange W 34048 128 t34048 := by
  have h : wheelChunk W 34048 128 = t34048 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34176 : ℕ := 3061286607687005333719135864334814275225515125589064711108338303
private theorem ht34176 : WheelRange W 34176 128 t34176 := by
  have h : wheelChunk W 34176 128 = t34176 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34304 : ℕ := 2712488609944260332694330890686481497519859194602525983
private theorem ht34304 : WheelRange W 34304 128 t34304 := by
  have h : wheelChunk W 34304 128 = t34304 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34432 : ℕ := 3382110685036574512111938601561008055213893240534018730922345749
private theorem ht34432 : WheelRange W 34432 128 t34432 := by
  have h : wheelChunk W 34432 128 = t34432 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34560 : ℕ := 103108206440950867478802758706769002754971819415417064622947
private theorem ht34560 : WheelRange W 34560 128 t34560 := by
  have h : wheelChunk W 34560 128 = t34560 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34688 : ℕ := 89097079744546146371640332235953098942626896052049
private theorem ht34688 : WheelRange W 34688 128 t34688 := by
  have h : wheelChunk W 34688 128 = t34688 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34816 : ℕ := 3237002569391661952885361502754239870520198975994333051
private theorem ht34816 : WheelRange W 34816 128 t34816 := by
  have h : wheelChunk W 34816 128 = t34816 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t34944 : ℕ := 2769263677929530863000047552891807722189496791
private theorem ht34944 : WheelRange W 34944 128 t34944 := by
  have h : wheelChunk W 34944 128 = t34944 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35072 : ℕ := 123755711188668123966990200740668800213630614095278600524349
private theorem ht35072 : WheelRange W 35072 128 t35072 := by
  have h : wheelChunk W 35072 128 = t35072 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35200 : ℕ := 130856993231638700677644267296052343769593932876429141968789
private theorem ht35200 : WheelRange W 35200 128 t35200 := by
  have h : wheelChunk W 35200 128 = t35200 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35328 : ℕ := 3874215976364051868121502685080573607237440416818789157
private theorem ht35328 : WheelRange W 35328 128 t35328 := by
  have h : wheelChunk W 35328 128 = t35328 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35456 : ℕ := 4040467843499776416191554168506560631372710400531010811
private theorem ht35456 : WheelRange W 35456 128 t35456 := by
  have h : wheelChunk W 35456 128 = t35456 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35584 : ℕ := 72772237325860181241308861421587
private theorem ht35584 : WheelRange W 35584 128 t35584 := by
  have h : wheelChunk W 35584 128 = t35584 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35712 : ℕ := 157809966505753149959229836875778496999469877284106102015527
private theorem ht35712 : WheelRange W 35712 128 t35712 := by
  have h : wheelChunk W 35712 128 = t35712 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35840 : ℕ := 127793409814500673893890292498775064204662496436593
private theorem ht35840 : WheelRange W 35840 128 t35840 := by
  have h : wheelChunk W 35840 128 = t35840 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t35968 : ℕ := 6190552840104085521942511439321827291893466493366226723408866521
private theorem ht35968 : WheelRange W 35968 128 t35968 := by
  have h : wheelChunk W 35968 128 = t35968 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36096 : ℕ := 137959931171575406399990188962880174741476338280487
private theorem ht36096 : WheelRange W 36096 128 t36096 := by
  have h : wheelChunk W 36096 128 = t36096 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36224 : ℕ := 189203315098795397838950203826086392686841614567476074451849
private theorem ht36224 : WheelRange W 36224 128 t36224 := by
  have h : wheelChunk W 36224 128 = t36224 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36352 : ℕ := 149972495773344987227979100413135965235675416787013
private theorem ht36352 : WheelRange W 36352 128 t36352 := by
  have h : wheelChunk W 36352 128 = t36352 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36480 : ℕ := 7599361421071575231472624325310871356006535678384057334054041129
private theorem ht36480 : WheelRange W 36480 128 t36480 := by
  have h : wheelChunk W 36480 128 = t36480 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36608 : ℕ := 5925485756766788264641245344474337548361846723637282993
private theorem ht36608 : WheelRange W 36608 128 t36608 := by
  have h : wheelChunk W 36608 128 = t36608 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36736 : ℕ := 8333967288040598757977475243788529025775290843049525457106940609
private theorem ht36736 : WheelRange W 36736 128 t36736 := by
  have h : wheelChunk W 36736 128 = t36736 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36864 : ℕ := 8745862163735236618653373112280412705175110432291339117316484743
private theorem ht36864 : WheelRange W 36864 128 t36864 := by
  have h : wheelChunk W 36864 128 = t36864 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t36992 : ℕ := 6683239987243664219036119014515319388416463343722985837
private theorem ht36992 : WheelRange W 36992 128 t36992 := by
  have h : wheelChunk W 36992 128 = t36992 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t37120 : ℕ := 188001092056033171217224566982274939385924883575239
private theorem ht37120 : WheelRange W 37120 128 t37120 := by
  have h : wheelChunk W 37120 128 = t37120 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t37248 : ℕ := 272558502416698060726362264511106434939314631552503646944979
private theorem ht37248 : WheelRange W 37248 128 t37248 := by
  have h : wheelChunk W 37248 128 = t37248 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t37376 : ℕ := 203084792546839153824005071925292948459166148608331
private theorem ht37376 : WheelRange W 37376 128 t37376 := by
  have h : wheelChunk W 37376 128 = t37376 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t37504 : ℕ := 15686907646144812722666262004236795405049102487544257865758627554830195163
private theorem ht37504 : WheelRange W 37504 128 t37504 := by
  have h : wheelChunk W 37504 128 = t37504 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t37632 : ℕ := 5767862781776779734417446356052443737392760023
private theorem ht37632 : WheelRange W 37632 128 t37632 := by
  have h : wheelChunk W 37632 128 = t37632 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t37760 : ℕ := 227083950340214828820002613623422612647241618432819
private theorem ht37760 : WheelRange W 37760 128 t37760 := by
  have h : wheelChunk W 37760 128 = t37760 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t37888 : ℕ := 8949467904912748206575758721542370692931605815809424839
private theorem ht37888 : WheelRange W 37888 128 t37888 := by
  have h : wheelChunk W 37888 128 = t37888 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38016 : ℕ := 115999379554452027895279606525381
private theorem ht38016 : WheelRange W 38016 128 t38016 := by
  have h : wheelChunk W 38016 128 = t38016 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38144 : ℕ := 368854957982070797798377005626976111440781966793854785304959
private theorem ht38144 : WheelRange W 38144 128 t38144 := by
  have h : wheelChunk W 38144 128 = t38144 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38272 : ℕ := 14753113423470742317818084972575451318457908536969212564066807041
private theorem ht38272 : WheelRange W 38272 128 t38272 := by
  have h : wheelChunk W 38272 128 = t38272 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38400 : ℕ := 124408481455489633809585202544071
private theorem ht38400 : WheelRange W 38400 128 t38400 := by
  have h : wheelChunk W 38400 128 = t38400 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38528 : ℕ := 422147050628390579665398156782567101062432694719774718751009
private theorem ht38528 : WheelRange W 38528 128 t38528 := by
  have h : wheelChunk W 38528 128 = t38528 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38656 : ℕ := 658790670737582357123809491706717650174422929520660095843057076149177
private theorem ht38656 : WheelRange W 38656 128 t38656 := by
  have h : wheelChunk W 38656 128 = t38656 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38784 : ℕ := 304165137936383645921378217922122372361625137319783
private theorem ht38784 : WheelRange W 38784 128 t38784 := by
  have h : wheelChunk W 38784 128 = t38784 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t38912 : ℕ := 314144622438094235105890734105628413832277298305947
private theorem ht38912 : WheelRange W 38912 128 t38912 := by
  have h : wheelChunk W 38912 128 = t38912 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39040 : ℕ := 764995146147290123349116347642488906821822182419433225292717318154113
private theorem ht39040 : WheelRange W 39040 128 t39040 := by
  have h : wheelChunk W 39040 128 = t39040 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39168 : ℕ := 13269811258116773023573502754059184482855436512601099851
private theorem ht39168 : WheelRange W 39168 128 t39168 := by
  have h : wheelChunk W 39168 128 = t39168 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39296 : ℕ := 21404444679673583842526983018859462898301229750272417775063179391
private theorem ht39296 : WheelRange W 39296 128 t39296 := by
  have h : wheelChunk W 39296 128 = t39296 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39424 : ℕ := 364573600811338116166382411353202746710249532771351
private theorem ht39424 : WheelRange W 39424 128 t39424 := by
  have h : wheelChunk W 39424 128 = t39424 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39552 : ℕ := 378088857253953100754478377550848187432823385942731
private theorem ht39552 : WheelRange W 39552 128 t39552 := by
  have h : wheelChunk W 39552 128 = t39552 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39680 : ℕ := 391369302942049761129877818148672069458574763494433
private theorem ht39680 : WheelRange W 39680 128 t39680 := by
  have h : wheelChunk W 39680 128 = t39680 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39808 : ℕ := 25576862014091485607269570760604716479230836730157205094286279813
private theorem ht39808 : WheelRange W 39808 128 t39808 := by
  have h : wheelChunk W 39808 128 = t39808 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t39936 : ℕ := 16778810225672743922729589109493626801920209204857589909
private theorem ht39936 : WheelRange W 39936 128 t39936 := by
  have h : wheelChunk W 39936 128 = t39936 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t40064 : ℕ := 701412989627091553709541413873197930699856907015328879088443
private theorem ht40064 : WheelRange W 40064 128 t40064 := by
  have h : wheelChunk W 40064 128 = t40064 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t40192 : ℕ := 277035704581406355928152839947286947491421
private theorem ht40192 : WheelRange W 40192 128 t40192 := by
  have h : wheelChunk W 40192 128 = t40192 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t40320 : ℕ := 286071043865598089662268531731183148710279
private theorem ht40320 : WheelRange W 40320 128 t40320 := by
  have h : wheelChunk W 40320 128 = t40320 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t40448 : ℕ := 19512672038724520684078239769842525421362013616262151457
private theorem ht40448 : WheelRange W 40448 128 t40448 := by
  have h : wheelChunk W 40448 128 = t40448 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t40576 : ℕ := 498328033775105030164842084427781905493498796878347
private theorem ht40576 : WheelRange W 40576 128 t40576 := by
  have h : wheelChunk W 40576 128 = t40576 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t40704 : ℕ := 21154716156834390064168912005982093936908066261894773441
private theorem ht40704 : WheelRange W 40704 128 t40704 := by
  have h : wheelChunk W 40704 128 = t40704 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t40832 : ℕ := 893281470270818071003039654016914974665090064748505228116151
private theorem ht40832 : WheelRange W 40832 128 t40832 := by
  have h : wheelChunk W 40832 128 = t40832 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def m32768w256 := t32768*t32896
private theorem hm32768w256 : WheelRange W 32768 256 m32768w256 := join_wheel (wl:=128) (wr:=128) ht32768 ht32896
private def m33024w256 := t33024*t33152
private theorem hm33024w256 : WheelRange W 33024 256 m33024w256 := join_wheel (wl:=128) (wr:=128) ht33024 ht33152
private def m33280w256 := t33280*t33408
private theorem hm33280w256 : WheelRange W 33280 256 m33280w256 := join_wheel (wl:=128) (wr:=128) ht33280 ht33408
private def m33536w256 := t33536*t33664
private theorem hm33536w256 : WheelRange W 33536 256 m33536w256 := join_wheel (wl:=128) (wr:=128) ht33536 ht33664
private def m33792w256 := t33792*t33920
private theorem hm33792w256 : WheelRange W 33792 256 m33792w256 := join_wheel (wl:=128) (wr:=128) ht33792 ht33920
private def m34048w256 := t34048*t34176
private theorem hm34048w256 : WheelRange W 34048 256 m34048w256 := join_wheel (wl:=128) (wr:=128) ht34048 ht34176
private def m34304w256 := t34304*t34432
private theorem hm34304w256 : WheelRange W 34304 256 m34304w256 := join_wheel (wl:=128) (wr:=128) ht34304 ht34432
private def m34560w256 := t34560*t34688
private theorem hm34560w256 : WheelRange W 34560 256 m34560w256 := join_wheel (wl:=128) (wr:=128) ht34560 ht34688
private def m34816w256 := t34816*t34944
private theorem hm34816w256 : WheelRange W 34816 256 m34816w256 := join_wheel (wl:=128) (wr:=128) ht34816 ht34944
private def m35072w256 := t35072*t35200
private theorem hm35072w256 : WheelRange W 35072 256 m35072w256 := join_wheel (wl:=128) (wr:=128) ht35072 ht35200
private def m35328w256 := t35328*t35456
private theorem hm35328w256 : WheelRange W 35328 256 m35328w256 := join_wheel (wl:=128) (wr:=128) ht35328 ht35456
private def m35584w256 := t35584*t35712
private theorem hm35584w256 : WheelRange W 35584 256 m35584w256 := join_wheel (wl:=128) (wr:=128) ht35584 ht35712
private def m35840w256 := t35840*t35968
private theorem hm35840w256 : WheelRange W 35840 256 m35840w256 := join_wheel (wl:=128) (wr:=128) ht35840 ht35968
private def m36096w256 := t36096*t36224
private theorem hm36096w256 : WheelRange W 36096 256 m36096w256 := join_wheel (wl:=128) (wr:=128) ht36096 ht36224
private def m36352w256 := t36352*t36480
private theorem hm36352w256 : WheelRange W 36352 256 m36352w256 := join_wheel (wl:=128) (wr:=128) ht36352 ht36480
private def m36608w256 := t36608*t36736
private theorem hm36608w256 : WheelRange W 36608 256 m36608w256 := join_wheel (wl:=128) (wr:=128) ht36608 ht36736
private def m36864w256 := t36864*t36992
private theorem hm36864w256 : WheelRange W 36864 256 m36864w256 := join_wheel (wl:=128) (wr:=128) ht36864 ht36992
private def m37120w256 := t37120*t37248
private theorem hm37120w256 : WheelRange W 37120 256 m37120w256 := join_wheel (wl:=128) (wr:=128) ht37120 ht37248
private def m37376w256 := t37376*t37504
private theorem hm37376w256 : WheelRange W 37376 256 m37376w256 := join_wheel (wl:=128) (wr:=128) ht37376 ht37504
private def m37632w256 := t37632*t37760
private theorem hm37632w256 : WheelRange W 37632 256 m37632w256 := join_wheel (wl:=128) (wr:=128) ht37632 ht37760
private def m37888w256 := t37888*t38016
private theorem hm37888w256 : WheelRange W 37888 256 m37888w256 := join_wheel (wl:=128) (wr:=128) ht37888 ht38016
private def m38144w256 := t38144*t38272
private theorem hm38144w256 : WheelRange W 38144 256 m38144w256 := join_wheel (wl:=128) (wr:=128) ht38144 ht38272
private def m38400w256 := t38400*t38528
private theorem hm38400w256 : WheelRange W 38400 256 m38400w256 := join_wheel (wl:=128) (wr:=128) ht38400 ht38528
private def m38656w256 := t38656*t38784
private theorem hm38656w256 : WheelRange W 38656 256 m38656w256 := join_wheel (wl:=128) (wr:=128) ht38656 ht38784
private def m38912w256 := t38912*t39040
private theorem hm38912w256 : WheelRange W 38912 256 m38912w256 := join_wheel (wl:=128) (wr:=128) ht38912 ht39040
private def m39168w256 := t39168*t39296
private theorem hm39168w256 : WheelRange W 39168 256 m39168w256 := join_wheel (wl:=128) (wr:=128) ht39168 ht39296
private def m39424w256 := t39424*t39552
private theorem hm39424w256 : WheelRange W 39424 256 m39424w256 := join_wheel (wl:=128) (wr:=128) ht39424 ht39552
private def m39680w256 := t39680*t39808
private theorem hm39680w256 : WheelRange W 39680 256 m39680w256 := join_wheel (wl:=128) (wr:=128) ht39680 ht39808
private def m39936w256 := t39936*t40064
private theorem hm39936w256 : WheelRange W 39936 256 m39936w256 := join_wheel (wl:=128) (wr:=128) ht39936 ht40064
private def m40192w256 := t40192*t40320
private theorem hm40192w256 : WheelRange W 40192 256 m40192w256 := join_wheel (wl:=128) (wr:=128) ht40192 ht40320
private def m40448w256 := t40448*t40576
private theorem hm40448w256 : WheelRange W 40448 256 m40448w256 := join_wheel (wl:=128) (wr:=128) ht40448 ht40576
private def m40704w256 := t40704*t40832
private theorem hm40704w256 : WheelRange W 40704 256 m40704w256 := join_wheel (wl:=128) (wr:=128) ht40704 ht40832
private def m32768w512 := m32768w256*m33024w256
private theorem hm32768w512 : WheelRange W 32768 512 m32768w512 := join_wheel (wl:=256) (wr:=256) hm32768w256 hm33024w256
private def m33280w512 := m33280w256*m33536w256
private theorem hm33280w512 : WheelRange W 33280 512 m33280w512 := join_wheel (wl:=256) (wr:=256) hm33280w256 hm33536w256
private def m33792w512 := m33792w256*m34048w256
private theorem hm33792w512 : WheelRange W 33792 512 m33792w512 := join_wheel (wl:=256) (wr:=256) hm33792w256 hm34048w256
private def m34304w512 := m34304w256*m34560w256
private theorem hm34304w512 : WheelRange W 34304 512 m34304w512 := join_wheel (wl:=256) (wr:=256) hm34304w256 hm34560w256
private def m34816w512 := m34816w256*m35072w256
private theorem hm34816w512 : WheelRange W 34816 512 m34816w512 := join_wheel (wl:=256) (wr:=256) hm34816w256 hm35072w256
private def m35328w512 := m35328w256*m35584w256
private theorem hm35328w512 : WheelRange W 35328 512 m35328w512 := join_wheel (wl:=256) (wr:=256) hm35328w256 hm35584w256
private def m35840w512 := m35840w256*m36096w256
private theorem hm35840w512 : WheelRange W 35840 512 m35840w512 := join_wheel (wl:=256) (wr:=256) hm35840w256 hm36096w256
private def m36352w512 := m36352w256*m36608w256
private theorem hm36352w512 : WheelRange W 36352 512 m36352w512 := join_wheel (wl:=256) (wr:=256) hm36352w256 hm36608w256
private def m36864w512 := m36864w256*m37120w256
private theorem hm36864w512 : WheelRange W 36864 512 m36864w512 := join_wheel (wl:=256) (wr:=256) hm36864w256 hm37120w256
private def m37376w512 := m37376w256*m37632w256
private theorem hm37376w512 : WheelRange W 37376 512 m37376w512 := join_wheel (wl:=256) (wr:=256) hm37376w256 hm37632w256
private def m37888w512 := m37888w256*m38144w256
private theorem hm37888w512 : WheelRange W 37888 512 m37888w512 := join_wheel (wl:=256) (wr:=256) hm37888w256 hm38144w256
private def m38400w512 := m38400w256*m38656w256
private theorem hm38400w512 : WheelRange W 38400 512 m38400w512 := join_wheel (wl:=256) (wr:=256) hm38400w256 hm38656w256
private def m38912w512 := m38912w256*m39168w256
private theorem hm38912w512 : WheelRange W 38912 512 m38912w512 := join_wheel (wl:=256) (wr:=256) hm38912w256 hm39168w256
private def m39424w512 := m39424w256*m39680w256
private theorem hm39424w512 : WheelRange W 39424 512 m39424w512 := join_wheel (wl:=256) (wr:=256) hm39424w256 hm39680w256
private def m39936w512 := m39936w256*m40192w256
private theorem hm39936w512 : WheelRange W 39936 512 m39936w512 := join_wheel (wl:=256) (wr:=256) hm39936w256 hm40192w256
private def m40448w512 := m40448w256*m40704w256
private theorem hm40448w512 : WheelRange W 40448 512 m40448w512 := join_wheel (wl:=256) (wr:=256) hm40448w256 hm40704w256
private def m32768w1024 := m32768w512*m33280w512
private theorem hm32768w1024 : WheelRange W 32768 1024 m32768w1024 := join_wheel (wl:=512) (wr:=512) hm32768w512 hm33280w512
private def m33792w1024 := m33792w512*m34304w512
private theorem hm33792w1024 : WheelRange W 33792 1024 m33792w1024 := join_wheel (wl:=512) (wr:=512) hm33792w512 hm34304w512
private def m34816w1024 := m34816w512*m35328w512
private theorem hm34816w1024 : WheelRange W 34816 1024 m34816w1024 := join_wheel (wl:=512) (wr:=512) hm34816w512 hm35328w512
private def m35840w1024 := m35840w512*m36352w512
private theorem hm35840w1024 : WheelRange W 35840 1024 m35840w1024 := join_wheel (wl:=512) (wr:=512) hm35840w512 hm36352w512
private def m36864w1024 := m36864w512*m37376w512
private theorem hm36864w1024 : WheelRange W 36864 1024 m36864w1024 := join_wheel (wl:=512) (wr:=512) hm36864w512 hm37376w512
private def m37888w1024 := m37888w512*m38400w512
private theorem hm37888w1024 : WheelRange W 37888 1024 m37888w1024 := join_wheel (wl:=512) (wr:=512) hm37888w512 hm38400w512
private def m38912w1024 := m38912w512*m39424w512
private theorem hm38912w1024 : WheelRange W 38912 1024 m38912w1024 := join_wheel (wl:=512) (wr:=512) hm38912w512 hm39424w512
private def m39936w1024 := m39936w512*m40448w512
private theorem hm39936w1024 : WheelRange W 39936 1024 m39936w1024 := join_wheel (wl:=512) (wr:=512) hm39936w512 hm40448w512
private def m32768w2048 := m32768w1024*m33792w1024
private theorem hm32768w2048 : WheelRange W 32768 2048 m32768w2048 := join_wheel (wl:=1024) (wr:=1024) hm32768w1024 hm33792w1024
private def m34816w2048 := m34816w1024*m35840w1024
private theorem hm34816w2048 : WheelRange W 34816 2048 m34816w2048 := join_wheel (wl:=1024) (wr:=1024) hm34816w1024 hm35840w1024
private def m36864w2048 := m36864w1024*m37888w1024
private theorem hm36864w2048 : WheelRange W 36864 2048 m36864w2048 := join_wheel (wl:=1024) (wr:=1024) hm36864w1024 hm37888w1024
private def m38912w2048 := m38912w1024*m39936w1024
private theorem hm38912w2048 : WheelRange W 38912 2048 m38912w2048 := join_wheel (wl:=1024) (wr:=1024) hm38912w1024 hm39936w1024
private def m32768w4096 := m32768w2048*m34816w2048
private theorem hm32768w4096 : WheelRange W 32768 4096 m32768w4096 := join_wheel (wl:=2048) (wr:=2048) hm32768w2048 hm34816w2048
private def m36864w4096 := m36864w2048*m38912w2048
private theorem hm36864w4096 : WheelRange W 36864 4096 m36864w4096 := join_wheel (wl:=2048) (wr:=2048) hm36864w2048 hm38912w2048
private def m32768w8192 := m32768w4096*m36864w4096
private theorem hm32768w8192 : WheelRange W 32768 8192 m32768w8192 := join_wheel (wl:=4096) (wr:=4096) hm32768w4096 hm36864w4096
def value : ℕ := m32768w8192
theorem sound : WheelRange 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 32768 8192 value := hm32768w8192
end R32S0Four.WheelData.WheelBlock04
