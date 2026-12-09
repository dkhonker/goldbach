import WheelBank
namespace R32S0Four.WheelData.WheelBlock02
private def W : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230
private def t16384 : ℕ := 392582239052205598537316104219703193825335458537379
private theorem ht16384 : WheelRange W 16384 128 t16384 := by
  have h : wheelChunk W 16384 128 = t16384 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t16512 : ℕ := 431051804037979563490389018253030263680143201761607
private theorem ht16512 : WheelRange W 16512 128 t16512 := by
  have h : wheelChunk W 16512 128 = t16512 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t16640 : ℕ := 131349981095890270283332990173502137100969890383405829162559
private theorem ht16640 : WheelRange W 16640 128 t16640 := by
  have h : wheelChunk W 16640 128 = t16640 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t16768 : ℕ := 1839072529622824768617220731252366629763941
private theorem ht16768 : WheelRange W 16768 128 t16768 := by
  have h : wheelChunk W 16768 128 = t16768 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t16896 : ℕ := 162506715945635158863831104448896450558198982452025726922417
private theorem ht16896 : WheelRange W 16896 128 t16896 := by
  have h : wheelChunk W 16896 128 = t16896 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17024 : ℕ := 10492500544192040251922974100227739735555930777552187619
private theorem ht17024 : WheelRange W 17024 128 t17024 := by
  have h : wheelChunk W 17024 128 = t17024 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17152 : ℕ := 39056197408701378950177820161063732367389832257
private theorem ht17152 : WheelRange W 17152 128 t17152 := by
  have h : wheelChunk W 17152 128 = t17152 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17280 : ℕ := 67270557990409220095355100044991180990508498066041380099637457113599
private theorem ht17280 : WheelRange W 17280 128 t17280 := by
  have h : wheelChunk W 17280 128 = t17280 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17408 : ℕ := 246401524099684438434122147722849764484387174535802269257021
private theorem ht17408 : WheelRange W 17408 128 t17408 := by
  have h : wheelChunk W 17408 128 = t17408 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17536 : ℕ := 15514578256097232686238105732599016576355863887802112147
private theorem ht17536 : WheelRange W 17536 128 t17536 := by
  have h : wheelChunk W 17536 128 = t17536 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17664 : ℕ := 17155344121044171080525572889164590883970935994408097151
private theorem ht17664 : WheelRange W 17664 128 t17664 := by
  have h : wheelChunk W 17664 128 = t17664 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17792 : ℕ := 59172741406457562800790913229220613040767876037
private theorem ht17792 : WheelRange W 17792 128 t17792 := by
  have h : wheelChunk W 17792 128 = t17792 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t17920 : ℕ := 6626323856806620599971112609277054136434619958969679970427472827
private theorem ht17920 : WheelRange W 17920 128 t17920 := by
  have h : wheelChunk W 17920 128 = t17920 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18048 : ℕ := 407814538694549995926659734940248135391527283925771963356687
private theorem ht18048 : WheelRange W 18048 128 t18048 := by
  have h : wheelChunk W 18048 128 = t18048 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18176 : ℕ := 8225185978875395725864383511342668509165036278249011051729354421
private theorem ht18176 : WheelRange W 18176 128 t18176 := by
  have h : wheelChunk W 18176 128 = t18176 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18304 : ℕ := 26978519292818353936406446409103040548848838528136311797
private theorem ht18304 : WheelRange W 18304 128 t18304 := by
  have h : wheelChunk W 18304 128 = t18304 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18432 : ℕ := 10096158745433084288729075532872476372516163965103550309229999481
private theorem ht18432 : WheelRange W 18432 128 t18432 := by
  have h : wheelChunk W 18432 128 = t18432 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18560 : ℕ := 14501616404257758793780095000346813
private theorem ht18560 : WheelRange W 18560 128 t18560 := by
  have h : wheelChunk W 18560 128 = t18560 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18688 : ℕ := 35413422668325997434624911850786620548815883034866325069
private theorem ht18688 : WheelRange W 18688 128 t18688 := by
  have h : wheelChunk W 18688 128 = t18688 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18816 : ℕ := 16217711648184614534025346922841959
private theorem ht18816 : WheelRange W 18816 128 t18816 := by
  have h : wheelChunk W 18816 128 = t18816 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t18944 : ℕ := 116911546661234185429951232444186780829262584571
private theorem ht18944 : WheelRange W 18944 128 t18944 := by
  have h : wheelChunk W 18944 128 = t18944 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19072 : ℕ := 125396859509418748215326913022782260981963515403
private theorem ht19072 : WheelRange W 19072 128 t19072 := by
  have h : wheelChunk W 19072 128 = t19072 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19200 : ℕ := 963638103150199074037357980525111217641827069540291639066927
private theorem ht19200 : WheelRange W 19200 128 t19200 := by
  have h : wheelChunk W 19200 128 = t19200 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19328 : ℕ := 20841100921952555363050423943488855935593992009602142448294988803
private theorem ht19328 : WheelRange W 19328 128 t19328 := by
  have h : wheelChunk W 19328 128 = t19328 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19456 : ℕ := 8643573026011860066378763998001883130763581481319711194604301675974879567
private theorem ht19456 : WheelRange W 19456 128 t19456 := by
  have h : wheelChunk W 19456 128 = t19456 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19584 : ℕ := 438842559629366186954737297798655781971
private theorem ht19584 : WheelRange W 19584 128 t19584 := by
  have h : wheelChunk W 19584 128 = t19584 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19712 : ℕ := 3560066839531783392802453890497549464650425151533717
private theorem ht19712 : WheelRange W 19712 128 t19712 := by
  have h : wheelChunk W 19712 128 = t19712 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19840 : ℕ := 1528393518099793549040091564273961600826644386814792353477397
private theorem ht19840 : WheelRange W 19840 128 t19840 := by
  have h : wheelChunk W 19840 128 = t19840 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t19968 : ℕ := 1666272329466467502608517257775155426892072426235322094424541
private theorem ht19968 : WheelRange W 19968 128 t19968 := by
  have h : wheelChunk W 19968 128 = t19968 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20096 : ℕ := 36640837127458975680266816593307250634523636863734206711961526177
private theorem ht20096 : WheelRange W 20096 128 t20096 := by
  have h : wheelChunk W 20096 128 = t20096 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20224 : ℕ := 4872584081077777611481844168304995868368242849609447
private theorem ht20224 : WheelRange W 20224 128 t20224 := by
  have h : wheelChunk W 20224 128 = t20224 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20352 : ℕ := 2173247541455929925255197532370029653601128925178446870783939
private theorem ht20352 : WheelRange W 20352 128 t20352 := by
  have h : wheelChunk W 20352 128 = t20352 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20480 : ℕ := 274682416357438482787376232098821418335518402889
private theorem ht20480 : WheelRange W 20480 128 t20480 := by
  have h : wheelChunk W 20480 128 = t20480 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20608 : ℕ := 295104598110560766028879804518017341107308019367
private theorem ht20608 : WheelRange W 20608 128 t20608 := by
  have h : wheelChunk W 20608 128 = t20608 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20736 : ℕ := 6496797552758269562755701130747259255174477415759539
private theorem ht20736 : WheelRange W 20736 128 t20736 := by
  have h : wheelChunk W 20736 128 = t20736 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20864 : ℕ := 3086847303494491461555795010295025465996433082211584759449147
private theorem ht20864 : WheelRange W 20864 128 t20864 := by
  have h : wheelChunk W 20864 128 = t20864 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t20992 : ℕ := 158934107967231383898400120643760865662560559599526025463
private theorem ht20992 : WheelRange W 20992 128 t20992 := by
  have h : wheelChunk W 20992 128 = t20992 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t21120 : ℕ := 77413919568537019259917673922228917638933680094851043455162792427
private theorem ht21120 : WheelRange W 21120 128 t21120 := by
  have h : wheelChunk W 21120 128 = t21120 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t21248 : ℕ := 906207667383988524798972076214910018341
private theorem ht21248 : WheelRange W 21248 128 t21248 := by
  have h : wheelChunk W 21248 128 = t21248 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t21376 : ℕ := 1990358915227452326952921123187095816088235393448582504202843084778413
private theorem ht21376 : WheelRange W 21376 128 t21376 := by
  have h : wheelChunk W 21376 128 = t21376 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t21504 : ℕ := 2197028438737085891212386522675401274145763323949095904829736488992281
private theorem ht21504 : WheelRange W 21504 128 t21504 := by
  have h : wheelChunk W 21504 128 = t21504 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t21632 : ℕ := 10921171132686858668063038497817862820208009697090747
private theorem ht21632 : WheelRange W 21632 128 t21632 := by
  have h : wheelChunk W 21632 128 = t21632 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t21760 : ℕ := 5569153984577728848066704568348721661304696444401894621934919
private theorem ht21760 : WheelRange W 21760 128 t21760 := by
  have h : wheelChunk W 21760 128 = t21760 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t21888 : ℕ := 572597737490712032381907482487606686718557894777
private theorem ht21888 : WheelRange W 21888 128 t21888 := by
  have h : wheelChunk W 21888 128 = t21888 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22016 : ℕ := 3187898427405149161595092860973606745926621700088119059433345509186309
private theorem ht22016 : WheelRange W 22016 128 t22016 := by
  have h : wheelChunk W 22016 128 = t22016 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22144 : ℕ := 644739594360785160983000761774363470069894969577
private theorem ht22144 : WheelRange W 22144 128 t22144 := by
  have h : wheelChunk W 22144 128 = t22144 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22272 : ℕ := 7660118616305724300249435317864068408145106859931718284476669
private theorem ht22272 : WheelRange W 22272 128 t22272 := by
  have h : wheelChunk W 22272 128 = t22272 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22400 : ℕ := 32706566863943782964390561073709319776178999
private theorem ht22400 : WheelRange W 22400 128 t22400 := by
  have h : wheelChunk W 22400 128 = t22400 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22528 : ℕ := 9027082165763706881115428878562351113797429130698825518209621
private theorem ht22528 : WheelRange W 22528 128 t22528 := by
  have h : wheelChunk W 22528 128 = t22528 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22656 : ℕ := 222554522085083046088743047045756339809519999952478008655076893683
private theorem ht22656 : WheelRange W 22656 128 t22656 := by
  have h : wheelChunk W 22656 128 = t22656 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22784 : ℕ := 886667400561211101150054859459219670587054578569
private theorem ht22784 : WheelRange W 22784 128 t22784 := by
  have h : wheelChunk W 22784 128 = t22784 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t22912 : ℕ := 11511239691732837194099278456955704668369001271786740211762509
private theorem ht22912 : WheelRange W 22912 128 t22912 := by
  have h : wheelChunk W 22912 128 = t22912 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23040 : ℕ := 12280179145633985524433060157755280358378198081069516663718723
private theorem ht23040 : WheelRange W 23040 128 t23040 := by
  have h : wheelChunk W 23040 128 = t23040 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23168 : ℕ := 24716884913016872935752650859000696531072965990187043
private theorem ht23168 : WheelRange W 23168 128 t23168 := by
  have h : wheelChunk W 23168 128 = t23168 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23296 : ℕ := 1124560501519006741326344298476002649522216727767
private theorem ht23296 : WheelRange W 23296 128 t23296 := by
  have h : wheelChunk W 23296 128 = t23296 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23424 : ℕ := 51304415496995320529645888929895752275918059
private theorem ht23424 : WheelRange W 23424 128 t23424 := by
  have h : wheelChunk W 23424 128 = t23424 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23552 : ℕ := 220614062782459660628457901194736677543424823207681616937288707902977632409
private theorem ht23552 : WheelRange W 23552 128 t23552 := by
  have h : wheelChunk W 23552 128 = t23552 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23680 : ℕ := 32166917566964103170025091726891304499862379455761679
private theorem ht23680 : WheelRange W 23680 128 t23680 := by
  have h : wheelChunk W 23680 128 = t23680 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23808 : ℕ := 11119969500248610894025116638582178862190701910270649190891979013122191
private theorem ht23808 : WheelRange W 23808 128 t23808 := by
  have h : wheelChunk W 23808 128 = t23808 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t23936 : ℕ := 880541265170922230569829591928723797144467715811100204619
private theorem ht23936 : WheelRange W 23936 128 t23936 := by
  have h : wheelChunk W 23936 128 = t23936 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t24064 : ℕ := 13123990649141504616406364773731836554477632490290758973131318793616559
private theorem ht24064 : WheelRange W 24064 128 t24064 := by
  have h : wheelChunk W 24064 128 = t24064 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t24192 : ℕ := 2892498023815652728619210185326259087027
private theorem ht24192 : WheelRange W 24192 128 t24192 := by
  have h : wheelChunk W 24192 128 = t24192 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t24320 : ℕ := 1081293015133011715279279081741416699176208288303253261037
private theorem ht24320 : WheelRange W 24320 128 t24320 := by
  have h : wheelChunk W 24320 128 = t24320 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t24448 : ℕ := 1922911923392195959191976460556003003826413728603
private theorem ht24448 : WheelRange W 24448 128 t24448 := by
  have h : wheelChunk W 24448 128 = t24448 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def m16384w256 := t16384*t16512
private theorem hm16384w256 : WheelRange W 16384 256 m16384w256 := join_wheel (wl:=128) (wr:=128) ht16384 ht16512
private def m16640w256 := t16640*t16768
private theorem hm16640w256 : WheelRange W 16640 256 m16640w256 := join_wheel (wl:=128) (wr:=128) ht16640 ht16768
private def m16896w256 := t16896*t17024
private theorem hm16896w256 : WheelRange W 16896 256 m16896w256 := join_wheel (wl:=128) (wr:=128) ht16896 ht17024
private def m17152w256 := t17152*t17280
private theorem hm17152w256 : WheelRange W 17152 256 m17152w256 := join_wheel (wl:=128) (wr:=128) ht17152 ht17280
private def m17408w256 := t17408*t17536
private theorem hm17408w256 : WheelRange W 17408 256 m17408w256 := join_wheel (wl:=128) (wr:=128) ht17408 ht17536
private def m17664w256 := t17664*t17792
private theorem hm17664w256 : WheelRange W 17664 256 m17664w256 := join_wheel (wl:=128) (wr:=128) ht17664 ht17792
private def m17920w256 := t17920*t18048
private theorem hm17920w256 : WheelRange W 17920 256 m17920w256 := join_wheel (wl:=128) (wr:=128) ht17920 ht18048
private def m18176w256 := t18176*t18304
private theorem hm18176w256 : WheelRange W 18176 256 m18176w256 := join_wheel (wl:=128) (wr:=128) ht18176 ht18304
private def m18432w256 := t18432*t18560
private theorem hm18432w256 : WheelRange W 18432 256 m18432w256 := join_wheel (wl:=128) (wr:=128) ht18432 ht18560
private def m18688w256 := t18688*t18816
private theorem hm18688w256 : WheelRange W 18688 256 m18688w256 := join_wheel (wl:=128) (wr:=128) ht18688 ht18816
private def m18944w256 := t18944*t19072
private theorem hm18944w256 : WheelRange W 18944 256 m18944w256 := join_wheel (wl:=128) (wr:=128) ht18944 ht19072
private def m19200w256 := t19200*t19328
private theorem hm19200w256 : WheelRange W 19200 256 m19200w256 := join_wheel (wl:=128) (wr:=128) ht19200 ht19328
private def m19456w256 := t19456*t19584
private theorem hm19456w256 : WheelRange W 19456 256 m19456w256 := join_wheel (wl:=128) (wr:=128) ht19456 ht19584
private def m19712w256 := t19712*t19840
private theorem hm19712w256 : WheelRange W 19712 256 m19712w256 := join_wheel (wl:=128) (wr:=128) ht19712 ht19840
private def m19968w256 := t19968*t20096
private theorem hm19968w256 : WheelRange W 19968 256 m19968w256 := join_wheel (wl:=128) (wr:=128) ht19968 ht20096
private def m20224w256 := t20224*t20352
private theorem hm20224w256 : WheelRange W 20224 256 m20224w256 := join_wheel (wl:=128) (wr:=128) ht20224 ht20352
private def m20480w256 := t20480*t20608
private theorem hm20480w256 : WheelRange W 20480 256 m20480w256 := join_wheel (wl:=128) (wr:=128) ht20480 ht20608
private def m20736w256 := t20736*t20864
private theorem hm20736w256 : WheelRange W 20736 256 m20736w256 := join_wheel (wl:=128) (wr:=128) ht20736 ht20864
private def m20992w256 := t20992*t21120
private theorem hm20992w256 : WheelRange W 20992 256 m20992w256 := join_wheel (wl:=128) (wr:=128) ht20992 ht21120
private def m21248w256 := t21248*t21376
private theorem hm21248w256 : WheelRange W 21248 256 m21248w256 := join_wheel (wl:=128) (wr:=128) ht21248 ht21376
private def m21504w256 := t21504*t21632
private theorem hm21504w256 : WheelRange W 21504 256 m21504w256 := join_wheel (wl:=128) (wr:=128) ht21504 ht21632
private def m21760w256 := t21760*t21888
private theorem hm21760w256 : WheelRange W 21760 256 m21760w256 := join_wheel (wl:=128) (wr:=128) ht21760 ht21888
private def m22016w256 := t22016*t22144
private theorem hm22016w256 : WheelRange W 22016 256 m22016w256 := join_wheel (wl:=128) (wr:=128) ht22016 ht22144
private def m22272w256 := t22272*t22400
private theorem hm22272w256 : WheelRange W 22272 256 m22272w256 := join_wheel (wl:=128) (wr:=128) ht22272 ht22400
private def m22528w256 := t22528*t22656
private theorem hm22528w256 : WheelRange W 22528 256 m22528w256 := join_wheel (wl:=128) (wr:=128) ht22528 ht22656
private def m22784w256 := t22784*t22912
private theorem hm22784w256 : WheelRange W 22784 256 m22784w256 := join_wheel (wl:=128) (wr:=128) ht22784 ht22912
private def m23040w256 := t23040*t23168
private theorem hm23040w256 : WheelRange W 23040 256 m23040w256 := join_wheel (wl:=128) (wr:=128) ht23040 ht23168
private def m23296w256 := t23296*t23424
private theorem hm23296w256 : WheelRange W 23296 256 m23296w256 := join_wheel (wl:=128) (wr:=128) ht23296 ht23424
private def m23552w256 := t23552*t23680
private theorem hm23552w256 : WheelRange W 23552 256 m23552w256 := join_wheel (wl:=128) (wr:=128) ht23552 ht23680
private def m23808w256 := t23808*t23936
private theorem hm23808w256 : WheelRange W 23808 256 m23808w256 := join_wheel (wl:=128) (wr:=128) ht23808 ht23936
private def m24064w256 := t24064*t24192
private theorem hm24064w256 : WheelRange W 24064 256 m24064w256 := join_wheel (wl:=128) (wr:=128) ht24064 ht24192
private def m24320w256 := t24320*t24448
private theorem hm24320w256 : WheelRange W 24320 256 m24320w256 := join_wheel (wl:=128) (wr:=128) ht24320 ht24448
private def m16384w512 := m16384w256*m16640w256
private theorem hm16384w512 : WheelRange W 16384 512 m16384w512 := join_wheel (wl:=256) (wr:=256) hm16384w256 hm16640w256
private def m16896w512 := m16896w256*m17152w256
private theorem hm16896w512 : WheelRange W 16896 512 m16896w512 := join_wheel (wl:=256) (wr:=256) hm16896w256 hm17152w256
private def m17408w512 := m17408w256*m17664w256
private theorem hm17408w512 : WheelRange W 17408 512 m17408w512 := join_wheel (wl:=256) (wr:=256) hm17408w256 hm17664w256
private def m17920w512 := m17920w256*m18176w256
private theorem hm17920w512 : WheelRange W 17920 512 m17920w512 := join_wheel (wl:=256) (wr:=256) hm17920w256 hm18176w256
private def m18432w512 := m18432w256*m18688w256
private theorem hm18432w512 : WheelRange W 18432 512 m18432w512 := join_wheel (wl:=256) (wr:=256) hm18432w256 hm18688w256
private def m18944w512 := m18944w256*m19200w256
private theorem hm18944w512 : WheelRange W 18944 512 m18944w512 := join_wheel (wl:=256) (wr:=256) hm18944w256 hm19200w256
private def m19456w512 := m19456w256*m19712w256
private theorem hm19456w512 : WheelRange W 19456 512 m19456w512 := join_wheel (wl:=256) (wr:=256) hm19456w256 hm19712w256
private def m19968w512 := m19968w256*m20224w256
private theorem hm19968w512 : WheelRange W 19968 512 m19968w512 := join_wheel (wl:=256) (wr:=256) hm19968w256 hm20224w256
private def m20480w512 := m20480w256*m20736w256
private theorem hm20480w512 : WheelRange W 20480 512 m20480w512 := join_wheel (wl:=256) (wr:=256) hm20480w256 hm20736w256
private def m20992w512 := m20992w256*m21248w256
private theorem hm20992w512 : WheelRange W 20992 512 m20992w512 := join_wheel (wl:=256) (wr:=256) hm20992w256 hm21248w256
private def m21504w512 := m21504w256*m21760w256
private theorem hm21504w512 : WheelRange W 21504 512 m21504w512 := join_wheel (wl:=256) (wr:=256) hm21504w256 hm21760w256
private def m22016w512 := m22016w256*m22272w256
private theorem hm22016w512 : WheelRange W 22016 512 m22016w512 := join_wheel (wl:=256) (wr:=256) hm22016w256 hm22272w256
private def m22528w512 := m22528w256*m22784w256
private theorem hm22528w512 : WheelRange W 22528 512 m22528w512 := join_wheel (wl:=256) (wr:=256) hm22528w256 hm22784w256
private def m23040w512 := m23040w256*m23296w256
private theorem hm23040w512 : WheelRange W 23040 512 m23040w512 := join_wheel (wl:=256) (wr:=256) hm23040w256 hm23296w256
private def m23552w512 := m23552w256*m23808w256
private theorem hm23552w512 : WheelRange W 23552 512 m23552w512 := join_wheel (wl:=256) (wr:=256) hm23552w256 hm23808w256
private def m24064w512 := m24064w256*m24320w256
private theorem hm24064w512 : WheelRange W 24064 512 m24064w512 := join_wheel (wl:=256) (wr:=256) hm24064w256 hm24320w256
private def m16384w1024 := m16384w512*m16896w512
private theorem hm16384w1024 : WheelRange W 16384 1024 m16384w1024 := join_wheel (wl:=512) (wr:=512) hm16384w512 hm16896w512
private def m17408w1024 := m17408w512*m17920w512
private theorem hm17408w1024 : WheelRange W 17408 1024 m17408w1024 := join_wheel (wl:=512) (wr:=512) hm17408w512 hm17920w512
private def m18432w1024 := m18432w512*m18944w512
private theorem hm18432w1024 : WheelRange W 18432 1024 m18432w1024 := join_wheel (wl:=512) (wr:=512) hm18432w512 hm18944w512
private def m19456w1024 := m19456w512*m19968w512
private theorem hm19456w1024 : WheelRange W 19456 1024 m19456w1024 := join_wheel (wl:=512) (wr:=512) hm19456w512 hm19968w512
private def m20480w1024 := m20480w512*m20992w512
private theorem hm20480w1024 : WheelRange W 20480 1024 m20480w1024 := join_wheel (wl:=512) (wr:=512) hm20480w512 hm20992w512
private def m21504w1024 := m21504w512*m22016w512
private theorem hm21504w1024 : WheelRange W 21504 1024 m21504w1024 := join_wheel (wl:=512) (wr:=512) hm21504w512 hm22016w512
private def m22528w1024 := m22528w512*m23040w512
private theorem hm22528w1024 : WheelRange W 22528 1024 m22528w1024 := join_wheel (wl:=512) (wr:=512) hm22528w512 hm23040w512
private def m23552w1024 := m23552w512*m24064w512
private theorem hm23552w1024 : WheelRange W 23552 1024 m23552w1024 := join_wheel (wl:=512) (wr:=512) hm23552w512 hm24064w512
private def m16384w2048 := m16384w1024*m17408w1024
private theorem hm16384w2048 : WheelRange W 16384 2048 m16384w2048 := join_wheel (wl:=1024) (wr:=1024) hm16384w1024 hm17408w1024
private def m18432w2048 := m18432w1024*m19456w1024
private theorem hm18432w2048 : WheelRange W 18432 2048 m18432w2048 := join_wheel (wl:=1024) (wr:=1024) hm18432w1024 hm19456w1024
private def m20480w2048 := m20480w1024*m21504w1024
private theorem hm20480w2048 : WheelRange W 20480 2048 m20480w2048 := join_wheel (wl:=1024) (wr:=1024) hm20480w1024 hm21504w1024
private def m22528w2048 := m22528w1024*m23552w1024
private theorem hm22528w2048 : WheelRange W 22528 2048 m22528w2048 := join_wheel (wl:=1024) (wr:=1024) hm22528w1024 hm23552w1024
private def m16384w4096 := m16384w2048*m18432w2048
private theorem hm16384w4096 : WheelRange W 16384 4096 m16384w4096 := join_wheel (wl:=2048) (wr:=2048) hm16384w2048 hm18432w2048
private def m20480w4096 := m20480w2048*m22528w2048
private theorem hm20480w4096 : WheelRange W 20480 4096 m20480w4096 := join_wheel (wl:=2048) (wr:=2048) hm20480w2048 hm22528w2048
private def m16384w8192 := m16384w4096*m20480w4096
private theorem hm16384w8192 : WheelRange W 16384 8192 m16384w8192 := join_wheel (wl:=4096) (wr:=4096) hm16384w4096 hm20480w4096
def value : ℕ := m16384w8192
theorem sound : WheelRange 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 16384 8192 value := hm16384w8192
end R32S0Four.WheelData.WheelBlock02
