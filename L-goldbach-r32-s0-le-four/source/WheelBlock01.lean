import WheelBank
namespace R32S0Four.WheelData.WheelBlock01
private def W : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230
private def t8192 : ℕ := 471421873536133532255737482948870752347344956428812556680107927
private theorem ht8192 : WheelRange W 8192 128 t8192 := by
  have h : wheelChunk W 8192 128 = t8192 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t8320 : ℕ := 1031473554571650128633920520558102815241412657316567
private theorem ht8320 : WheelRange W 8320 128 t8320 := by
  have h : wheelChunk W 8320 128 = t8320 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t8448 : ℕ := 17221548606769354071579176654411579559689927
private theorem ht8448 : WheelRange W 8448 128 t8448 := by
  have h : wheelChunk W 8448 128 = t8448 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t8576 : ℕ := 973596673646066957553960778159398852992885459459407830041258977
private theorem ht8576 : WheelRange W 8576 128 t8576 := by
  have h : wheelChunk W 8576 128 = t8576 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t8704 : ℕ := 1214937102662207303720832687289291460932598890317458180361356369
private theorem ht8704 : WheelRange W 8704 128 t8704 := by
  have h : wheelChunk W 8704 128 = t8704 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t8832 : ℕ := 2166778675277632602282531005850718140293397654815797
private theorem ht8832 : WheelRange W 8832 128 t8832 := by
  have h : wheelChunk W 8832 128 = t8832 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t8960 : ℕ := 23445469329817713226429488641939957852190739401246756497
private theorem ht8960 : WheelRange W 8960 128 t8960 := by
  have h : wheelChunk W 8960 128 = t8960 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9088 : ℕ := 265848552176522498143005395553824123439341745762110471238719
private theorem ht9088 : WheelRange W 9088 128 t9088 := by
  have h : wheelChunk W 9088 128 = t9088 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9216 : ℕ := 329236338313563538150143265613319435534223631656120899143531
private theorem ht9216 : WheelRange W 9216 128 t9216 := by
  have h : wheelChunk W 9216 128 = t9216 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9344 : ℕ := 3824354624320696315530487033359951793108349270224266684430720609
private theorem ht9344 : WheelRange W 9344 128 t9344 := by
  have h : wheelChunk W 9344 128 = t9344 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9472 : ℕ := 58262371168347173026826349289900408182944147
private theorem ht9472 : WheelRange W 9472 128 t9472 := by
  have h : wheelChunk W 9472 128 = t9472 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9600 : ℕ := 592113625542831514147356081385208310129235352442420997804193
private theorem ht9600 : WheelRange W 9600 128 t9600 := by
  have h : wheelChunk W 9600 128 = t9600 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9728 : ℕ := 7121357370470945320858005047613281751385694714479565106239828467
private theorem ht9728 : WheelRange W 9728 128 t9728 := by
  have h : wheelChunk W 9728 128 = t9728 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9856 : ℕ := 88441193362714693231573650072661378229401665943469184053
private theorem ht9856 : WheelRange W 9856 128 t9856 := by
  have h : wheelChunk W 9856 128 = t9856 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t9984 : ℕ := 10899618217012462082897494932531174999861050438169293
private theorem ht9984 : WheelRange W 9984 128 t9984 := by
  have h : wheelChunk W 9984 128 = t9984 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t10112 : ℕ := 1224144773236417564211142247001142908770544410193
private theorem ht10112 : WheelRange W 10112 128 t10112 := by
  have h : wheelChunk W 10112 128 = t10112 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t10240 : ℕ := 164323748604813254566829726379970396166158631600286730911009801021217
private theorem ht10240 : WheelRange W 10240 128 t10240 := by
  have h : wheelChunk W 10240 128 = t10240 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t10368 : ℕ := 1670627802106036738204055943733279213671428236717
private theorem ht10368 : WheelRange W 10368 128 t10368 := by
  have h : wheelChunk W 10368 128 = t10368 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t10496 : ℕ := 1920224226225106523979629061535254927686980339967
private theorem ht10496 : WheelRange W 10496 128 t10496 := by
  have h : wheelChunk W 10496 128 = t10496 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t10624 : ℕ := 2696784616972226452955769502486588683946796635342909148829847
private theorem ht10624 : WheelRange W 10624 128 t10624 := by
  have h : wheelChunk W 10624 128 = t10624 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t10752 : ℕ := 2576415114403409309199876138800337042825978049553
private theorem ht10752 : WheelRange W 10752 128 t10752 := by
  have h : wheelChunk W 10752 128 = t10752 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t10880 : ℕ := 352753978379116453361993598741871186590260106423273557831
private theorem ht10880 : WheelRange W 10880 128 t10880 := by
  have h : wheelChunk W 10880 128 = t10880 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11008 : ℕ := 38044279285062677538605900635826286314911880500701421
private theorem ht11008 : WheelRange W 11008 128 t11008 := by
  have h : wheelChunk W 11008 128 = t11008 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11136 : ℕ := 43830410101597674645826532656673263448082334314913879
private theorem ht11136 : WheelRange W 11136 128 t11136 := by
  have h : wheelChunk W 11136 128 = t11136 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11264 : ℕ := 4439776280759138741045800402733770206916490065433
private theorem ht11264 : WheelRange W 11264 128 t11264 := by
  have h : wheelChunk W 11264 128 = t11264 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11392 : ℕ := 7703877628828377828973424404854528465582584348531410359277967
private theorem ht11392 : WheelRange W 11392 128 t11392 := by
  have h : wheelChunk W 11392 128 = t11392 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11520 : ℕ := 43560517537770159058051163036588107478429
private theorem ht11520 : WheelRange W 11520 128 t11520 := by
  have h : wheelChunk W 11520 128 = t11520 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11648 : ℕ := 48124724843567858890245424802843829740341
private theorem ht11648 : WheelRange W 11648 128 t11648 := by
  have h : wheelChunk W 11648 128 = t11648 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11776 : ℕ := 1741631632554350826118882277814760198182118005859125584025436044200473
private theorem ht11776 : WheelRange W 11776 128 t11776 := by
  have h : wheelChunk W 11776 128 = t11776 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t11904 : ℕ := 1222158925806194165048619168301994805186170656564272756781
private theorem ht11904 : WheelRange W 11904 128 t11904 := by
  have h : wheelChunk W 11904 128 = t11904 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12032 : ℕ := 17317299492244973315651579588304476496442748859819508275827491
private theorem ht12032 : WheelRange W 12032 128 t12032 := by
  have h : wheelChunk W 12032 128 = t12032 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12160 : ℕ := 1676908869426081898049360827027400121483188386847099268563
private theorem ht12160 : WheelRange W 12160 128 t12160 := by
  have h : wheelChunk W 12160 128 = t12160 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12288 : ℕ := 157049302587475432707470870593129001605728131323515079
private theorem ht12288 : WheelRange W 12288 128 t12288 := by
  have h : wheelChunk W 12288 128 = t12288 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12416 : ℕ := 348599114375219590718093713207758357616953407998121414053857280813
private theorem ht12416 : WheelRange W 12416 128 t12416 := by
  have h : wheelChunk W 12416 128 = t12416 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12544 : ℕ := 409030084269201998937450679376209037559355925745606073352060348231
private theorem ht12544 : WheelRange W 12544 128 t12544 := by
  have h : wheelChunk W 12544 128 = t12544 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12672 : ℕ := 18304498426808585364952455061061135777455321694881
private theorem ht12672 : WheelRange W 12672 128 t12672 := by
  have h : wheelChunk W 12672 128 = t12672 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12800 : ℕ := 3434719448238452304778473973207079705625278785884553425041
private theorem ht12800 : WheelRange W 12800 128 t12800 := by
  have h : wheelChunk W 12800 128 = t12800 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t12928 : ℕ := 50935910296821886794108068913782797858595221196568753631131647
private theorem ht12928 : WheelRange W 12928 128 t12928 := by
  have h : wheelChunk W 12928 128 = t12928 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13056 : ℕ := 4541566929119717304708235430678512569933527827562696433841
private theorem ht13056 : WheelRange W 13056 128 t13056 := by
  have h : wheelChunk W 13056 128 = t13056 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13184 : ℕ := 2212323601264260296557800998692198006093043219
private theorem ht13184 : WheelRange W 13184 128 t13184 := by
  have h : wheelChunk W 13184 128 = t13184 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13312 : ℕ := 32625441976249799784922449132743479259860445082721
private theorem ht13312 : WheelRange W 13312 128 t13312 := by
  have h : wheelChunk W 13312 128 = t13312 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13440 : ℕ := 492366283171255898892588314340904721216932467551723557
private theorem ht13440 : WheelRange W 13440 128 t13440 := by
  have h : wheelChunk W 13440 128 = t13440 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13568 : ℕ := 7741781300169471175978678420485130871794219152860972984437
private theorem ht13568 : WheelRange W 13568 128 t13568 := by
  have h : wheelChunk W 13568 128 = t13568 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13696 : ℕ := 8631624507321440883729307655103239070659534731397263256863
private theorem ht13696 : WheelRange W 13696 128 t13696 := by
  have h : wheelChunk W 13696 128 = t13696 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13824 : ℕ := 137517308602534513259083380529963914141967454983013587194547463
private theorem ht13824 : WheelRange W 13824 128 t13824 := by
  have h : wheelChunk W 13824 128 = t13824 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t13952 : ℕ := 4103856796728487369524038079273539913331592773
private theorem ht13952 : WheelRange W 13952 128 t13952 := by
  have h : wheelChunk W 13952 128 = t13952 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14080 : ℕ := 64043539246809766774865247749751495489315335901157
private theorem ht14080 : WheelRange W 14080 128 t14080 := by
  have h : wheelChunk W 14080 128 = t14080 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14208 : ℕ := 352884909011592483051691898210521873186523
private theorem ht14208 : WheelRange W 14208 128 t14208 := by
  have h : wheelChunk W 14208 128 = t14208 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14336 : ℕ := 239334980413159859565942011868178538814785835230756098589778041
private theorem ht14336 : WheelRange W 14336 128 t14336 := by
  have h : wheelChunk W 14336 128 = t14336 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14464 : ℕ := 1294137960198140605488476589584425745234712793392408359
private theorem ht14464 : WheelRange W 14464 128 t14464 := by
  have h : wheelChunk W 14464 128 = t14464 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14592 : ℕ := 1439897586763770025102906438664216043398366878180458409
private theorem ht14592 : WheelRange W 14592 128 t14592 := by
  have h : wheelChunk W 14592 128 = t14592 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14720 : ℕ := 76446030542553832863816974959933973501018110495559638989998357698489771
private theorem ht14720 : WheelRange W 14720 128 t14720 := by
  have h : wheelChunk W 14720 128 = t14720 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14848 : ℕ := 26861753340018728567310217640360135120307100434777812907079
private theorem ht14848 : WheelRange W 14848 128 t14848 := by
  have h : wheelChunk W 14848 128 = t14848 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t14976 : ℕ := 8991668383042954068119484204748061719617109757
private theorem ht14976 : WheelRange W 14976 128 t14976 := by
  have h : wheelChunk W 14976 128 = t14976 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t15104 : ℕ := 2242955095953664489667879885173890518894147683102170557
private theorem ht15104 : WheelRange W 15104 128 t15104 := by
  have h : wheelChunk W 15104 128 = t15104 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t15232 : ℕ := 137010401622370954700434476232240752043939032627741527950290214554959171
private theorem ht15232 : WheelRange W 15232 128 t15232 := by
  have h : wheelChunk W 15232 128 = t15232 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t15360 : ℕ := 42914179174586156917324419582193015047039426209521330923211
private theorem ht15360 : WheelRange W 15360 128 t15360 := by
  have h : wheelChunk W 15360 128 = t15360 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t15488 : ℕ := 200128274762791673313206103408811101131944368878477
private theorem ht15488 : WheelRange W 15488 128 t15488 := by
  have h : wheelChunk W 15488 128 = t15488 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t15616 : ℕ := 13330579750138367648017103252335917974236918197210013310880161495213
private theorem ht15616 : WheelRange W 15616 128 t15616 := by
  have h : wheelChunk W 15616 128 = t15616 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t15744 : ℕ := 241055289120017719513028577452303284318118696699113
private theorem ht15744 : WheelRange W 15744 128 t15744 := by
  have h : wheelChunk W 15744 128 = t15744 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t15872 : ℕ := 67374674862766548971975730868626816843857245213342380103703
private theorem ht15872 : WheelRange W 15872 128 t15872 := by
  have h : wheelChunk W 15872 128 = t15872 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t16000 : ℕ := 1230671144796127636238313513076843034978125676732230002798602441
private theorem ht16000 : WheelRange W 16000 128 t16000 := by
  have h : wheelChunk W 16000 128 = t16000 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t16128 : ℕ := 327400015643295237891191495332859754060244275927359
private theorem ht16128 : WheelRange W 16128 128 t16128 := by
  have h : wheelChunk W 16128 128 = t16128 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def t16256 : ℕ := 22054684207647770048400751445900825973837660829
private theorem ht16256 : WheelRange W 16256 128 t16256 := by
  have h : wheelChunk W 16256 128 = t16256 := by decide +kernel
  rw [←h]; exact wheelChunk_sound _ _ _
private def m8192w256 := t8192*t8320
private theorem hm8192w256 : WheelRange W 8192 256 m8192w256 := join_wheel (wl:=128) (wr:=128) ht8192 ht8320
private def m8448w256 := t8448*t8576
private theorem hm8448w256 : WheelRange W 8448 256 m8448w256 := join_wheel (wl:=128) (wr:=128) ht8448 ht8576
private def m8704w256 := t8704*t8832
private theorem hm8704w256 : WheelRange W 8704 256 m8704w256 := join_wheel (wl:=128) (wr:=128) ht8704 ht8832
private def m8960w256 := t8960*t9088
private theorem hm8960w256 : WheelRange W 8960 256 m8960w256 := join_wheel (wl:=128) (wr:=128) ht8960 ht9088
private def m9216w256 := t9216*t9344
private theorem hm9216w256 : WheelRange W 9216 256 m9216w256 := join_wheel (wl:=128) (wr:=128) ht9216 ht9344
private def m9472w256 := t9472*t9600
private theorem hm9472w256 : WheelRange W 9472 256 m9472w256 := join_wheel (wl:=128) (wr:=128) ht9472 ht9600
private def m9728w256 := t9728*t9856
private theorem hm9728w256 : WheelRange W 9728 256 m9728w256 := join_wheel (wl:=128) (wr:=128) ht9728 ht9856
private def m9984w256 := t9984*t10112
private theorem hm9984w256 : WheelRange W 9984 256 m9984w256 := join_wheel (wl:=128) (wr:=128) ht9984 ht10112
private def m10240w256 := t10240*t10368
private theorem hm10240w256 : WheelRange W 10240 256 m10240w256 := join_wheel (wl:=128) (wr:=128) ht10240 ht10368
private def m10496w256 := t10496*t10624
private theorem hm10496w256 : WheelRange W 10496 256 m10496w256 := join_wheel (wl:=128) (wr:=128) ht10496 ht10624
private def m10752w256 := t10752*t10880
private theorem hm10752w256 : WheelRange W 10752 256 m10752w256 := join_wheel (wl:=128) (wr:=128) ht10752 ht10880
private def m11008w256 := t11008*t11136
private theorem hm11008w256 : WheelRange W 11008 256 m11008w256 := join_wheel (wl:=128) (wr:=128) ht11008 ht11136
private def m11264w256 := t11264*t11392
private theorem hm11264w256 : WheelRange W 11264 256 m11264w256 := join_wheel (wl:=128) (wr:=128) ht11264 ht11392
private def m11520w256 := t11520*t11648
private theorem hm11520w256 : WheelRange W 11520 256 m11520w256 := join_wheel (wl:=128) (wr:=128) ht11520 ht11648
private def m11776w256 := t11776*t11904
private theorem hm11776w256 : WheelRange W 11776 256 m11776w256 := join_wheel (wl:=128) (wr:=128) ht11776 ht11904
private def m12032w256 := t12032*t12160
private theorem hm12032w256 : WheelRange W 12032 256 m12032w256 := join_wheel (wl:=128) (wr:=128) ht12032 ht12160
private def m12288w256 := t12288*t12416
private theorem hm12288w256 : WheelRange W 12288 256 m12288w256 := join_wheel (wl:=128) (wr:=128) ht12288 ht12416
private def m12544w256 := t12544*t12672
private theorem hm12544w256 : WheelRange W 12544 256 m12544w256 := join_wheel (wl:=128) (wr:=128) ht12544 ht12672
private def m12800w256 := t12800*t12928
private theorem hm12800w256 : WheelRange W 12800 256 m12800w256 := join_wheel (wl:=128) (wr:=128) ht12800 ht12928
private def m13056w256 := t13056*t13184
private theorem hm13056w256 : WheelRange W 13056 256 m13056w256 := join_wheel (wl:=128) (wr:=128) ht13056 ht13184
private def m13312w256 := t13312*t13440
private theorem hm13312w256 : WheelRange W 13312 256 m13312w256 := join_wheel (wl:=128) (wr:=128) ht13312 ht13440
private def m13568w256 := t13568*t13696
private theorem hm13568w256 : WheelRange W 13568 256 m13568w256 := join_wheel (wl:=128) (wr:=128) ht13568 ht13696
private def m13824w256 := t13824*t13952
private theorem hm13824w256 : WheelRange W 13824 256 m13824w256 := join_wheel (wl:=128) (wr:=128) ht13824 ht13952
private def m14080w256 := t14080*t14208
private theorem hm14080w256 : WheelRange W 14080 256 m14080w256 := join_wheel (wl:=128) (wr:=128) ht14080 ht14208
private def m14336w256 := t14336*t14464
private theorem hm14336w256 : WheelRange W 14336 256 m14336w256 := join_wheel (wl:=128) (wr:=128) ht14336 ht14464
private def m14592w256 := t14592*t14720
private theorem hm14592w256 : WheelRange W 14592 256 m14592w256 := join_wheel (wl:=128) (wr:=128) ht14592 ht14720
private def m14848w256 := t14848*t14976
private theorem hm14848w256 : WheelRange W 14848 256 m14848w256 := join_wheel (wl:=128) (wr:=128) ht14848 ht14976
private def m15104w256 := t15104*t15232
private theorem hm15104w256 : WheelRange W 15104 256 m15104w256 := join_wheel (wl:=128) (wr:=128) ht15104 ht15232
private def m15360w256 := t15360*t15488
private theorem hm15360w256 : WheelRange W 15360 256 m15360w256 := join_wheel (wl:=128) (wr:=128) ht15360 ht15488
private def m15616w256 := t15616*t15744
private theorem hm15616w256 : WheelRange W 15616 256 m15616w256 := join_wheel (wl:=128) (wr:=128) ht15616 ht15744
private def m15872w256 := t15872*t16000
private theorem hm15872w256 : WheelRange W 15872 256 m15872w256 := join_wheel (wl:=128) (wr:=128) ht15872 ht16000
private def m16128w256 := t16128*t16256
private theorem hm16128w256 : WheelRange W 16128 256 m16128w256 := join_wheel (wl:=128) (wr:=128) ht16128 ht16256
private def m8192w512 := m8192w256*m8448w256
private theorem hm8192w512 : WheelRange W 8192 512 m8192w512 := join_wheel (wl:=256) (wr:=256) hm8192w256 hm8448w256
private def m8704w512 := m8704w256*m8960w256
private theorem hm8704w512 : WheelRange W 8704 512 m8704w512 := join_wheel (wl:=256) (wr:=256) hm8704w256 hm8960w256
private def m9216w512 := m9216w256*m9472w256
private theorem hm9216w512 : WheelRange W 9216 512 m9216w512 := join_wheel (wl:=256) (wr:=256) hm9216w256 hm9472w256
private def m9728w512 := m9728w256*m9984w256
private theorem hm9728w512 : WheelRange W 9728 512 m9728w512 := join_wheel (wl:=256) (wr:=256) hm9728w256 hm9984w256
private def m10240w512 := m10240w256*m10496w256
private theorem hm10240w512 : WheelRange W 10240 512 m10240w512 := join_wheel (wl:=256) (wr:=256) hm10240w256 hm10496w256
private def m10752w512 := m10752w256*m11008w256
private theorem hm10752w512 : WheelRange W 10752 512 m10752w512 := join_wheel (wl:=256) (wr:=256) hm10752w256 hm11008w256
private def m11264w512 := m11264w256*m11520w256
private theorem hm11264w512 : WheelRange W 11264 512 m11264w512 := join_wheel (wl:=256) (wr:=256) hm11264w256 hm11520w256
private def m11776w512 := m11776w256*m12032w256
private theorem hm11776w512 : WheelRange W 11776 512 m11776w512 := join_wheel (wl:=256) (wr:=256) hm11776w256 hm12032w256
private def m12288w512 := m12288w256*m12544w256
private theorem hm12288w512 : WheelRange W 12288 512 m12288w512 := join_wheel (wl:=256) (wr:=256) hm12288w256 hm12544w256
private def m12800w512 := m12800w256*m13056w256
private theorem hm12800w512 : WheelRange W 12800 512 m12800w512 := join_wheel (wl:=256) (wr:=256) hm12800w256 hm13056w256
private def m13312w512 := m13312w256*m13568w256
private theorem hm13312w512 : WheelRange W 13312 512 m13312w512 := join_wheel (wl:=256) (wr:=256) hm13312w256 hm13568w256
private def m13824w512 := m13824w256*m14080w256
private theorem hm13824w512 : WheelRange W 13824 512 m13824w512 := join_wheel (wl:=256) (wr:=256) hm13824w256 hm14080w256
private def m14336w512 := m14336w256*m14592w256
private theorem hm14336w512 : WheelRange W 14336 512 m14336w512 := join_wheel (wl:=256) (wr:=256) hm14336w256 hm14592w256
private def m14848w512 := m14848w256*m15104w256
private theorem hm14848w512 : WheelRange W 14848 512 m14848w512 := join_wheel (wl:=256) (wr:=256) hm14848w256 hm15104w256
private def m15360w512 := m15360w256*m15616w256
private theorem hm15360w512 : WheelRange W 15360 512 m15360w512 := join_wheel (wl:=256) (wr:=256) hm15360w256 hm15616w256
private def m15872w512 := m15872w256*m16128w256
private theorem hm15872w512 : WheelRange W 15872 512 m15872w512 := join_wheel (wl:=256) (wr:=256) hm15872w256 hm16128w256
private def m8192w1024 := m8192w512*m8704w512
private theorem hm8192w1024 : WheelRange W 8192 1024 m8192w1024 := join_wheel (wl:=512) (wr:=512) hm8192w512 hm8704w512
private def m9216w1024 := m9216w512*m9728w512
private theorem hm9216w1024 : WheelRange W 9216 1024 m9216w1024 := join_wheel (wl:=512) (wr:=512) hm9216w512 hm9728w512
private def m10240w1024 := m10240w512*m10752w512
private theorem hm10240w1024 : WheelRange W 10240 1024 m10240w1024 := join_wheel (wl:=512) (wr:=512) hm10240w512 hm10752w512
private def m11264w1024 := m11264w512*m11776w512
private theorem hm11264w1024 : WheelRange W 11264 1024 m11264w1024 := join_wheel (wl:=512) (wr:=512) hm11264w512 hm11776w512
private def m12288w1024 := m12288w512*m12800w512
private theorem hm12288w1024 : WheelRange W 12288 1024 m12288w1024 := join_wheel (wl:=512) (wr:=512) hm12288w512 hm12800w512
private def m13312w1024 := m13312w512*m13824w512
private theorem hm13312w1024 : WheelRange W 13312 1024 m13312w1024 := join_wheel (wl:=512) (wr:=512) hm13312w512 hm13824w512
private def m14336w1024 := m14336w512*m14848w512
private theorem hm14336w1024 : WheelRange W 14336 1024 m14336w1024 := join_wheel (wl:=512) (wr:=512) hm14336w512 hm14848w512
private def m15360w1024 := m15360w512*m15872w512
private theorem hm15360w1024 : WheelRange W 15360 1024 m15360w1024 := join_wheel (wl:=512) (wr:=512) hm15360w512 hm15872w512
private def m8192w2048 := m8192w1024*m9216w1024
private theorem hm8192w2048 : WheelRange W 8192 2048 m8192w2048 := join_wheel (wl:=1024) (wr:=1024) hm8192w1024 hm9216w1024
private def m10240w2048 := m10240w1024*m11264w1024
private theorem hm10240w2048 : WheelRange W 10240 2048 m10240w2048 := join_wheel (wl:=1024) (wr:=1024) hm10240w1024 hm11264w1024
private def m12288w2048 := m12288w1024*m13312w1024
private theorem hm12288w2048 : WheelRange W 12288 2048 m12288w2048 := join_wheel (wl:=1024) (wr:=1024) hm12288w1024 hm13312w1024
private def m14336w2048 := m14336w1024*m15360w1024
private theorem hm14336w2048 : WheelRange W 14336 2048 m14336w2048 := join_wheel (wl:=1024) (wr:=1024) hm14336w1024 hm15360w1024
private def m8192w4096 := m8192w2048*m10240w2048
private theorem hm8192w4096 : WheelRange W 8192 4096 m8192w4096 := join_wheel (wl:=2048) (wr:=2048) hm8192w2048 hm10240w2048
private def m12288w4096 := m12288w2048*m14336w2048
private theorem hm12288w4096 : WheelRange W 12288 4096 m12288w4096 := join_wheel (wl:=2048) (wr:=2048) hm12288w2048 hm14336w2048
private def m8192w8192 := m8192w4096*m12288w4096
private theorem hm8192w8192 : WheelRange W 8192 8192 m8192w8192 := join_wheel (wl:=4096) (wr:=4096) hm8192w4096 hm12288w4096
def value : ℕ := m8192w8192
theorem sound : WheelRange 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 8192 8192 value := hm8192w8192
end R32S0Four.WheelData.WheelBlock01
