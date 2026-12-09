module

public import SideTail.TotientGridPart00

@[expose] public section
namespace GoldbachEnergy.TailGrid
set_option maxRecDepth 5000
theorem phi253 : Nat.totient 253 = 220 := step (p := 11) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi506 : Nat.totient 506 = 220 := step (p := 2) (m := 253) (by decide +kernel) (by decide) phi253 (by decide +kernel)
theorem cell253 : Covered 253 254 := singleton (i := 253) (by rw [show 2*253 = 506 by decide, phi506]; decide +kernel)
theorem phi508 : Nat.totient 508 = 252 := step (p := 2) (m := 254) (by decide +kernel) (by decide) phi254 (by decide +kernel)
theorem cell254 : Covered 254 255 := singleton (i := 254) (by rw [show 2*254 = 508 by decide, phi508]; decide +kernel)
theorem grid253x255 : Covered 253 255 := pair cell253 cell254
theorem grid252x255 : Covered 252 255 := pair cell252 grid253x255
theorem grid250x255 : Covered 250 255 := pair grid250x252 grid252x255
theorem grid246x255 : Covered 246 255 := pair grid246x250 grid250x255
theorem grid237x255 : Covered 237 255 := pair grid237x246 grid246x255
theorem grid219x255 : Covered 219 255 := pair grid219x237 grid237x255
theorem phi255 : Nat.totient 255 = 128 := step (p := 3) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem phi510 : Nat.totient 510 = 128 := step (p := 2) (m := 255) (by decide +kernel) (by decide) phi255 (by decide +kernel)
theorem cell255 : Covered 255 256 := singleton (i := 255) (by rw [show 2*255 = 510 by decide, phi510]; decide +kernel)
theorem phi512 : Nat.totient 512 = 256 := step (p := 2) (m := 256) (by decide +kernel) (by decide) phi256 (by decide +kernel)
theorem cell256 : Covered 256 257 := singleton (i := 256) (by rw [show 2*256 = 512 by decide, phi512]; decide +kernel)
theorem grid255x257 : Covered 255 257 := pair cell255 cell256
theorem phi257 : Nat.totient 257 = 256 := step (p := 257) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi514 : Nat.totient 514 = 256 := step (p := 2) (m := 257) (by decide +kernel) (by decide) phi257 (by decide +kernel)
theorem cell257 : Covered 257 258 := singleton (i := 257) (by rw [show 2*257 = 514 by decide, phi514]; decide +kernel)
theorem phi516 : Nat.totient 516 = 168 := step (p := 2) (m := 258) (by decide +kernel) (by decide) phi258 (by decide +kernel)
theorem cell258 : Covered 258 259 := singleton (i := 258) (by rw [show 2*258 = 516 by decide, phi516]; decide +kernel)
theorem grid257x259 : Covered 257 259 := pair cell257 cell258
theorem grid255x259 : Covered 255 259 := pair grid255x257 grid257x259
theorem phi259 : Nat.totient 259 = 216 := step (p := 7) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi518 : Nat.totient 518 = 216 := step (p := 2) (m := 259) (by decide +kernel) (by decide) phi259 (by decide +kernel)
theorem cell259 : Covered 259 260 := singleton (i := 259) (by rw [show 2*259 = 518 by decide, phi518]; decide +kernel)
theorem phi520 : Nat.totient 520 = 192 := step (p := 2) (m := 260) (by decide +kernel) (by decide) phi260 (by decide +kernel)
theorem cell260 : Covered 260 261 := singleton (i := 260) (by rw [show 2*260 = 520 by decide, phi520]; decide +kernel)
theorem grid259x261 : Covered 259 261 := pair cell259 cell260
theorem phi261 : Nat.totient 261 = 168 := step (p := 3) (m := 87) (by decide +kernel) (by decide) phi87 (by decide +kernel)
theorem phi522 : Nat.totient 522 = 168 := step (p := 2) (m := 261) (by decide +kernel) (by decide) phi261 (by decide +kernel)
theorem cell261 : Covered 261 262 := singleton (i := 261) (by rw [show 2*261 = 522 by decide, phi522]; decide +kernel)
theorem phi524 : Nat.totient 524 = 260 := step (p := 2) (m := 262) (by decide +kernel) (by decide) phi262 (by decide +kernel)
theorem cell262 : Covered 262 263 := singleton (i := 262) (by rw [show 2*262 = 524 by decide, phi524]; decide +kernel)
theorem phi263 : Nat.totient 263 = 262 := step (p := 263) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi526 : Nat.totient 526 = 262 := step (p := 2) (m := 263) (by decide +kernel) (by decide) phi263 (by decide +kernel)
theorem cell263 : Covered 263 264 := singleton (i := 263) (by rw [show 2*263 = 526 by decide, phi526]; decide +kernel)
theorem grid262x264 : Covered 262 264 := pair cell262 cell263
theorem grid261x264 : Covered 261 264 := pair cell261 grid262x264
theorem grid259x264 : Covered 259 264 := pair grid259x261 grid261x264
theorem grid255x264 : Covered 255 264 := pair grid255x259 grid259x264
theorem phi528 : Nat.totient 528 = 160 := step (p := 2) (m := 264) (by decide +kernel) (by decide) phi264 (by decide +kernel)
theorem cell264 : Covered 264 265 := singleton (i := 264) (by rw [show 2*264 = 528 by decide, phi528]; decide +kernel)
theorem phi265 : Nat.totient 265 = 208 := step (p := 5) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi530 : Nat.totient 530 = 208 := step (p := 2) (m := 265) (by decide +kernel) (by decide) phi265 (by decide +kernel)
theorem cell265 : Covered 265 266 := singleton (i := 265) (by rw [show 2*265 = 530 by decide, phi530]; decide +kernel)
theorem grid264x266 : Covered 264 266 := pair cell264 cell265
theorem phi532 : Nat.totient 532 = 216 := step (p := 2) (m := 266) (by decide +kernel) (by decide) phi266 (by decide +kernel)
theorem cell266 : Covered 266 267 := singleton (i := 266) (by rw [show 2*266 = 532 by decide, phi532]; decide +kernel)
theorem phi267 : Nat.totient 267 = 176 := step (p := 3) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi534 : Nat.totient 534 = 176 := step (p := 2) (m := 267) (by decide +kernel) (by decide) phi267 (by decide +kernel)
theorem cell267 : Covered 267 268 := singleton (i := 267) (by rw [show 2*267 = 534 by decide, phi534]; decide +kernel)
theorem grid266x268 : Covered 266 268 := pair cell266 cell267
theorem grid264x268 : Covered 264 268 := pair grid264x266 grid266x268
theorem phi536 : Nat.totient 536 = 264 := step (p := 2) (m := 268) (by decide +kernel) (by decide) phi268 (by decide +kernel)
theorem cell268 : Covered 268 269 := singleton (i := 268) (by rw [show 2*268 = 536 by decide, phi536]; decide +kernel)
theorem phi269 : Nat.totient 269 = 268 := step (p := 269) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi538 : Nat.totient 538 = 268 := step (p := 2) (m := 269) (by decide +kernel) (by decide) phi269 (by decide +kernel)
theorem cell269 : Covered 269 270 := singleton (i := 269) (by rw [show 2*269 = 538 by decide, phi538]; decide +kernel)
theorem grid268x270 : Covered 268 270 := pair cell268 cell269
theorem phi540 : Nat.totient 540 = 144 := step (p := 2) (m := 270) (by decide +kernel) (by decide) phi270 (by decide +kernel)
theorem cell270 : Covered 270 271 := singleton (i := 270) (by rw [show 2*270 = 540 by decide, phi540]; decide +kernel)
theorem phi271 : Nat.totient 271 = 270 := step (p := 271) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi542 : Nat.totient 542 = 270 := step (p := 2) (m := 271) (by decide +kernel) (by decide) phi271 (by decide +kernel)
theorem cell271 : Covered 271 272 := singleton (i := 271) (by rw [show 2*271 = 542 by decide, phi542]; decide +kernel)
theorem phi544 : Nat.totient 544 = 256 := step (p := 2) (m := 272) (by decide +kernel) (by decide) phi272 (by decide +kernel)
theorem cell272 : Covered 272 273 := singleton (i := 272) (by rw [show 2*272 = 544 by decide, phi544]; decide +kernel)
theorem grid271x273 : Covered 271 273 := pair cell271 cell272
theorem grid270x273 : Covered 270 273 := pair cell270 grid271x273
theorem grid268x273 : Covered 268 273 := pair grid268x270 grid270x273
theorem grid264x273 : Covered 264 273 := pair grid264x268 grid268x273
theorem grid255x273 : Covered 255 273 := pair grid255x264 grid264x273
theorem phi273 : Nat.totient 273 = 144 := step (p := 3) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi546 : Nat.totient 546 = 144 := step (p := 2) (m := 273) (by decide +kernel) (by decide) phi273 (by decide +kernel)
theorem cell273 : Covered 273 274 := singleton (i := 273) (by rw [show 2*273 = 546 by decide, phi546]; decide +kernel)
theorem phi548 : Nat.totient 548 = 272 := step (p := 2) (m := 274) (by decide +kernel) (by decide) phi274 (by decide +kernel)
theorem cell274 : Covered 274 275 := singleton (i := 274) (by rw [show 2*274 = 548 by decide, phi548]; decide +kernel)
theorem grid273x275 : Covered 273 275 := pair cell273 cell274
theorem phi275 : Nat.totient 275 = 200 := step (p := 5) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem phi550 : Nat.totient 550 = 200 := step (p := 2) (m := 275) (by decide +kernel) (by decide) phi275 (by decide +kernel)
theorem cell275 : Covered 275 276 := singleton (i := 275) (by rw [show 2*275 = 550 by decide, phi550]; decide +kernel)
theorem phi552 : Nat.totient 552 = 176 := step (p := 2) (m := 276) (by decide +kernel) (by decide) phi276 (by decide +kernel)
theorem cell276 : Covered 276 277 := singleton (i := 276) (by rw [show 2*276 = 552 by decide, phi552]; decide +kernel)
theorem grid275x277 : Covered 275 277 := pair cell275 cell276
theorem grid273x277 : Covered 273 277 := pair grid273x275 grid275x277
theorem phi277 : Nat.totient 277 = 276 := step (p := 277) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi554 : Nat.totient 554 = 276 := step (p := 2) (m := 277) (by decide +kernel) (by decide) phi277 (by decide +kernel)
theorem cell277 : Covered 277 278 := singleton (i := 277) (by rw [show 2*277 = 554 by decide, phi554]; decide +kernel)
theorem phi556 : Nat.totient 556 = 276 := step (p := 2) (m := 278) (by decide +kernel) (by decide) phi278 (by decide +kernel)
theorem cell278 : Covered 278 279 := singleton (i := 278) (by rw [show 2*278 = 556 by decide, phi556]; decide +kernel)
theorem grid277x279 : Covered 277 279 := pair cell277 cell278
theorem phi279 : Nat.totient 279 = 180 := step (p := 3) (m := 93) (by decide +kernel) (by decide) phi93 (by decide +kernel)
theorem phi558 : Nat.totient 558 = 180 := step (p := 2) (m := 279) (by decide +kernel) (by decide) phi279 (by decide +kernel)
theorem cell279 : Covered 279 280 := singleton (i := 279) (by rw [show 2*279 = 558 by decide, phi558]; decide +kernel)
theorem phi560 : Nat.totient 560 = 192 := step (p := 2) (m := 280) (by decide +kernel) (by decide) phi280 (by decide +kernel)
theorem cell280 : Covered 280 281 := singleton (i := 280) (by rw [show 2*280 = 560 by decide, phi560]; decide +kernel)
theorem phi281 : Nat.totient 281 = 280 := step (p := 281) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi562 : Nat.totient 562 = 280 := step (p := 2) (m := 281) (by decide +kernel) (by decide) phi281 (by decide +kernel)
theorem cell281 : Covered 281 282 := singleton (i := 281) (by rw [show 2*281 = 562 by decide, phi562]; decide +kernel)
theorem grid280x282 : Covered 280 282 := pair cell280 cell281
theorem grid279x282 : Covered 279 282 := pair cell279 grid280x282
theorem grid277x282 : Covered 277 282 := pair grid277x279 grid279x282
theorem grid273x282 : Covered 273 282 := pair grid273x277 grid277x282
theorem phi564 : Nat.totient 564 = 184 := step (p := 2) (m := 282) (by decide +kernel) (by decide) phi282 (by decide +kernel)
theorem cell282 : Covered 282 283 := singleton (i := 282) (by rw [show 2*282 = 564 by decide, phi564]; decide +kernel)
theorem phi283 : Nat.totient 283 = 282 := step (p := 283) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi566 : Nat.totient 566 = 282 := step (p := 2) (m := 283) (by decide +kernel) (by decide) phi283 (by decide +kernel)
theorem cell283 : Covered 283 284 := singleton (i := 283) (by rw [show 2*283 = 566 by decide, phi566]; decide +kernel)
theorem grid282x284 : Covered 282 284 := pair cell282 cell283
theorem phi568 : Nat.totient 568 = 280 := step (p := 2) (m := 284) (by decide +kernel) (by decide) phi284 (by decide +kernel)
theorem cell284 : Covered 284 285 := singleton (i := 284) (by rw [show 2*284 = 568 by decide, phi568]; decide +kernel)
theorem phi285 : Nat.totient 285 = 144 := step (p := 3) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
theorem phi570 : Nat.totient 570 = 144 := step (p := 2) (m := 285) (by decide +kernel) (by decide) phi285 (by decide +kernel)
theorem cell285 : Covered 285 286 := singleton (i := 285) (by rw [show 2*285 = 570 by decide, phi570]; decide +kernel)
theorem phi572 : Nat.totient 572 = 240 := step (p := 2) (m := 286) (by decide +kernel) (by decide) phi286 (by decide +kernel)
theorem cell286 : Covered 286 287 := singleton (i := 286) (by rw [show 2*286 = 572 by decide, phi572]; decide +kernel)
theorem grid285x287 : Covered 285 287 := pair cell285 cell286
theorem grid284x287 : Covered 284 287 := pair cell284 grid285x287
theorem grid282x287 : Covered 282 287 := pair grid282x284 grid284x287
theorem phi287 : Nat.totient 287 = 240 := step (p := 7) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi574 : Nat.totient 574 = 240 := step (p := 2) (m := 287) (by decide +kernel) (by decide) phi287 (by decide +kernel)
theorem cell287 : Covered 287 288 := singleton (i := 287) (by rw [show 2*287 = 574 by decide, phi574]; decide +kernel)
theorem phi576 : Nat.totient 576 = 192 := step (p := 2) (m := 288) (by decide +kernel) (by decide) phi288 (by decide +kernel)
theorem cell288 : Covered 288 289 := singleton (i := 288) (by rw [show 2*288 = 576 by decide, phi576]; decide +kernel)
theorem grid287x289 : Covered 287 289 := pair cell287 cell288
theorem phi289 : Nat.totient 289 = 272 := step (p := 17) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi578 : Nat.totient 578 = 272 := step (p := 2) (m := 289) (by decide +kernel) (by decide) phi289 (by decide +kernel)
theorem cell289 : Covered 289 290 := singleton (i := 289) (by rw [show 2*289 = 578 by decide, phi578]; decide +kernel)
theorem phi580 : Nat.totient 580 = 224 := step (p := 2) (m := 290) (by decide +kernel) (by decide) phi290 (by decide +kernel)
theorem cell290 : Covered 290 291 := singleton (i := 290) (by rw [show 2*290 = 580 by decide, phi580]; decide +kernel)
theorem phi291 : Nat.totient 291 = 192 := step (p := 3) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi582 : Nat.totient 582 = 192 := step (p := 2) (m := 291) (by decide +kernel) (by decide) phi291 (by decide +kernel)
theorem cell291 : Covered 291 292 := singleton (i := 291) (by rw [show 2*291 = 582 by decide, phi582]; decide +kernel)
theorem grid290x292 : Covered 290 292 := pair cell290 cell291
theorem grid289x292 : Covered 289 292 := pair cell289 grid290x292
theorem grid287x292 : Covered 287 292 := pair grid287x289 grid289x292
theorem grid282x292 : Covered 282 292 := pair grid282x287 grid287x292
theorem grid273x292 : Covered 273 292 := pair grid273x282 grid282x292
theorem grid255x292 : Covered 255 292 := pair grid255x273 grid273x292
theorem grid219x292 : Covered 219 292 := pair grid219x255 grid255x292
theorem grid146x292 : Covered 146 292 := pair grid146x219 grid219x292
theorem grid1x292 : Covered 1 292 := pair grid1x146 grid146x292
theorem phi584 : Nat.totient 584 = 288 := step (p := 2) (m := 292) (by decide +kernel) (by decide) phi292 (by decide +kernel)
theorem cell292 : Covered 292 293 := singleton (i := 292) (by rw [show 2*292 = 584 by decide, phi584]; decide +kernel)
theorem phi293 : Nat.totient 293 = 292 := step (p := 293) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi586 : Nat.totient 586 = 292 := step (p := 2) (m := 293) (by decide +kernel) (by decide) phi293 (by decide +kernel)
theorem cell293 : Covered 293 294 := singleton (i := 293) (by rw [show 2*293 = 586 by decide, phi586]; decide +kernel)
theorem grid292x294 : Covered 292 294 := pair cell292 cell293
theorem phi588 : Nat.totient 588 = 168 := step (p := 2) (m := 294) (by decide +kernel) (by decide) phi294 (by decide +kernel)
theorem cell294 : Covered 294 295 := singleton (i := 294) (by rw [show 2*294 = 588 by decide, phi588]; decide +kernel)
theorem phi295 : Nat.totient 295 = 232 := step (p := 5) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi590 : Nat.totient 590 = 232 := step (p := 2) (m := 295) (by decide +kernel) (by decide) phi295 (by decide +kernel)
theorem cell295 : Covered 295 296 := singleton (i := 295) (by rw [show 2*295 = 590 by decide, phi590]; decide +kernel)
theorem grid294x296 : Covered 294 296 := pair cell294 cell295
theorem grid292x296 : Covered 292 296 := pair grid292x294 grid294x296
theorem phi592 : Nat.totient 592 = 288 := step (p := 2) (m := 296) (by decide +kernel) (by decide) phi296 (by decide +kernel)
theorem cell296 : Covered 296 297 := singleton (i := 296) (by rw [show 2*296 = 592 by decide, phi592]; decide +kernel)
theorem phi297 : Nat.totient 297 = 180 := step (p := 3) (m := 99) (by decide +kernel) (by decide) phi99 (by decide +kernel)
theorem phi594 : Nat.totient 594 = 180 := step (p := 2) (m := 297) (by decide +kernel) (by decide) phi297 (by decide +kernel)
theorem cell297 : Covered 297 298 := singleton (i := 297) (by rw [show 2*297 = 594 by decide, phi594]; decide +kernel)
theorem grid296x298 : Covered 296 298 := pair cell296 cell297
theorem phi596 : Nat.totient 596 = 296 := step (p := 2) (m := 298) (by decide +kernel) (by decide) phi298 (by decide +kernel)
theorem cell298 : Covered 298 299 := singleton (i := 298) (by rw [show 2*298 = 596 by decide, phi596]; decide +kernel)
theorem phi299 : Nat.totient 299 = 264 := step (p := 13) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi598 : Nat.totient 598 = 264 := step (p := 2) (m := 299) (by decide +kernel) (by decide) phi299 (by decide +kernel)
theorem cell299 : Covered 299 300 := singleton (i := 299) (by rw [show 2*299 = 598 by decide, phi598]; decide +kernel)
theorem phi600 : Nat.totient 600 = 160 := step (p := 2) (m := 300) (by decide +kernel) (by decide) phi300 (by decide +kernel)
theorem cell300 : Covered 300 301 := singleton (i := 300) (by rw [show 2*300 = 600 by decide, phi600]; decide +kernel)
theorem grid299x301 : Covered 299 301 := pair cell299 cell300
theorem grid298x301 : Covered 298 301 := pair cell298 grid299x301
theorem grid296x301 : Covered 296 301 := pair grid296x298 grid298x301
theorem grid292x301 : Covered 292 301 := pair grid292x296 grid296x301
theorem phi301 : Nat.totient 301 = 252 := step (p := 7) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi602 : Nat.totient 602 = 252 := step (p := 2) (m := 301) (by decide +kernel) (by decide) phi301 (by decide +kernel)
theorem cell301 : Covered 301 302 := singleton (i := 301) (by rw [show 2*301 = 602 by decide, phi602]; decide +kernel)
theorem phi604 : Nat.totient 604 = 300 := step (p := 2) (m := 302) (by decide +kernel) (by decide) phi302 (by decide +kernel)
theorem cell302 : Covered 302 303 := singleton (i := 302) (by rw [show 2*302 = 604 by decide, phi604]; decide +kernel)
theorem grid301x303 : Covered 301 303 := pair cell301 cell302
theorem phi303 : Nat.totient 303 = 200 := step (p := 3) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi606 : Nat.totient 606 = 200 := step (p := 2) (m := 303) (by decide +kernel) (by decide) phi303 (by decide +kernel)
theorem cell303 : Covered 303 304 := singleton (i := 303) (by rw [show 2*303 = 606 by decide, phi606]; decide +kernel)
theorem phi608 : Nat.totient 608 = 288 := step (p := 2) (m := 304) (by decide +kernel) (by decide) phi304 (by decide +kernel)
theorem cell304 : Covered 304 305 := singleton (i := 304) (by rw [show 2*304 = 608 by decide, phi608]; decide +kernel)
theorem grid303x305 : Covered 303 305 := pair cell303 cell304
theorem grid301x305 : Covered 301 305 := pair grid301x303 grid303x305
theorem phi305 : Nat.totient 305 = 240 := step (p := 5) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi610 : Nat.totient 610 = 240 := step (p := 2) (m := 305) (by decide +kernel) (by decide) phi305 (by decide +kernel)
theorem cell305 : Covered 305 306 := singleton (i := 305) (by rw [show 2*305 = 610 by decide, phi610]; decide +kernel)
theorem phi612 : Nat.totient 612 = 192 := step (p := 2) (m := 306) (by decide +kernel) (by decide) phi306 (by decide +kernel)
theorem cell306 : Covered 306 307 := singleton (i := 306) (by rw [show 2*306 = 612 by decide, phi612]; decide +kernel)
theorem grid305x307 : Covered 305 307 := pair cell305 cell306
theorem phi307 : Nat.totient 307 = 306 := step (p := 307) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi614 : Nat.totient 614 = 306 := step (p := 2) (m := 307) (by decide +kernel) (by decide) phi307 (by decide +kernel)
theorem cell307 : Covered 307 308 := singleton (i := 307) (by rw [show 2*307 = 614 by decide, phi614]; decide +kernel)
theorem phi616 : Nat.totient 616 = 240 := step (p := 2) (m := 308) (by decide +kernel) (by decide) phi308 (by decide +kernel)
theorem cell308 : Covered 308 309 := singleton (i := 308) (by rw [show 2*308 = 616 by decide, phi616]; decide +kernel)
theorem phi309 : Nat.totient 309 = 204 := step (p := 3) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi618 : Nat.totient 618 = 204 := step (p := 2) (m := 309) (by decide +kernel) (by decide) phi309 (by decide +kernel)
theorem cell309 : Covered 309 310 := singleton (i := 309) (by rw [show 2*309 = 618 by decide, phi618]; decide +kernel)
theorem grid308x310 : Covered 308 310 := pair cell308 cell309
theorem grid307x310 : Covered 307 310 := pair cell307 grid308x310
theorem grid305x310 : Covered 305 310 := pair grid305x307 grid307x310
theorem grid301x310 : Covered 301 310 := pair grid301x305 grid305x310
theorem grid292x310 : Covered 292 310 := pair grid292x301 grid301x310
theorem phi620 : Nat.totient 620 = 240 := step (p := 2) (m := 310) (by decide +kernel) (by decide) phi310 (by decide +kernel)
theorem cell310 : Covered 310 311 := singleton (i := 310) (by rw [show 2*310 = 620 by decide, phi620]; decide +kernel)
theorem phi311 : Nat.totient 311 = 310 := step (p := 311) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi622 : Nat.totient 622 = 310 := step (p := 2) (m := 311) (by decide +kernel) (by decide) phi311 (by decide +kernel)
theorem cell311 : Covered 311 312 := singleton (i := 311) (by rw [show 2*311 = 622 by decide, phi622]; decide +kernel)
theorem grid310x312 : Covered 310 312 := pair cell310 cell311
theorem phi624 : Nat.totient 624 = 192 := step (p := 2) (m := 312) (by decide +kernel) (by decide) phi312 (by decide +kernel)
theorem cell312 : Covered 312 313 := singleton (i := 312) (by rw [show 2*312 = 624 by decide, phi624]; decide +kernel)
theorem phi313 : Nat.totient 313 = 312 := step (p := 313) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi626 : Nat.totient 626 = 312 := step (p := 2) (m := 313) (by decide +kernel) (by decide) phi313 (by decide +kernel)
theorem cell313 : Covered 313 314 := singleton (i := 313) (by rw [show 2*313 = 626 by decide, phi626]; decide +kernel)
theorem grid312x314 : Covered 312 314 := pair cell312 cell313
theorem grid310x314 : Covered 310 314 := pair grid310x312 grid312x314
theorem phi628 : Nat.totient 628 = 312 := step (p := 2) (m := 314) (by decide +kernel) (by decide) phi314 (by decide +kernel)
theorem cell314 : Covered 314 315 := singleton (i := 314) (by rw [show 2*314 = 628 by decide, phi628]; decide +kernel)
theorem phi315 : Nat.totient 315 = 144 := step (p := 3) (m := 105) (by decide +kernel) (by decide) phi105 (by decide +kernel)
theorem phi630 : Nat.totient 630 = 144 := step (p := 2) (m := 315) (by decide +kernel) (by decide) phi315 (by decide +kernel)
theorem cell315 : Covered 315 316 := singleton (i := 315) (by rw [show 2*315 = 630 by decide, phi630]; decide +kernel)
theorem grid314x316 : Covered 314 316 := pair cell314 cell315
theorem phi632 : Nat.totient 632 = 312 := step (p := 2) (m := 316) (by decide +kernel) (by decide) phi316 (by decide +kernel)
theorem cell316 : Covered 316 317 := singleton (i := 316) (by rw [show 2*316 = 632 by decide, phi632]; decide +kernel)
theorem phi317 : Nat.totient 317 = 316 := step (p := 317) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi634 : Nat.totient 634 = 316 := step (p := 2) (m := 317) (by decide +kernel) (by decide) phi317 (by decide +kernel)
theorem cell317 : Covered 317 318 := singleton (i := 317) (by rw [show 2*317 = 634 by decide, phi634]; decide +kernel)
theorem phi636 : Nat.totient 636 = 208 := step (p := 2) (m := 318) (by decide +kernel) (by decide) phi318 (by decide +kernel)
theorem cell318 : Covered 318 319 := singleton (i := 318) (by rw [show 2*318 = 636 by decide, phi636]; decide +kernel)
theorem grid317x319 : Covered 317 319 := pair cell317 cell318
theorem grid316x319 : Covered 316 319 := pair cell316 grid317x319
theorem grid314x319 : Covered 314 319 := pair grid314x316 grid316x319
theorem grid310x319 : Covered 310 319 := pair grid310x314 grid314x319
theorem phi319 : Nat.totient 319 = 280 := step (p := 11) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi638 : Nat.totient 638 = 280 := step (p := 2) (m := 319) (by decide +kernel) (by decide) phi319 (by decide +kernel)
theorem cell319 : Covered 319 320 := singleton (i := 319) (by rw [show 2*319 = 638 by decide, phi638]; decide +kernel)
theorem phi640 : Nat.totient 640 = 256 := step (p := 2) (m := 320) (by decide +kernel) (by decide) phi320 (by decide +kernel)
theorem cell320 : Covered 320 321 := singleton (i := 320) (by rw [show 2*320 = 640 by decide, phi640]; decide +kernel)
theorem grid319x321 : Covered 319 321 := pair cell319 cell320
theorem phi321 : Nat.totient 321 = 212 := step (p := 3) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi642 : Nat.totient 642 = 212 := step (p := 2) (m := 321) (by decide +kernel) (by decide) phi321 (by decide +kernel)
theorem cell321 : Covered 321 322 := singleton (i := 321) (by rw [show 2*321 = 642 by decide, phi642]; decide +kernel)
theorem phi644 : Nat.totient 644 = 264 := step (p := 2) (m := 322) (by decide +kernel) (by decide) phi322 (by decide +kernel)
theorem cell322 : Covered 322 323 := singleton (i := 322) (by rw [show 2*322 = 644 by decide, phi644]; decide +kernel)
theorem grid321x323 : Covered 321 323 := pair cell321 cell322
theorem grid319x323 : Covered 319 323 := pair grid319x321 grid321x323
theorem phi323 : Nat.totient 323 = 288 := step (p := 17) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi646 : Nat.totient 646 = 288 := step (p := 2) (m := 323) (by decide +kernel) (by decide) phi323 (by decide +kernel)
theorem cell323 : Covered 323 324 := singleton (i := 323) (by rw [show 2*323 = 646 by decide, phi646]; decide +kernel)
theorem phi648 : Nat.totient 648 = 216 := step (p := 2) (m := 324) (by decide +kernel) (by decide) phi324 (by decide +kernel)
theorem cell324 : Covered 324 325 := singleton (i := 324) (by rw [show 2*324 = 648 by decide, phi648]; decide +kernel)
theorem grid323x325 : Covered 323 325 := pair cell323 cell324
theorem phi325 : Nat.totient 325 = 240 := step (p := 5) (m := 65) (by decide +kernel) (by decide) phi65 (by decide +kernel)
theorem phi650 : Nat.totient 650 = 240 := step (p := 2) (m := 325) (by decide +kernel) (by decide) phi325 (by decide +kernel)
theorem cell325 : Covered 325 326 := singleton (i := 325) (by rw [show 2*325 = 650 by decide, phi650]; decide +kernel)
theorem phi652 : Nat.totient 652 = 324 := step (p := 2) (m := 326) (by decide +kernel) (by decide) phi326 (by decide +kernel)
theorem cell326 : Covered 326 327 := singleton (i := 326) (by rw [show 2*326 = 652 by decide, phi652]; decide +kernel)
theorem phi327 : Nat.totient 327 = 216 := step (p := 3) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi654 : Nat.totient 654 = 216 := step (p := 2) (m := 327) (by decide +kernel) (by decide) phi327 (by decide +kernel)
theorem cell327 : Covered 327 328 := singleton (i := 327) (by rw [show 2*327 = 654 by decide, phi654]; decide +kernel)
theorem grid326x328 : Covered 326 328 := pair cell326 cell327
theorem grid325x328 : Covered 325 328 := pair cell325 grid326x328
theorem grid323x328 : Covered 323 328 := pair grid323x325 grid325x328
theorem grid319x328 : Covered 319 328 := pair grid319x323 grid323x328
theorem grid310x328 : Covered 310 328 := pair grid310x319 grid319x328
theorem grid292x328 : Covered 292 328 := pair grid292x310 grid310x328
theorem phi656 : Nat.totient 656 = 320 := step (p := 2) (m := 328) (by decide +kernel) (by decide) phi328 (by decide +kernel)
theorem cell328 : Covered 328 329 := singleton (i := 328) (by rw [show 2*328 = 656 by decide, phi656]; decide +kernel)
theorem phi329 : Nat.totient 329 = 276 := step (p := 7) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi658 : Nat.totient 658 = 276 := step (p := 2) (m := 329) (by decide +kernel) (by decide) phi329 (by decide +kernel)
theorem cell329 : Covered 329 330 := singleton (i := 329) (by rw [show 2*329 = 658 by decide, phi658]; decide +kernel)
theorem grid328x330 : Covered 328 330 := pair cell328 cell329
theorem phi660 : Nat.totient 660 = 160 := step (p := 2) (m := 330) (by decide +kernel) (by decide) phi330 (by decide +kernel)
theorem cell330 : Covered 330 331 := singleton (i := 330) (by rw [show 2*330 = 660 by decide, phi660]; decide +kernel)
theorem phi331 : Nat.totient 331 = 330 := step (p := 331) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi662 : Nat.totient 662 = 330 := step (p := 2) (m := 331) (by decide +kernel) (by decide) phi331 (by decide +kernel)
theorem cell331 : Covered 331 332 := singleton (i := 331) (by rw [show 2*331 = 662 by decide, phi662]; decide +kernel)
theorem grid330x332 : Covered 330 332 := pair cell330 cell331
theorem grid328x332 : Covered 328 332 := pair grid328x330 grid330x332
theorem phi664 : Nat.totient 664 = 328 := step (p := 2) (m := 332) (by decide +kernel) (by decide) phi332 (by decide +kernel)
theorem cell332 : Covered 332 333 := singleton (i := 332) (by rw [show 2*332 = 664 by decide, phi664]; decide +kernel)
theorem phi333 : Nat.totient 333 = 216 := step (p := 3) (m := 111) (by decide +kernel) (by decide) phi111 (by decide +kernel)
theorem phi666 : Nat.totient 666 = 216 := step (p := 2) (m := 333) (by decide +kernel) (by decide) phi333 (by decide +kernel)
theorem cell333 : Covered 333 334 := singleton (i := 333) (by rw [show 2*333 = 666 by decide, phi666]; decide +kernel)
theorem grid332x334 : Covered 332 334 := pair cell332 cell333
theorem phi668 : Nat.totient 668 = 332 := step (p := 2) (m := 334) (by decide +kernel) (by decide) phi334 (by decide +kernel)
theorem cell334 : Covered 334 335 := singleton (i := 334) (by rw [show 2*334 = 668 by decide, phi668]; decide +kernel)
theorem phi335 : Nat.totient 335 = 264 := step (p := 5) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi670 : Nat.totient 670 = 264 := step (p := 2) (m := 335) (by decide +kernel) (by decide) phi335 (by decide +kernel)
theorem cell335 : Covered 335 336 := singleton (i := 335) (by rw [show 2*335 = 670 by decide, phi670]; decide +kernel)
theorem phi672 : Nat.totient 672 = 192 := step (p := 2) (m := 336) (by decide +kernel) (by decide) phi336 (by decide +kernel)
theorem cell336 : Covered 336 337 := singleton (i := 336) (by rw [show 2*336 = 672 by decide, phi672]; decide +kernel)
theorem grid335x337 : Covered 335 337 := pair cell335 cell336
theorem grid334x337 : Covered 334 337 := pair cell334 grid335x337
theorem grid332x337 : Covered 332 337 := pair grid332x334 grid334x337
theorem grid328x337 : Covered 328 337 := pair grid328x332 grid332x337
theorem phi337 : Nat.totient 337 = 336 := step (p := 337) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi674 : Nat.totient 674 = 336 := step (p := 2) (m := 337) (by decide +kernel) (by decide) phi337 (by decide +kernel)
theorem cell337 : Covered 337 338 := singleton (i := 337) (by rw [show 2*337 = 674 by decide, phi674]; decide +kernel)
theorem phi676 : Nat.totient 676 = 312 := step (p := 2) (m := 338) (by decide +kernel) (by decide) phi338 (by decide +kernel)
theorem cell338 : Covered 338 339 := singleton (i := 338) (by rw [show 2*338 = 676 by decide, phi676]; decide +kernel)
theorem grid337x339 : Covered 337 339 := pair cell337 cell338
theorem phi339 : Nat.totient 339 = 224 := step (p := 3) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi678 : Nat.totient 678 = 224 := step (p := 2) (m := 339) (by decide +kernel) (by decide) phi339 (by decide +kernel)
theorem cell339 : Covered 339 340 := singleton (i := 339) (by rw [show 2*339 = 678 by decide, phi678]; decide +kernel)
theorem phi680 : Nat.totient 680 = 256 := step (p := 2) (m := 340) (by decide +kernel) (by decide) phi340 (by decide +kernel)
theorem cell340 : Covered 340 341 := singleton (i := 340) (by rw [show 2*340 = 680 by decide, phi680]; decide +kernel)
theorem grid339x341 : Covered 339 341 := pair cell339 cell340
theorem grid337x341 : Covered 337 341 := pair grid337x339 grid339x341
theorem phi341 : Nat.totient 341 = 300 := step (p := 11) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi682 : Nat.totient 682 = 300 := step (p := 2) (m := 341) (by decide +kernel) (by decide) phi341 (by decide +kernel)
theorem cell341 : Covered 341 342 := singleton (i := 341) (by rw [show 2*341 = 682 by decide, phi682]; decide +kernel)
theorem phi684 : Nat.totient 684 = 216 := step (p := 2) (m := 342) (by decide +kernel) (by decide) phi342 (by decide +kernel)
theorem cell342 : Covered 342 343 := singleton (i := 342) (by rw [show 2*342 = 684 by decide, phi684]; decide +kernel)
theorem grid341x343 : Covered 341 343 := pair cell341 cell342
theorem phi343 : Nat.totient 343 = 294 := step (p := 7) (m := 49) (by decide +kernel) (by decide) phi49 (by decide +kernel)
theorem phi686 : Nat.totient 686 = 294 := step (p := 2) (m := 343) (by decide +kernel) (by decide) phi343 (by decide +kernel)
theorem cell343 : Covered 343 344 := singleton (i := 343) (by rw [show 2*343 = 686 by decide, phi686]; decide +kernel)
theorem phi688 : Nat.totient 688 = 336 := step (p := 2) (m := 344) (by decide +kernel) (by decide) phi344 (by decide +kernel)
theorem cell344 : Covered 344 345 := singleton (i := 344) (by rw [show 2*344 = 688 by decide, phi688]; decide +kernel)
theorem phi345 : Nat.totient 345 = 176 := step (p := 3) (m := 115) (by decide +kernel) (by decide) phi115 (by decide +kernel)
theorem phi690 : Nat.totient 690 = 176 := step (p := 2) (m := 345) (by decide +kernel) (by decide) phi345 (by decide +kernel)
theorem cell345 : Covered 345 346 := singleton (i := 345) (by rw [show 2*345 = 690 by decide, phi690]; decide +kernel)
theorem grid344x346 : Covered 344 346 := pair cell344 cell345
theorem grid343x346 : Covered 343 346 := pair cell343 grid344x346
theorem grid341x346 : Covered 341 346 := pair grid341x343 grid343x346
theorem grid337x346 : Covered 337 346 := pair grid337x341 grid341x346
theorem grid328x346 : Covered 328 346 := pair grid328x337 grid337x346
theorem phi692 : Nat.totient 692 = 344 := step (p := 2) (m := 346) (by decide +kernel) (by decide) phi346 (by decide +kernel)
theorem cell346 : Covered 346 347 := singleton (i := 346) (by rw [show 2*346 = 692 by decide, phi692]; decide +kernel)
theorem phi347 : Nat.totient 347 = 346 := step (p := 347) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi694 : Nat.totient 694 = 346 := step (p := 2) (m := 347) (by decide +kernel) (by decide) phi347 (by decide +kernel)
theorem cell347 : Covered 347 348 := singleton (i := 347) (by rw [show 2*347 = 694 by decide, phi694]; decide +kernel)
theorem grid346x348 : Covered 346 348 := pair cell346 cell347
theorem phi696 : Nat.totient 696 = 224 := step (p := 2) (m := 348) (by decide +kernel) (by decide) phi348 (by decide +kernel)
theorem cell348 : Covered 348 349 := singleton (i := 348) (by rw [show 2*348 = 696 by decide, phi696]; decide +kernel)
theorem phi349 : Nat.totient 349 = 348 := step (p := 349) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi698 : Nat.totient 698 = 348 := step (p := 2) (m := 349) (by decide +kernel) (by decide) phi349 (by decide +kernel)
theorem cell349 : Covered 349 350 := singleton (i := 349) (by rw [show 2*349 = 698 by decide, phi698]; decide +kernel)
theorem grid348x350 : Covered 348 350 := pair cell348 cell349
theorem grid346x350 : Covered 346 350 := pair grid346x348 grid348x350
theorem phi700 : Nat.totient 700 = 240 := step (p := 2) (m := 350) (by decide +kernel) (by decide) phi350 (by decide +kernel)
theorem cell350 : Covered 350 351 := singleton (i := 350) (by rw [show 2*350 = 700 by decide, phi700]; decide +kernel)
theorem phi351 : Nat.totient 351 = 216 := step (p := 3) (m := 117) (by decide +kernel) (by decide) phi117 (by decide +kernel)
theorem phi702 : Nat.totient 702 = 216 := step (p := 2) (m := 351) (by decide +kernel) (by decide) phi351 (by decide +kernel)
theorem cell351 : Covered 351 352 := singleton (i := 351) (by rw [show 2*351 = 702 by decide, phi702]; decide +kernel)
theorem grid350x352 : Covered 350 352 := pair cell350 cell351
theorem phi704 : Nat.totient 704 = 320 := step (p := 2) (m := 352) (by decide +kernel) (by decide) phi352 (by decide +kernel)
theorem cell352 : Covered 352 353 := singleton (i := 352) (by rw [show 2*352 = 704 by decide, phi704]; decide +kernel)
theorem phi353 : Nat.totient 353 = 352 := step (p := 353) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi706 : Nat.totient 706 = 352 := step (p := 2) (m := 353) (by decide +kernel) (by decide) phi353 (by decide +kernel)
theorem cell353 : Covered 353 354 := singleton (i := 353) (by rw [show 2*353 = 706 by decide, phi706]; decide +kernel)
theorem phi708 : Nat.totient 708 = 232 := step (p := 2) (m := 354) (by decide +kernel) (by decide) phi354 (by decide +kernel)
theorem cell354 : Covered 354 355 := singleton (i := 354) (by rw [show 2*354 = 708 by decide, phi708]; decide +kernel)
theorem grid353x355 : Covered 353 355 := pair cell353 cell354
theorem grid352x355 : Covered 352 355 := pair cell352 grid353x355
theorem grid350x355 : Covered 350 355 := pair grid350x352 grid352x355
theorem grid346x355 : Covered 346 355 := pair grid346x350 grid350x355
theorem phi355 : Nat.totient 355 = 280 := step (p := 5) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi710 : Nat.totient 710 = 280 := step (p := 2) (m := 355) (by decide +kernel) (by decide) phi355 (by decide +kernel)
theorem cell355 : Covered 355 356 := singleton (i := 355) (by rw [show 2*355 = 710 by decide, phi710]; decide +kernel)
theorem phi712 : Nat.totient 712 = 352 := step (p := 2) (m := 356) (by decide +kernel) (by decide) phi356 (by decide +kernel)
theorem cell356 : Covered 356 357 := singleton (i := 356) (by rw [show 2*356 = 712 by decide, phi712]; decide +kernel)
theorem grid355x357 : Covered 355 357 := pair cell355 cell356
theorem phi357 : Nat.totient 357 = 192 := step (p := 3) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi714 : Nat.totient 714 = 192 := step (p := 2) (m := 357) (by decide +kernel) (by decide) phi357 (by decide +kernel)
theorem cell357 : Covered 357 358 := singleton (i := 357) (by rw [show 2*357 = 714 by decide, phi714]; decide +kernel)
theorem phi716 : Nat.totient 716 = 356 := step (p := 2) (m := 358) (by decide +kernel) (by decide) phi358 (by decide +kernel)
theorem cell358 : Covered 358 359 := singleton (i := 358) (by rw [show 2*358 = 716 by decide, phi716]; decide +kernel)
theorem grid357x359 : Covered 357 359 := pair cell357 cell358
theorem grid355x359 : Covered 355 359 := pair grid355x357 grid357x359
theorem phi359 : Nat.totient 359 = 358 := step (p := 359) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi718 : Nat.totient 718 = 358 := step (p := 2) (m := 359) (by decide +kernel) (by decide) phi359 (by decide +kernel)
theorem cell359 : Covered 359 360 := singleton (i := 359) (by rw [show 2*359 = 718 by decide, phi718]; decide +kernel)
theorem phi720 : Nat.totient 720 = 192 := step (p := 2) (m := 360) (by decide +kernel) (by decide) phi360 (by decide +kernel)
theorem cell360 : Covered 360 361 := singleton (i := 360) (by rw [show 2*360 = 720 by decide, phi720]; decide +kernel)
theorem grid359x361 : Covered 359 361 := pair cell359 cell360
theorem phi361 : Nat.totient 361 = 342 := step (p := 19) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi722 : Nat.totient 722 = 342 := step (p := 2) (m := 361) (by decide +kernel) (by decide) phi361 (by decide +kernel)
theorem cell361 : Covered 361 362 := singleton (i := 361) (by rw [show 2*361 = 722 by decide, phi722]; decide +kernel)
theorem phi724 : Nat.totient 724 = 360 := step (p := 2) (m := 362) (by decide +kernel) (by decide) phi362 (by decide +kernel)
theorem cell362 : Covered 362 363 := singleton (i := 362) (by rw [show 2*362 = 724 by decide, phi724]; decide +kernel)
theorem phi363 : Nat.totient 363 = 220 := step (p := 3) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem phi726 : Nat.totient 726 = 220 := step (p := 2) (m := 363) (by decide +kernel) (by decide) phi363 (by decide +kernel)
theorem cell363 : Covered 363 364 := singleton (i := 363) (by rw [show 2*363 = 726 by decide, phi726]; decide +kernel)
theorem grid362x364 : Covered 362 364 := pair cell362 cell363
theorem grid361x364 : Covered 361 364 := pair cell361 grid362x364
theorem grid359x364 : Covered 359 364 := pair grid359x361 grid361x364
theorem grid355x364 : Covered 355 364 := pair grid355x359 grid359x364
theorem grid346x364 : Covered 346 364 := pair grid346x355 grid355x364
theorem grid328x364 : Covered 328 364 := pair grid328x346 grid346x364
theorem grid292x364 : Covered 292 364 := pair grid292x328 grid328x364
theorem phi728 : Nat.totient 728 = 288 := step (p := 2) (m := 364) (by decide +kernel) (by decide) phi364 (by decide +kernel)
theorem cell364 : Covered 364 365 := singleton (i := 364) (by rw [show 2*364 = 728 by decide, phi728]; decide +kernel)
theorem phi365 : Nat.totient 365 = 288 := step (p := 5) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi730 : Nat.totient 730 = 288 := step (p := 2) (m := 365) (by decide +kernel) (by decide) phi365 (by decide +kernel)
theorem cell365 : Covered 365 366 := singleton (i := 365) (by rw [show 2*365 = 730 by decide, phi730]; decide +kernel)
theorem grid364x366 : Covered 364 366 := pair cell364 cell365
theorem phi732 : Nat.totient 732 = 240 := step (p := 2) (m := 366) (by decide +kernel) (by decide) phi366 (by decide +kernel)
theorem cell366 : Covered 366 367 := singleton (i := 366) (by rw [show 2*366 = 732 by decide, phi732]; decide +kernel)
theorem phi367 : Nat.totient 367 = 366 := step (p := 367) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi734 : Nat.totient 734 = 366 := step (p := 2) (m := 367) (by decide +kernel) (by decide) phi367 (by decide +kernel)
theorem cell367 : Covered 367 368 := singleton (i := 367) (by rw [show 2*367 = 734 by decide, phi734]; decide +kernel)
theorem grid366x368 : Covered 366 368 := pair cell366 cell367
theorem grid364x368 : Covered 364 368 := pair grid364x366 grid366x368
theorem phi736 : Nat.totient 736 = 352 := step (p := 2) (m := 368) (by decide +kernel) (by decide) phi368 (by decide +kernel)
theorem cell368 : Covered 368 369 := singleton (i := 368) (by rw [show 2*368 = 736 by decide, phi736]; decide +kernel)
theorem phi369 : Nat.totient 369 = 240 := step (p := 3) (m := 123) (by decide +kernel) (by decide) phi123 (by decide +kernel)
theorem phi738 : Nat.totient 738 = 240 := step (p := 2) (m := 369) (by decide +kernel) (by decide) phi369 (by decide +kernel)
theorem cell369 : Covered 369 370 := singleton (i := 369) (by rw [show 2*369 = 738 by decide, phi738]; decide +kernel)
theorem grid368x370 : Covered 368 370 := pair cell368 cell369
theorem phi740 : Nat.totient 740 = 288 := step (p := 2) (m := 370) (by decide +kernel) (by decide) phi370 (by decide +kernel)
theorem cell370 : Covered 370 371 := singleton (i := 370) (by rw [show 2*370 = 740 by decide, phi740]; decide +kernel)
theorem phi371 : Nat.totient 371 = 312 := step (p := 7) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi742 : Nat.totient 742 = 312 := step (p := 2) (m := 371) (by decide +kernel) (by decide) phi371 (by decide +kernel)
theorem cell371 : Covered 371 372 := singleton (i := 371) (by rw [show 2*371 = 742 by decide, phi742]; decide +kernel)
theorem phi744 : Nat.totient 744 = 240 := step (p := 2) (m := 372) (by decide +kernel) (by decide) phi372 (by decide +kernel)
theorem cell372 : Covered 372 373 := singleton (i := 372) (by rw [show 2*372 = 744 by decide, phi744]; decide +kernel)
theorem grid371x373 : Covered 371 373 := pair cell371 cell372
theorem grid370x373 : Covered 370 373 := pair cell370 grid371x373
theorem grid368x373 : Covered 368 373 := pair grid368x370 grid370x373
theorem grid364x373 : Covered 364 373 := pair grid364x368 grid368x373
theorem phi373 : Nat.totient 373 = 372 := step (p := 373) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi746 : Nat.totient 746 = 372 := step (p := 2) (m := 373) (by decide +kernel) (by decide) phi373 (by decide +kernel)
theorem cell373 : Covered 373 374 := singleton (i := 373) (by rw [show 2*373 = 746 by decide, phi746]; decide +kernel)
theorem phi748 : Nat.totient 748 = 320 := step (p := 2) (m := 374) (by decide +kernel) (by decide) phi374 (by decide +kernel)
theorem cell374 : Covered 374 375 := singleton (i := 374) (by rw [show 2*374 = 748 by decide, phi748]; decide +kernel)
theorem grid373x375 : Covered 373 375 := pair cell373 cell374
theorem phi375 : Nat.totient 375 = 200 := step (p := 3) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
theorem phi750 : Nat.totient 750 = 200 := step (p := 2) (m := 375) (by decide +kernel) (by decide) phi375 (by decide +kernel)
theorem cell375 : Covered 375 376 := singleton (i := 375) (by rw [show 2*375 = 750 by decide, phi750]; decide +kernel)
theorem phi752 : Nat.totient 752 = 368 := step (p := 2) (m := 376) (by decide +kernel) (by decide) phi376 (by decide +kernel)
theorem cell376 : Covered 376 377 := singleton (i := 376) (by rw [show 2*376 = 752 by decide, phi752]; decide +kernel)
theorem grid375x377 : Covered 375 377 := pair cell375 cell376
theorem grid373x377 : Covered 373 377 := pair grid373x375 grid375x377
theorem phi377 : Nat.totient 377 = 336 := step (p := 13) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi754 : Nat.totient 754 = 336 := step (p := 2) (m := 377) (by decide +kernel) (by decide) phi377 (by decide +kernel)
theorem cell377 : Covered 377 378 := singleton (i := 377) (by rw [show 2*377 = 754 by decide, phi754]; decide +kernel)
theorem phi756 : Nat.totient 756 = 216 := step (p := 2) (m := 378) (by decide +kernel) (by decide) phi378 (by decide +kernel)
theorem cell378 : Covered 378 379 := singleton (i := 378) (by rw [show 2*378 = 756 by decide, phi756]; decide +kernel)
theorem grid377x379 : Covered 377 379 := pair cell377 cell378
theorem phi379 : Nat.totient 379 = 378 := step (p := 379) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi758 : Nat.totient 758 = 378 := step (p := 2) (m := 379) (by decide +kernel) (by decide) phi379 (by decide +kernel)
theorem cell379 : Covered 379 380 := singleton (i := 379) (by rw [show 2*379 = 758 by decide, phi758]; decide +kernel)
theorem phi760 : Nat.totient 760 = 288 := step (p := 2) (m := 380) (by decide +kernel) (by decide) phi380 (by decide +kernel)
theorem cell380 : Covered 380 381 := singleton (i := 380) (by rw [show 2*380 = 760 by decide, phi760]; decide +kernel)
theorem phi381 : Nat.totient 381 = 252 := step (p := 3) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi762 : Nat.totient 762 = 252 := step (p := 2) (m := 381) (by decide +kernel) (by decide) phi381 (by decide +kernel)
theorem cell381 : Covered 381 382 := singleton (i := 381) (by rw [show 2*381 = 762 by decide, phi762]; decide +kernel)
theorem grid380x382 : Covered 380 382 := pair cell380 cell381
theorem grid379x382 : Covered 379 382 := pair cell379 grid380x382
theorem grid377x382 : Covered 377 382 := pair grid377x379 grid379x382
theorem grid373x382 : Covered 373 382 := pair grid373x377 grid377x382
theorem grid364x382 : Covered 364 382 := pair grid364x373 grid373x382
theorem phi764 : Nat.totient 764 = 380 := step (p := 2) (m := 382) (by decide +kernel) (by decide) phi382 (by decide +kernel)
theorem cell382 : Covered 382 383 := singleton (i := 382) (by rw [show 2*382 = 764 by decide, phi764]; decide +kernel)
theorem phi383 : Nat.totient 383 = 382 := step (p := 383) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi766 : Nat.totient 766 = 382 := step (p := 2) (m := 383) (by decide +kernel) (by decide) phi383 (by decide +kernel)
theorem cell383 : Covered 383 384 := singleton (i := 383) (by rw [show 2*383 = 766 by decide, phi766]; decide +kernel)
theorem grid382x384 : Covered 382 384 := pair cell382 cell383
theorem phi768 : Nat.totient 768 = 256 := step (p := 2) (m := 384) (by decide +kernel) (by decide) phi384 (by decide +kernel)
theorem cell384 : Covered 384 385 := singleton (i := 384) (by rw [show 2*384 = 768 by decide, phi768]; decide +kernel)
theorem phi385 : Nat.totient 385 = 240 := step (p := 5) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem phi770 : Nat.totient 770 = 240 := step (p := 2) (m := 385) (by decide +kernel) (by decide) phi385 (by decide +kernel)
theorem cell385 : Covered 385 386 := singleton (i := 385) (by rw [show 2*385 = 770 by decide, phi770]; decide +kernel)
theorem grid384x386 : Covered 384 386 := pair cell384 cell385
theorem grid382x386 : Covered 382 386 := pair grid382x384 grid384x386
theorem phi772 : Nat.totient 772 = 384 := step (p := 2) (m := 386) (by decide +kernel) (by decide) phi386 (by decide +kernel)
theorem cell386 : Covered 386 387 := singleton (i := 386) (by rw [show 2*386 = 772 by decide, phi772]; decide +kernel)
theorem phi387 : Nat.totient 387 = 252 := step (p := 3) (m := 129) (by decide +kernel) (by decide) phi129 (by decide +kernel)
theorem phi774 : Nat.totient 774 = 252 := step (p := 2) (m := 387) (by decide +kernel) (by decide) phi387 (by decide +kernel)
theorem cell387 : Covered 387 388 := singleton (i := 387) (by rw [show 2*387 = 774 by decide, phi774]; decide +kernel)
theorem grid386x388 : Covered 386 388 := pair cell386 cell387
theorem phi776 : Nat.totient 776 = 384 := step (p := 2) (m := 388) (by decide +kernel) (by decide) phi388 (by decide +kernel)
theorem cell388 : Covered 388 389 := singleton (i := 388) (by rw [show 2*388 = 776 by decide, phi776]; decide +kernel)
theorem phi389 : Nat.totient 389 = 388 := step (p := 389) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi778 : Nat.totient 778 = 388 := step (p := 2) (m := 389) (by decide +kernel) (by decide) phi389 (by decide +kernel)
theorem cell389 : Covered 389 390 := singleton (i := 389) (by rw [show 2*389 = 778 by decide, phi778]; decide +kernel)
theorem phi780 : Nat.totient 780 = 192 := step (p := 2) (m := 390) (by decide +kernel) (by decide) phi390 (by decide +kernel)
theorem cell390 : Covered 390 391 := singleton (i := 390) (by rw [show 2*390 = 780 by decide, phi780]; decide +kernel)
theorem grid389x391 : Covered 389 391 := pair cell389 cell390
theorem grid388x391 : Covered 388 391 := pair cell388 grid389x391
theorem grid386x391 : Covered 386 391 := pair grid386x388 grid388x391
theorem grid382x391 : Covered 382 391 := pair grid382x386 grid386x391
theorem phi391 : Nat.totient 391 = 352 := step (p := 17) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi782 : Nat.totient 782 = 352 := step (p := 2) (m := 391) (by decide +kernel) (by decide) phi391 (by decide +kernel)
theorem cell391 : Covered 391 392 := singleton (i := 391) (by rw [show 2*391 = 782 by decide, phi782]; decide +kernel)
theorem phi784 : Nat.totient 784 = 336 := step (p := 2) (m := 392) (by decide +kernel) (by decide) phi392 (by decide +kernel)
theorem cell392 : Covered 392 393 := singleton (i := 392) (by rw [show 2*392 = 784 by decide, phi784]; decide +kernel)
theorem grid391x393 : Covered 391 393 := pair cell391 cell392
theorem phi393 : Nat.totient 393 = 260 := step (p := 3) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem phi786 : Nat.totient 786 = 260 := step (p := 2) (m := 393) (by decide +kernel) (by decide) phi393 (by decide +kernel)
theorem cell393 : Covered 393 394 := singleton (i := 393) (by rw [show 2*393 = 786 by decide, phi786]; decide +kernel)
theorem phi788 : Nat.totient 788 = 392 := step (p := 2) (m := 394) (by decide +kernel) (by decide) phi394 (by decide +kernel)
theorem cell394 : Covered 394 395 := singleton (i := 394) (by rw [show 2*394 = 788 by decide, phi788]; decide +kernel)
theorem grid393x395 : Covered 393 395 := pair cell393 cell394
theorem grid391x395 : Covered 391 395 := pair grid391x393 grid393x395
theorem phi395 : Nat.totient 395 = 312 := step (p := 5) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi790 : Nat.totient 790 = 312 := step (p := 2) (m := 395) (by decide +kernel) (by decide) phi395 (by decide +kernel)
theorem cell395 : Covered 395 396 := singleton (i := 395) (by rw [show 2*395 = 790 by decide, phi790]; decide +kernel)
theorem phi792 : Nat.totient 792 = 240 := step (p := 2) (m := 396) (by decide +kernel) (by decide) phi396 (by decide +kernel)
theorem cell396 : Covered 396 397 := singleton (i := 396) (by rw [show 2*396 = 792 by decide, phi792]; decide +kernel)
theorem grid395x397 : Covered 395 397 := pair cell395 cell396
theorem phi397 : Nat.totient 397 = 396 := step (p := 397) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi794 : Nat.totient 794 = 396 := step (p := 2) (m := 397) (by decide +kernel) (by decide) phi397 (by decide +kernel)
theorem cell397 : Covered 397 398 := singleton (i := 397) (by rw [show 2*397 = 794 by decide, phi794]; decide +kernel)
theorem phi796 : Nat.totient 796 = 396 := step (p := 2) (m := 398) (by decide +kernel) (by decide) phi398 (by decide +kernel)
theorem cell398 : Covered 398 399 := singleton (i := 398) (by rw [show 2*398 = 796 by decide, phi796]; decide +kernel)
theorem phi399 : Nat.totient 399 = 216 := step (p := 3) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi798 : Nat.totient 798 = 216 := step (p := 2) (m := 399) (by decide +kernel) (by decide) phi399 (by decide +kernel)
theorem cell399 : Covered 399 400 := singleton (i := 399) (by rw [show 2*399 = 798 by decide, phi798]; decide +kernel)
theorem grid398x400 : Covered 398 400 := pair cell398 cell399
theorem grid397x400 : Covered 397 400 := pair cell397 grid398x400
theorem grid395x400 : Covered 395 400 := pair grid395x397 grid397x400
theorem grid391x400 : Covered 391 400 := pair grid391x395 grid395x400
theorem grid382x400 : Covered 382 400 := pair grid382x391 grid391x400
theorem grid364x400 : Covered 364 400 := pair grid364x382 grid382x400
theorem phi800 : Nat.totient 800 = 320 := step (p := 2) (m := 400) (by decide +kernel) (by decide) phi400 (by decide +kernel)
theorem cell400 : Covered 400 401 := singleton (i := 400) (by rw [show 2*400 = 800 by decide, phi800]; decide +kernel)
theorem phi401 : Nat.totient 401 = 400 := step (p := 401) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi802 : Nat.totient 802 = 400 := step (p := 2) (m := 401) (by decide +kernel) (by decide) phi401 (by decide +kernel)
theorem cell401 : Covered 401 402 := singleton (i := 401) (by rw [show 2*401 = 802 by decide, phi802]; decide +kernel)
theorem grid400x402 : Covered 400 402 := pair cell400 cell401
theorem phi804 : Nat.totient 804 = 264 := step (p := 2) (m := 402) (by decide +kernel) (by decide) phi402 (by decide +kernel)
theorem cell402 : Covered 402 403 := singleton (i := 402) (by rw [show 2*402 = 804 by decide, phi804]; decide +kernel)
theorem phi403 : Nat.totient 403 = 360 := step (p := 13) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi806 : Nat.totient 806 = 360 := step (p := 2) (m := 403) (by decide +kernel) (by decide) phi403 (by decide +kernel)
theorem cell403 : Covered 403 404 := singleton (i := 403) (by rw [show 2*403 = 806 by decide, phi806]; decide +kernel)
theorem grid402x404 : Covered 402 404 := pair cell402 cell403
theorem grid400x404 : Covered 400 404 := pair grid400x402 grid402x404
theorem phi808 : Nat.totient 808 = 400 := step (p := 2) (m := 404) (by decide +kernel) (by decide) phi404 (by decide +kernel)
theorem cell404 : Covered 404 405 := singleton (i := 404) (by rw [show 2*404 = 808 by decide, phi808]; decide +kernel)
theorem phi405 : Nat.totient 405 = 216 := step (p := 3) (m := 135) (by decide +kernel) (by decide) phi135 (by decide +kernel)
theorem phi810 : Nat.totient 810 = 216 := step (p := 2) (m := 405) (by decide +kernel) (by decide) phi405 (by decide +kernel)
theorem cell405 : Covered 405 406 := singleton (i := 405) (by rw [show 2*405 = 810 by decide, phi810]; decide +kernel)
theorem grid404x406 : Covered 404 406 := pair cell404 cell405
theorem phi812 : Nat.totient 812 = 336 := step (p := 2) (m := 406) (by decide +kernel) (by decide) phi406 (by decide +kernel)
theorem cell406 : Covered 406 407 := singleton (i := 406) (by rw [show 2*406 = 812 by decide, phi812]; decide +kernel)
theorem phi407 : Nat.totient 407 = 360 := step (p := 11) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi814 : Nat.totient 814 = 360 := step (p := 2) (m := 407) (by decide +kernel) (by decide) phi407 (by decide +kernel)
theorem cell407 : Covered 407 408 := singleton (i := 407) (by rw [show 2*407 = 814 by decide, phi814]; decide +kernel)
theorem phi816 : Nat.totient 816 = 256 := step (p := 2) (m := 408) (by decide +kernel) (by decide) phi408 (by decide +kernel)
theorem cell408 : Covered 408 409 := singleton (i := 408) (by rw [show 2*408 = 816 by decide, phi816]; decide +kernel)
theorem grid407x409 : Covered 407 409 := pair cell407 cell408
theorem grid406x409 : Covered 406 409 := pair cell406 grid407x409
theorem grid404x409 : Covered 404 409 := pair grid404x406 grid406x409
theorem grid400x409 : Covered 400 409 := pair grid400x404 grid404x409
theorem phi409 : Nat.totient 409 = 408 := step (p := 409) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi818 : Nat.totient 818 = 408 := step (p := 2) (m := 409) (by decide +kernel) (by decide) phi409 (by decide +kernel)
theorem cell409 : Covered 409 410 := singleton (i := 409) (by rw [show 2*409 = 818 by decide, phi818]; decide +kernel)
theorem phi820 : Nat.totient 820 = 320 := step (p := 2) (m := 410) (by decide +kernel) (by decide) phi410 (by decide +kernel)
theorem cell410 : Covered 410 411 := singleton (i := 410) (by rw [show 2*410 = 820 by decide, phi820]; decide +kernel)
theorem grid409x411 : Covered 409 411 := pair cell409 cell410
theorem phi411 : Nat.totient 411 = 272 := step (p := 3) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi822 : Nat.totient 822 = 272 := step (p := 2) (m := 411) (by decide +kernel) (by decide) phi411 (by decide +kernel)
theorem cell411 : Covered 411 412 := singleton (i := 411) (by rw [show 2*411 = 822 by decide, phi822]; decide +kernel)
theorem phi824 : Nat.totient 824 = 408 := step (p := 2) (m := 412) (by decide +kernel) (by decide) phi412 (by decide +kernel)
theorem cell412 : Covered 412 413 := singleton (i := 412) (by rw [show 2*412 = 824 by decide, phi824]; decide +kernel)
theorem grid411x413 : Covered 411 413 := pair cell411 cell412
theorem grid409x413 : Covered 409 413 := pair grid409x411 grid411x413
theorem phi413 : Nat.totient 413 = 348 := step (p := 7) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi826 : Nat.totient 826 = 348 := step (p := 2) (m := 413) (by decide +kernel) (by decide) phi413 (by decide +kernel)
theorem cell413 : Covered 413 414 := singleton (i := 413) (by rw [show 2*413 = 826 by decide, phi826]; decide +kernel)
theorem phi828 : Nat.totient 828 = 264 := step (p := 2) (m := 414) (by decide +kernel) (by decide) phi414 (by decide +kernel)
theorem cell414 : Covered 414 415 := singleton (i := 414) (by rw [show 2*414 = 828 by decide, phi828]; decide +kernel)
theorem grid413x415 : Covered 413 415 := pair cell413 cell414
theorem phi415 : Nat.totient 415 = 328 := step (p := 5) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi830 : Nat.totient 830 = 328 := step (p := 2) (m := 415) (by decide +kernel) (by decide) phi415 (by decide +kernel)
theorem cell415 : Covered 415 416 := singleton (i := 415) (by rw [show 2*415 = 830 by decide, phi830]; decide +kernel)
theorem phi832 : Nat.totient 832 = 384 := step (p := 2) (m := 416) (by decide +kernel) (by decide) phi416 (by decide +kernel)
theorem cell416 : Covered 416 417 := singleton (i := 416) (by rw [show 2*416 = 832 by decide, phi832]; decide +kernel)
theorem phi417 : Nat.totient 417 = 276 := step (p := 3) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi834 : Nat.totient 834 = 276 := step (p := 2) (m := 417) (by decide +kernel) (by decide) phi417 (by decide +kernel)
theorem cell417 : Covered 417 418 := singleton (i := 417) (by rw [show 2*417 = 834 by decide, phi834]; decide +kernel)
theorem grid416x418 : Covered 416 418 := pair cell416 cell417
theorem grid415x418 : Covered 415 418 := pair cell415 grid416x418
theorem grid413x418 : Covered 413 418 := pair grid413x415 grid415x418
theorem grid409x418 : Covered 409 418 := pair grid409x413 grid413x418
theorem grid400x418 : Covered 400 418 := pair grid400x409 grid409x418
theorem phi836 : Nat.totient 836 = 360 := step (p := 2) (m := 418) (by decide +kernel) (by decide) phi418 (by decide +kernel)
theorem cell418 : Covered 418 419 := singleton (i := 418) (by rw [show 2*418 = 836 by decide, phi836]; decide +kernel)
theorem phi419 : Nat.totient 419 = 418 := step (p := 419) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi838 : Nat.totient 838 = 418 := step (p := 2) (m := 419) (by decide +kernel) (by decide) phi419 (by decide +kernel)
theorem cell419 : Covered 419 420 := singleton (i := 419) (by rw [show 2*419 = 838 by decide, phi838]; decide +kernel)
theorem grid418x420 : Covered 418 420 := pair cell418 cell419
theorem phi840 : Nat.totient 840 = 192 := step (p := 2) (m := 420) (by decide +kernel) (by decide) phi420 (by decide +kernel)
theorem cell420 : Covered 420 421 := singleton (i := 420) (by rw [show 2*420 = 840 by decide, phi840]; decide +kernel)
theorem phi421 : Nat.totient 421 = 420 := step (p := 421) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi842 : Nat.totient 842 = 420 := step (p := 2) (m := 421) (by decide +kernel) (by decide) phi421 (by decide +kernel)
theorem cell421 : Covered 421 422 := singleton (i := 421) (by rw [show 2*421 = 842 by decide, phi842]; decide +kernel)
theorem grid420x422 : Covered 420 422 := pair cell420 cell421
theorem grid418x422 : Covered 418 422 := pair grid418x420 grid420x422
theorem phi844 : Nat.totient 844 = 420 := step (p := 2) (m := 422) (by decide +kernel) (by decide) phi422 (by decide +kernel)
theorem cell422 : Covered 422 423 := singleton (i := 422) (by rw [show 2*422 = 844 by decide, phi844]; decide +kernel)
theorem phi423 : Nat.totient 423 = 276 := step (p := 3) (m := 141) (by decide +kernel) (by decide) phi141 (by decide +kernel)
theorem phi846 : Nat.totient 846 = 276 := step (p := 2) (m := 423) (by decide +kernel) (by decide) phi423 (by decide +kernel)
theorem cell423 : Covered 423 424 := singleton (i := 423) (by rw [show 2*423 = 846 by decide, phi846]; decide +kernel)
theorem grid422x424 : Covered 422 424 := pair cell422 cell423
theorem phi848 : Nat.totient 848 = 416 := step (p := 2) (m := 424) (by decide +kernel) (by decide) phi424 (by decide +kernel)
theorem cell424 : Covered 424 425 := singleton (i := 424) (by rw [show 2*424 = 848 by decide, phi848]; decide +kernel)
theorem phi425 : Nat.totient 425 = 320 := step (p := 5) (m := 85) (by decide +kernel) (by decide) phi85 (by decide +kernel)
theorem phi850 : Nat.totient 850 = 320 := step (p := 2) (m := 425) (by decide +kernel) (by decide) phi425 (by decide +kernel)
theorem cell425 : Covered 425 426 := singleton (i := 425) (by rw [show 2*425 = 850 by decide, phi850]; decide +kernel)
theorem phi852 : Nat.totient 852 = 280 := step (p := 2) (m := 426) (by decide +kernel) (by decide) phi426 (by decide +kernel)
theorem cell426 : Covered 426 427 := singleton (i := 426) (by rw [show 2*426 = 852 by decide, phi852]; decide +kernel)
theorem grid425x427 : Covered 425 427 := pair cell425 cell426
theorem grid424x427 : Covered 424 427 := pair cell424 grid425x427
theorem grid422x427 : Covered 422 427 := pair grid422x424 grid424x427
theorem grid418x427 : Covered 418 427 := pair grid418x422 grid422x427
theorem phi427 : Nat.totient 427 = 360 := step (p := 7) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi854 : Nat.totient 854 = 360 := step (p := 2) (m := 427) (by decide +kernel) (by decide) phi427 (by decide +kernel)
theorem cell427 : Covered 427 428 := singleton (i := 427) (by rw [show 2*427 = 854 by decide, phi854]; decide +kernel)
theorem phi856 : Nat.totient 856 = 424 := step (p := 2) (m := 428) (by decide +kernel) (by decide) phi428 (by decide +kernel)
theorem cell428 : Covered 428 429 := singleton (i := 428) (by rw [show 2*428 = 856 by decide, phi856]; decide +kernel)
theorem grid427x429 : Covered 427 429 := pair cell427 cell428
theorem phi429 : Nat.totient 429 = 240 := step (p := 3) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi858 : Nat.totient 858 = 240 := step (p := 2) (m := 429) (by decide +kernel) (by decide) phi429 (by decide +kernel)
theorem cell429 : Covered 429 430 := singleton (i := 429) (by rw [show 2*429 = 858 by decide, phi858]; decide +kernel)
theorem phi860 : Nat.totient 860 = 336 := step (p := 2) (m := 430) (by decide +kernel) (by decide) phi430 (by decide +kernel)
theorem cell430 : Covered 430 431 := singleton (i := 430) (by rw [show 2*430 = 860 by decide, phi860]; decide +kernel)
theorem phi431 : Nat.totient 431 = 430 := step (p := 431) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi862 : Nat.totient 862 = 430 := step (p := 2) (m := 431) (by decide +kernel) (by decide) phi431 (by decide +kernel)
theorem cell431 : Covered 431 432 := singleton (i := 431) (by rw [show 2*431 = 862 by decide, phi862]; decide +kernel)
theorem grid430x432 : Covered 430 432 := pair cell430 cell431
theorem grid429x432 : Covered 429 432 := pair cell429 grid430x432
theorem grid427x432 : Covered 427 432 := pair grid427x429 grid429x432
theorem phi864 : Nat.totient 864 = 288 := step (p := 2) (m := 432) (by decide +kernel) (by decide) phi432 (by decide +kernel)
theorem cell432 : Covered 432 433 := singleton (i := 432) (by rw [show 2*432 = 864 by decide, phi864]; decide +kernel)
theorem phi433 : Nat.totient 433 = 432 := step (p := 433) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi866 : Nat.totient 866 = 432 := step (p := 2) (m := 433) (by decide +kernel) (by decide) phi433 (by decide +kernel)
theorem cell433 : Covered 433 434 := singleton (i := 433) (by rw [show 2*433 = 866 by decide, phi866]; decide +kernel)
theorem grid432x434 : Covered 432 434 := pair cell432 cell433
theorem phi868 : Nat.totient 868 = 360 := step (p := 2) (m := 434) (by decide +kernel) (by decide) phi434 (by decide +kernel)
theorem cell434 : Covered 434 435 := singleton (i := 434) (by rw [show 2*434 = 868 by decide, phi868]; decide +kernel)
theorem phi435 : Nat.totient 435 = 224 := step (p := 3) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem phi870 : Nat.totient 870 = 224 := step (p := 2) (m := 435) (by decide +kernel) (by decide) phi435 (by decide +kernel)
theorem cell435 : Covered 435 436 := singleton (i := 435) (by rw [show 2*435 = 870 by decide, phi870]; decide +kernel)
theorem phi872 : Nat.totient 872 = 432 := step (p := 2) (m := 436) (by decide +kernel) (by decide) phi436 (by decide +kernel)
theorem cell436 : Covered 436 437 := singleton (i := 436) (by rw [show 2*436 = 872 by decide, phi872]; decide +kernel)
theorem grid435x437 : Covered 435 437 := pair cell435 cell436
theorem grid434x437 : Covered 434 437 := pair cell434 grid435x437
theorem grid432x437 : Covered 432 437 := pair grid432x434 grid434x437
theorem grid427x437 : Covered 427 437 := pair grid427x432 grid432x437
theorem grid418x437 : Covered 418 437 := pair grid418x427 grid427x437
theorem grid400x437 : Covered 400 437 := pair grid400x418 grid418x437
theorem grid364x437 : Covered 364 437 := pair grid364x400 grid400x437
theorem grid292x437 : Covered 292 437 := pair grid292x364 grid364x437
theorem phi437 : Nat.totient 437 = 396 := step (p := 19) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi874 : Nat.totient 874 = 396 := step (p := 2) (m := 437) (by decide +kernel) (by decide) phi437 (by decide +kernel)
theorem cell437 : Covered 437 438 := singleton (i := 437) (by rw [show 2*437 = 874 by decide, phi874]; decide +kernel)
theorem phi876 : Nat.totient 876 = 288 := step (p := 2) (m := 438) (by decide +kernel) (by decide) phi438 (by decide +kernel)
theorem cell438 : Covered 438 439 := singleton (i := 438) (by rw [show 2*438 = 876 by decide, phi876]; decide +kernel)
theorem grid437x439 : Covered 437 439 := pair cell437 cell438
theorem phi439 : Nat.totient 439 = 438 := step (p := 439) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi878 : Nat.totient 878 = 438 := step (p := 2) (m := 439) (by decide +kernel) (by decide) phi439 (by decide +kernel)
theorem cell439 : Covered 439 440 := singleton (i := 439) (by rw [show 2*439 = 878 by decide, phi878]; decide +kernel)
theorem phi880 : Nat.totient 880 = 320 := step (p := 2) (m := 440) (by decide +kernel) (by decide) phi440 (by decide +kernel)
theorem cell440 : Covered 440 441 := singleton (i := 440) (by rw [show 2*440 = 880 by decide, phi880]; decide +kernel)
theorem grid439x441 : Covered 439 441 := pair cell439 cell440
theorem grid437x441 : Covered 437 441 := pair grid437x439 grid439x441
theorem phi441 : Nat.totient 441 = 252 := step (p := 3) (m := 147) (by decide +kernel) (by decide) phi147 (by decide +kernel)
theorem phi882 : Nat.totient 882 = 252 := step (p := 2) (m := 441) (by decide +kernel) (by decide) phi441 (by decide +kernel)
theorem cell441 : Covered 441 442 := singleton (i := 441) (by rw [show 2*441 = 882 by decide, phi882]; decide +kernel)
theorem phi884 : Nat.totient 884 = 384 := step (p := 2) (m := 442) (by decide +kernel) (by decide) phi442 (by decide +kernel)
theorem cell442 : Covered 442 443 := singleton (i := 442) (by rw [show 2*442 = 884 by decide, phi884]; decide +kernel)
theorem grid441x443 : Covered 441 443 := pair cell441 cell442
theorem phi443 : Nat.totient 443 = 442 := step (p := 443) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi886 : Nat.totient 886 = 442 := step (p := 2) (m := 443) (by decide +kernel) (by decide) phi443 (by decide +kernel)
theorem cell443 : Covered 443 444 := singleton (i := 443) (by rw [show 2*443 = 886 by decide, phi886]; decide +kernel)
theorem phi888 : Nat.totient 888 = 288 := step (p := 2) (m := 444) (by decide +kernel) (by decide) phi444 (by decide +kernel)
theorem cell444 : Covered 444 445 := singleton (i := 444) (by rw [show 2*444 = 888 by decide, phi888]; decide +kernel)
theorem phi445 : Nat.totient 445 = 352 := step (p := 5) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi890 : Nat.totient 890 = 352 := step (p := 2) (m := 445) (by decide +kernel) (by decide) phi445 (by decide +kernel)
theorem cell445 : Covered 445 446 := singleton (i := 445) (by rw [show 2*445 = 890 by decide, phi890]; decide +kernel)
theorem grid444x446 : Covered 444 446 := pair cell444 cell445
theorem grid443x446 : Covered 443 446 := pair cell443 grid444x446
theorem grid441x446 : Covered 441 446 := pair grid441x443 grid443x446
theorem grid437x446 : Covered 437 446 := pair grid437x441 grid441x446
theorem phi892 : Nat.totient 892 = 444 := step (p := 2) (m := 446) (by decide +kernel) (by decide) phi446 (by decide +kernel)
theorem cell446 : Covered 446 447 := singleton (i := 446) (by rw [show 2*446 = 892 by decide, phi892]; decide +kernel)
theorem phi447 : Nat.totient 447 = 296 := step (p := 3) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi894 : Nat.totient 894 = 296 := step (p := 2) (m := 447) (by decide +kernel) (by decide) phi447 (by decide +kernel)
theorem cell447 : Covered 447 448 := singleton (i := 447) (by rw [show 2*447 = 894 by decide, phi894]; decide +kernel)
theorem grid446x448 : Covered 446 448 := pair cell446 cell447
theorem phi896 : Nat.totient 896 = 384 := step (p := 2) (m := 448) (by decide +kernel) (by decide) phi448 (by decide +kernel)
theorem cell448 : Covered 448 449 := singleton (i := 448) (by rw [show 2*448 = 896 by decide, phi896]; decide +kernel)
theorem phi449 : Nat.totient 449 = 448 := step (p := 449) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi898 : Nat.totient 898 = 448 := step (p := 2) (m := 449) (by decide +kernel) (by decide) phi449 (by decide +kernel)
theorem cell449 : Covered 449 450 := singleton (i := 449) (by rw [show 2*449 = 898 by decide, phi898]; decide +kernel)
theorem grid448x450 : Covered 448 450 := pair cell448 cell449
theorem grid446x450 : Covered 446 450 := pair grid446x448 grid448x450
theorem phi900 : Nat.totient 900 = 240 := step (p := 2) (m := 450) (by decide +kernel) (by decide) phi450 (by decide +kernel)
theorem cell450 : Covered 450 451 := singleton (i := 450) (by rw [show 2*450 = 900 by decide, phi900]; decide +kernel)
theorem phi451 : Nat.totient 451 = 400 := step (p := 11) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi902 : Nat.totient 902 = 400 := step (p := 2) (m := 451) (by decide +kernel) (by decide) phi451 (by decide +kernel)
theorem cell451 : Covered 451 452 := singleton (i := 451) (by rw [show 2*451 = 902 by decide, phi902]; decide +kernel)
theorem grid450x452 : Covered 450 452 := pair cell450 cell451
theorem phi904 : Nat.totient 904 = 448 := step (p := 2) (m := 452) (by decide +kernel) (by decide) phi452 (by decide +kernel)
theorem cell452 : Covered 452 453 := singleton (i := 452) (by rw [show 2*452 = 904 by decide, phi904]; decide +kernel)
theorem phi453 : Nat.totient 453 = 300 := step (p := 3) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi906 : Nat.totient 906 = 300 := step (p := 2) (m := 453) (by decide +kernel) (by decide) phi453 (by decide +kernel)
theorem cell453 : Covered 453 454 := singleton (i := 453) (by rw [show 2*453 = 906 by decide, phi906]; decide +kernel)
theorem phi908 : Nat.totient 908 = 452 := step (p := 2) (m := 454) (by decide +kernel) (by decide) phi454 (by decide +kernel)
theorem cell454 : Covered 454 455 := singleton (i := 454) (by rw [show 2*454 = 908 by decide, phi908]; decide +kernel)
theorem grid453x455 : Covered 453 455 := pair cell453 cell454
theorem grid452x455 : Covered 452 455 := pair cell452 grid453x455
theorem grid450x455 : Covered 450 455 := pair grid450x452 grid452x455
theorem grid446x455 : Covered 446 455 := pair grid446x450 grid450x455
theorem grid437x455 : Covered 437 455 := pair grid437x446 grid446x455
theorem phi455 : Nat.totient 455 = 288 := step (p := 5) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi910 : Nat.totient 910 = 288 := step (p := 2) (m := 455) (by decide +kernel) (by decide) phi455 (by decide +kernel)
theorem cell455 : Covered 455 456 := singleton (i := 455) (by rw [show 2*455 = 910 by decide, phi910]; decide +kernel)
theorem phi912 : Nat.totient 912 = 288 := step (p := 2) (m := 456) (by decide +kernel) (by decide) phi456 (by decide +kernel)
theorem cell456 : Covered 456 457 := singleton (i := 456) (by rw [show 2*456 = 912 by decide, phi912]; decide +kernel)
theorem grid455x457 : Covered 455 457 := pair cell455 cell456
theorem phi457 : Nat.totient 457 = 456 := step (p := 457) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi914 : Nat.totient 914 = 456 := step (p := 2) (m := 457) (by decide +kernel) (by decide) phi457 (by decide +kernel)
theorem cell457 : Covered 457 458 := singleton (i := 457) (by rw [show 2*457 = 914 by decide, phi914]; decide +kernel)
theorem phi916 : Nat.totient 916 = 456 := step (p := 2) (m := 458) (by decide +kernel) (by decide) phi458 (by decide +kernel)
theorem cell458 : Covered 458 459 := singleton (i := 458) (by rw [show 2*458 = 916 by decide, phi916]; decide +kernel)
theorem grid457x459 : Covered 457 459 := pair cell457 cell458
theorem grid455x459 : Covered 455 459 := pair grid455x457 grid457x459
theorem phi459 : Nat.totient 459 = 288 := step (p := 3) (m := 153) (by decide +kernel) (by decide) phi153 (by decide +kernel)
theorem phi918 : Nat.totient 918 = 288 := step (p := 2) (m := 459) (by decide +kernel) (by decide) phi459 (by decide +kernel)
theorem cell459 : Covered 459 460 := singleton (i := 459) (by rw [show 2*459 = 918 by decide, phi918]; decide +kernel)
theorem phi920 : Nat.totient 920 = 352 := step (p := 2) (m := 460) (by decide +kernel) (by decide) phi460 (by decide +kernel)
theorem cell460 : Covered 460 461 := singleton (i := 460) (by rw [show 2*460 = 920 by decide, phi920]; decide +kernel)
theorem grid459x461 : Covered 459 461 := pair cell459 cell460
theorem phi461 : Nat.totient 461 = 460 := step (p := 461) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi922 : Nat.totient 922 = 460 := step (p := 2) (m := 461) (by decide +kernel) (by decide) phi461 (by decide +kernel)
theorem cell461 : Covered 461 462 := singleton (i := 461) (by rw [show 2*461 = 922 by decide, phi922]; decide +kernel)
theorem phi924 : Nat.totient 924 = 240 := step (p := 2) (m := 462) (by decide +kernel) (by decide) phi462 (by decide +kernel)
theorem cell462 : Covered 462 463 := singleton (i := 462) (by rw [show 2*462 = 924 by decide, phi924]; decide +kernel)
theorem phi463 : Nat.totient 463 = 462 := step (p := 463) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi926 : Nat.totient 926 = 462 := step (p := 2) (m := 463) (by decide +kernel) (by decide) phi463 (by decide +kernel)
theorem cell463 : Covered 463 464 := singleton (i := 463) (by rw [show 2*463 = 926 by decide, phi926]; decide +kernel)
theorem grid462x464 : Covered 462 464 := pair cell462 cell463
theorem grid461x464 : Covered 461 464 := pair cell461 grid462x464
theorem grid459x464 : Covered 459 464 := pair grid459x461 grid461x464
theorem grid455x464 : Covered 455 464 := pair grid455x459 grid459x464
theorem phi928 : Nat.totient 928 = 448 := step (p := 2) (m := 464) (by decide +kernel) (by decide) phi464 (by decide +kernel)
theorem cell464 : Covered 464 465 := singleton (i := 464) (by rw [show 2*464 = 928 by decide, phi928]; decide +kernel)
theorem phi465 : Nat.totient 465 = 240 := step (p := 3) (m := 155) (by decide +kernel) (by decide) phi155 (by decide +kernel)
theorem phi930 : Nat.totient 930 = 240 := step (p := 2) (m := 465) (by decide +kernel) (by decide) phi465 (by decide +kernel)
theorem cell465 : Covered 465 466 := singleton (i := 465) (by rw [show 2*465 = 930 by decide, phi930]; decide +kernel)
theorem grid464x466 : Covered 464 466 := pair cell464 cell465
theorem phi932 : Nat.totient 932 = 464 := step (p := 2) (m := 466) (by decide +kernel) (by decide) phi466 (by decide +kernel)
theorem cell466 : Covered 466 467 := singleton (i := 466) (by rw [show 2*466 = 932 by decide, phi932]; decide +kernel)
theorem phi467 : Nat.totient 467 = 466 := step (p := 467) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi934 : Nat.totient 934 = 466 := step (p := 2) (m := 467) (by decide +kernel) (by decide) phi467 (by decide +kernel)
theorem cell467 : Covered 467 468 := singleton (i := 467) (by rw [show 2*467 = 934 by decide, phi934]; decide +kernel)
theorem grid466x468 : Covered 466 468 := pair cell466 cell467
theorem grid464x468 : Covered 464 468 := pair grid464x466 grid466x468
theorem phi936 : Nat.totient 936 = 288 := step (p := 2) (m := 468) (by decide +kernel) (by decide) phi468 (by decide +kernel)
theorem cell468 : Covered 468 469 := singleton (i := 468) (by rw [show 2*468 = 936 by decide, phi936]; decide +kernel)
theorem phi469 : Nat.totient 469 = 396 := step (p := 7) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi938 : Nat.totient 938 = 396 := step (p := 2) (m := 469) (by decide +kernel) (by decide) phi469 (by decide +kernel)
theorem cell469 : Covered 469 470 := singleton (i := 469) (by rw [show 2*469 = 938 by decide, phi938]; decide +kernel)
theorem grid468x470 : Covered 468 470 := pair cell468 cell469
theorem phi940 : Nat.totient 940 = 368 := step (p := 2) (m := 470) (by decide +kernel) (by decide) phi470 (by decide +kernel)
theorem cell470 : Covered 470 471 := singleton (i := 470) (by rw [show 2*470 = 940 by decide, phi940]; decide +kernel)
theorem phi471 : Nat.totient 471 = 312 := step (p := 3) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi942 : Nat.totient 942 = 312 := step (p := 2) (m := 471) (by decide +kernel) (by decide) phi471 (by decide +kernel)
theorem cell471 : Covered 471 472 := singleton (i := 471) (by rw [show 2*471 = 942 by decide, phi942]; decide +kernel)
theorem phi944 : Nat.totient 944 = 464 := step (p := 2) (m := 472) (by decide +kernel) (by decide) phi472 (by decide +kernel)
theorem cell472 : Covered 472 473 := singleton (i := 472) (by rw [show 2*472 = 944 by decide, phi944]; decide +kernel)
theorem grid471x473 : Covered 471 473 := pair cell471 cell472
theorem grid470x473 : Covered 470 473 := pair cell470 grid471x473
theorem grid468x473 : Covered 468 473 := pair grid468x470 grid470x473
theorem grid464x473 : Covered 464 473 := pair grid464x468 grid468x473
theorem grid455x473 : Covered 455 473 := pair grid455x464 grid464x473
theorem grid437x473 : Covered 437 473 := pair grid437x455 grid455x473
theorem phi473 : Nat.totient 473 = 420 := step (p := 11) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi946 : Nat.totient 946 = 420 := step (p := 2) (m := 473) (by decide +kernel) (by decide) phi473 (by decide +kernel)
theorem cell473 : Covered 473 474 := singleton (i := 473) (by rw [show 2*473 = 946 by decide, phi946]; decide +kernel)
theorem phi948 : Nat.totient 948 = 312 := step (p := 2) (m := 474) (by decide +kernel) (by decide) phi474 (by decide +kernel)
theorem cell474 : Covered 474 475 := singleton (i := 474) (by rw [show 2*474 = 948 by decide, phi948]; decide +kernel)
theorem grid473x475 : Covered 473 475 := pair cell473 cell474
theorem phi475 : Nat.totient 475 = 360 := step (p := 5) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
theorem phi950 : Nat.totient 950 = 360 := step (p := 2) (m := 475) (by decide +kernel) (by decide) phi475 (by decide +kernel)
theorem cell475 : Covered 475 476 := singleton (i := 475) (by rw [show 2*475 = 950 by decide, phi950]; decide +kernel)
theorem phi952 : Nat.totient 952 = 384 := step (p := 2) (m := 476) (by decide +kernel) (by decide) phi476 (by decide +kernel)
theorem cell476 : Covered 476 477 := singleton (i := 476) (by rw [show 2*476 = 952 by decide, phi952]; decide +kernel)
theorem grid475x477 : Covered 475 477 := pair cell475 cell476
theorem grid473x477 : Covered 473 477 := pair grid473x475 grid475x477
theorem phi477 : Nat.totient 477 = 312 := step (p := 3) (m := 159) (by decide +kernel) (by decide) phi159 (by decide +kernel)
theorem phi954 : Nat.totient 954 = 312 := step (p := 2) (m := 477) (by decide +kernel) (by decide) phi477 (by decide +kernel)
theorem cell477 : Covered 477 478 := singleton (i := 477) (by rw [show 2*477 = 954 by decide, phi954]; decide +kernel)
theorem phi956 : Nat.totient 956 = 476 := step (p := 2) (m := 478) (by decide +kernel) (by decide) phi478 (by decide +kernel)
theorem cell478 : Covered 478 479 := singleton (i := 478) (by rw [show 2*478 = 956 by decide, phi956]; decide +kernel)
theorem grid477x479 : Covered 477 479 := pair cell477 cell478
theorem phi479 : Nat.totient 479 = 478 := step (p := 479) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi958 : Nat.totient 958 = 478 := step (p := 2) (m := 479) (by decide +kernel) (by decide) phi479 (by decide +kernel)
theorem cell479 : Covered 479 480 := singleton (i := 479) (by rw [show 2*479 = 958 by decide, phi958]; decide +kernel)
theorem phi960 : Nat.totient 960 = 256 := step (p := 2) (m := 480) (by decide +kernel) (by decide) phi480 (by decide +kernel)
theorem cell480 : Covered 480 481 := singleton (i := 480) (by rw [show 2*480 = 960 by decide, phi960]; decide +kernel)
theorem phi481 : Nat.totient 481 = 432 := step (p := 13) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi962 : Nat.totient 962 = 432 := step (p := 2) (m := 481) (by decide +kernel) (by decide) phi481 (by decide +kernel)
theorem cell481 : Covered 481 482 := singleton (i := 481) (by rw [show 2*481 = 962 by decide, phi962]; decide +kernel)
theorem grid480x482 : Covered 480 482 := pair cell480 cell481
theorem grid479x482 : Covered 479 482 := pair cell479 grid480x482
theorem grid477x482 : Covered 477 482 := pair grid477x479 grid479x482
theorem grid473x482 : Covered 473 482 := pair grid473x477 grid477x482
theorem phi964 : Nat.totient 964 = 480 := step (p := 2) (m := 482) (by decide +kernel) (by decide) phi482 (by decide +kernel)
theorem cell482 : Covered 482 483 := singleton (i := 482) (by rw [show 2*482 = 964 by decide, phi964]; decide +kernel)
theorem phi483 : Nat.totient 483 = 264 := step (p := 3) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem phi966 : Nat.totient 966 = 264 := step (p := 2) (m := 483) (by decide +kernel) (by decide) phi483 (by decide +kernel)
theorem cell483 : Covered 483 484 := singleton (i := 483) (by rw [show 2*483 = 966 by decide, phi966]; decide +kernel)
theorem grid482x484 : Covered 482 484 := pair cell482 cell483
theorem phi968 : Nat.totient 968 = 440 := step (p := 2) (m := 484) (by decide +kernel) (by decide) phi484 (by decide +kernel)
theorem cell484 : Covered 484 485 := singleton (i := 484) (by rw [show 2*484 = 968 by decide, phi968]; decide +kernel)
theorem phi485 : Nat.totient 485 = 384 := step (p := 5) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi970 : Nat.totient 970 = 384 := step (p := 2) (m := 485) (by decide +kernel) (by decide) phi485 (by decide +kernel)
theorem cell485 : Covered 485 486 := singleton (i := 485) (by rw [show 2*485 = 970 by decide, phi970]; decide +kernel)
theorem grid484x486 : Covered 484 486 := pair cell484 cell485
theorem grid482x486 : Covered 482 486 := pair grid482x484 grid484x486
theorem phi972 : Nat.totient 972 = 324 := step (p := 2) (m := 486) (by decide +kernel) (by decide) phi486 (by decide +kernel)
theorem cell486 : Covered 486 487 := singleton (i := 486) (by rw [show 2*486 = 972 by decide, phi972]; decide +kernel)
theorem phi487 : Nat.totient 487 = 486 := step (p := 487) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi974 : Nat.totient 974 = 486 := step (p := 2) (m := 487) (by decide +kernel) (by decide) phi487 (by decide +kernel)
theorem cell487 : Covered 487 488 := singleton (i := 487) (by rw [show 2*487 = 974 by decide, phi974]; decide +kernel)
theorem grid486x488 : Covered 486 488 := pair cell486 cell487
theorem phi976 : Nat.totient 976 = 480 := step (p := 2) (m := 488) (by decide +kernel) (by decide) phi488 (by decide +kernel)
theorem cell488 : Covered 488 489 := singleton (i := 488) (by rw [show 2*488 = 976 by decide, phi976]; decide +kernel)
theorem phi489 : Nat.totient 489 = 324 := step (p := 3) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi978 : Nat.totient 978 = 324 := step (p := 2) (m := 489) (by decide +kernel) (by decide) phi489 (by decide +kernel)
theorem cell489 : Covered 489 490 := singleton (i := 489) (by rw [show 2*489 = 978 by decide, phi978]; decide +kernel)
theorem phi980 : Nat.totient 980 = 336 := step (p := 2) (m := 490) (by decide +kernel) (by decide) phi490 (by decide +kernel)
theorem cell490 : Covered 490 491 := singleton (i := 490) (by rw [show 2*490 = 980 by decide, phi980]; decide +kernel)
theorem grid489x491 : Covered 489 491 := pair cell489 cell490
theorem grid488x491 : Covered 488 491 := pair cell488 grid489x491
theorem grid486x491 : Covered 486 491 := pair grid486x488 grid488x491
theorem grid482x491 : Covered 482 491 := pair grid482x486 grid486x491
theorem grid473x491 : Covered 473 491 := pair grid473x482 grid482x491
theorem phi491 : Nat.totient 491 = 490 := step (p := 491) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi982 : Nat.totient 982 = 490 := step (p := 2) (m := 491) (by decide +kernel) (by decide) phi491 (by decide +kernel)
theorem cell491 : Covered 491 492 := singleton (i := 491) (by rw [show 2*491 = 982 by decide, phi982]; decide +kernel)
theorem phi984 : Nat.totient 984 = 320 := step (p := 2) (m := 492) (by decide +kernel) (by decide) phi492 (by decide +kernel)
theorem cell492 : Covered 492 493 := singleton (i := 492) (by rw [show 2*492 = 984 by decide, phi984]; decide +kernel)
theorem grid491x493 : Covered 491 493 := pair cell491 cell492
theorem phi493 : Nat.totient 493 = 448 := step (p := 17) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi986 : Nat.totient 986 = 448 := step (p := 2) (m := 493) (by decide +kernel) (by decide) phi493 (by decide +kernel)
theorem cell493 : Covered 493 494 := singleton (i := 493) (by rw [show 2*493 = 986 by decide, phi986]; decide +kernel)
theorem phi988 : Nat.totient 988 = 432 := step (p := 2) (m := 494) (by decide +kernel) (by decide) phi494 (by decide +kernel)
theorem cell494 : Covered 494 495 := singleton (i := 494) (by rw [show 2*494 = 988 by decide, phi988]; decide +kernel)
theorem grid493x495 : Covered 493 495 := pair cell493 cell494
theorem grid491x495 : Covered 491 495 := pair grid491x493 grid493x495
theorem phi495 : Nat.totient 495 = 240 := step (p := 3) (m := 165) (by decide +kernel) (by decide) phi165 (by decide +kernel)
theorem phi990 : Nat.totient 990 = 240 := step (p := 2) (m := 495) (by decide +kernel) (by decide) phi495 (by decide +kernel)
theorem cell495 : Covered 495 496 := singleton (i := 495) (by rw [show 2*495 = 990 by decide, phi990]; decide +kernel)
theorem phi992 : Nat.totient 992 = 480 := step (p := 2) (m := 496) (by decide +kernel) (by decide) phi496 (by decide +kernel)
theorem cell496 : Covered 496 497 := singleton (i := 496) (by rw [show 2*496 = 992 by decide, phi992]; decide +kernel)
theorem grid495x497 : Covered 495 497 := pair cell495 cell496
theorem phi497 : Nat.totient 497 = 420 := step (p := 7) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi994 : Nat.totient 994 = 420 := step (p := 2) (m := 497) (by decide +kernel) (by decide) phi497 (by decide +kernel)
theorem cell497 : Covered 497 498 := singleton (i := 497) (by rw [show 2*497 = 994 by decide, phi994]; decide +kernel)
theorem phi996 : Nat.totient 996 = 328 := step (p := 2) (m := 498) (by decide +kernel) (by decide) phi498 (by decide +kernel)
theorem cell498 : Covered 498 499 := singleton (i := 498) (by rw [show 2*498 = 996 by decide, phi996]; decide +kernel)
theorem phi499 : Nat.totient 499 = 498 := step (p := 499) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)

end GoldbachEnergy.TailGrid
