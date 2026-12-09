module

public import SideTail.TotientGridPart01

@[expose] public section
namespace GoldbachEnergy.TailGrid
set_option maxRecDepth 5000
theorem phi998 : Nat.totient 998 = 498 := step (p := 2) (m := 499) (by decide +kernel) (by decide) phi499 (by decide +kernel)
theorem cell499 : Covered 499 500 := singleton (i := 499) (by rw [show 2*499 = 998 by decide, phi998]; decide +kernel)
theorem grid498x500 : Covered 498 500 := pair cell498 cell499
theorem grid497x500 : Covered 497 500 := pair cell497 grid498x500
theorem grid495x500 : Covered 495 500 := pair grid495x497 grid497x500
theorem grid491x500 : Covered 491 500 := pair grid491x495 grid495x500
theorem phi1000 : Nat.totient 1000 = 400 := step (p := 2) (m := 500) (by decide +kernel) (by decide) phi500 (by decide +kernel)
theorem cell500 : Covered 500 501 := singleton (i := 500) (by rw [show 2*500 = 1000 by decide, phi1000]; decide +kernel)
theorem phi501 : Nat.totient 501 = 332 := step (p := 3) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
theorem phi1002 : Nat.totient 1002 = 332 := step (p := 2) (m := 501) (by decide +kernel) (by decide) phi501 (by decide +kernel)
theorem cell501 : Covered 501 502 := singleton (i := 501) (by rw [show 2*501 = 1002 by decide, phi1002]; decide +kernel)
theorem grid500x502 : Covered 500 502 := pair cell500 cell501
theorem phi1004 : Nat.totient 1004 = 500 := step (p := 2) (m := 502) (by decide +kernel) (by decide) phi502 (by decide +kernel)
theorem cell502 : Covered 502 503 := singleton (i := 502) (by rw [show 2*502 = 1004 by decide, phi1004]; decide +kernel)
theorem phi503 : Nat.totient 503 = 502 := step (p := 503) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1006 : Nat.totient 1006 = 502 := step (p := 2) (m := 503) (by decide +kernel) (by decide) phi503 (by decide +kernel)
theorem cell503 : Covered 503 504 := singleton (i := 503) (by rw [show 2*503 = 1006 by decide, phi1006]; decide +kernel)
theorem phi1008 : Nat.totient 1008 = 288 := step (p := 2) (m := 504) (by decide +kernel) (by decide) phi504 (by decide +kernel)
theorem cell504 : Covered 504 505 := singleton (i := 504) (by rw [show 2*504 = 1008 by decide, phi1008]; decide +kernel)
theorem grid503x505 : Covered 503 505 := pair cell503 cell504
theorem grid502x505 : Covered 502 505 := pair cell502 grid503x505
theorem grid500x505 : Covered 500 505 := pair grid500x502 grid502x505
theorem phi505 : Nat.totient 505 = 400 := step (p := 5) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi1010 : Nat.totient 1010 = 400 := step (p := 2) (m := 505) (by decide +kernel) (by decide) phi505 (by decide +kernel)
theorem cell505 : Covered 505 506 := singleton (i := 505) (by rw [show 2*505 = 1010 by decide, phi1010]; decide +kernel)
theorem phi1012 : Nat.totient 1012 = 440 := step (p := 2) (m := 506) (by decide +kernel) (by decide) phi506 (by decide +kernel)
theorem cell506 : Covered 506 507 := singleton (i := 506) (by rw [show 2*506 = 1012 by decide, phi1012]; decide +kernel)
theorem grid505x507 : Covered 505 507 := pair cell505 cell506
theorem phi507 : Nat.totient 507 = 312 := step (p := 3) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
theorem phi1014 : Nat.totient 1014 = 312 := step (p := 2) (m := 507) (by decide +kernel) (by decide) phi507 (by decide +kernel)
theorem cell507 : Covered 507 508 := singleton (i := 507) (by rw [show 2*507 = 1014 by decide, phi1014]; decide +kernel)
theorem phi1016 : Nat.totient 1016 = 504 := step (p := 2) (m := 508) (by decide +kernel) (by decide) phi508 (by decide +kernel)
theorem cell508 : Covered 508 509 := singleton (i := 508) (by rw [show 2*508 = 1016 by decide, phi1016]; decide +kernel)
theorem phi509 : Nat.totient 509 = 508 := step (p := 509) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1018 : Nat.totient 1018 = 508 := step (p := 2) (m := 509) (by decide +kernel) (by decide) phi509 (by decide +kernel)
theorem cell509 : Covered 509 510 := singleton (i := 509) (by rw [show 2*509 = 1018 by decide, phi1018]; decide +kernel)
theorem grid508x510 : Covered 508 510 := pair cell508 cell509
theorem grid507x510 : Covered 507 510 := pair cell507 grid508x510
theorem grid505x510 : Covered 505 510 := pair grid505x507 grid507x510
theorem grid500x510 : Covered 500 510 := pair grid500x505 grid505x510
theorem grid491x510 : Covered 491 510 := pair grid491x500 grid500x510
theorem grid473x510 : Covered 473 510 := pair grid473x491 grid491x510
theorem grid437x510 : Covered 437 510 := pair grid437x473 grid473x510
theorem phi1020 : Nat.totient 1020 = 256 := step (p := 2) (m := 510) (by decide +kernel) (by decide) phi510 (by decide +kernel)
theorem cell510 : Covered 510 511 := singleton (i := 510) (by rw [show 2*510 = 1020 by decide, phi1020]; decide +kernel)
theorem phi511 : Nat.totient 511 = 432 := step (p := 7) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi1022 : Nat.totient 1022 = 432 := step (p := 2) (m := 511) (by decide +kernel) (by decide) phi511 (by decide +kernel)
theorem cell511 : Covered 511 512 := singleton (i := 511) (by rw [show 2*511 = 1022 by decide, phi1022]; decide +kernel)
theorem grid510x512 : Covered 510 512 := pair cell510 cell511
theorem phi1024 : Nat.totient 1024 = 512 := step (p := 2) (m := 512) (by decide +kernel) (by decide) phi512 (by decide +kernel)
theorem cell512 : Covered 512 513 := singleton (i := 512) (by rw [show 2*512 = 1024 by decide, phi1024]; decide +kernel)
theorem phi513 : Nat.totient 513 = 324 := step (p := 3) (m := 171) (by decide +kernel) (by decide) phi171 (by decide +kernel)
theorem phi1026 : Nat.totient 1026 = 324 := step (p := 2) (m := 513) (by decide +kernel) (by decide) phi513 (by decide +kernel)
theorem cell513 : Covered 513 514 := singleton (i := 513) (by rw [show 2*513 = 1026 by decide, phi1026]; decide +kernel)
theorem grid512x514 : Covered 512 514 := pair cell512 cell513
theorem grid510x514 : Covered 510 514 := pair grid510x512 grid512x514
theorem phi1028 : Nat.totient 1028 = 512 := step (p := 2) (m := 514) (by decide +kernel) (by decide) phi514 (by decide +kernel)
theorem cell514 : Covered 514 515 := singleton (i := 514) (by rw [show 2*514 = 1028 by decide, phi1028]; decide +kernel)
theorem phi515 : Nat.totient 515 = 408 := step (p := 5) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi1030 : Nat.totient 1030 = 408 := step (p := 2) (m := 515) (by decide +kernel) (by decide) phi515 (by decide +kernel)
theorem cell515 : Covered 515 516 := singleton (i := 515) (by rw [show 2*515 = 1030 by decide, phi1030]; decide +kernel)
theorem grid514x516 : Covered 514 516 := pair cell514 cell515
theorem phi1032 : Nat.totient 1032 = 336 := step (p := 2) (m := 516) (by decide +kernel) (by decide) phi516 (by decide +kernel)
theorem cell516 : Covered 516 517 := singleton (i := 516) (by rw [show 2*516 = 1032 by decide, phi1032]; decide +kernel)
theorem phi517 : Nat.totient 517 = 460 := step (p := 11) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi1034 : Nat.totient 1034 = 460 := step (p := 2) (m := 517) (by decide +kernel) (by decide) phi517 (by decide +kernel)
theorem cell517 : Covered 517 518 := singleton (i := 517) (by rw [show 2*517 = 1034 by decide, phi1034]; decide +kernel)
theorem phi1036 : Nat.totient 1036 = 432 := step (p := 2) (m := 518) (by decide +kernel) (by decide) phi518 (by decide +kernel)
theorem cell518 : Covered 518 519 := singleton (i := 518) (by rw [show 2*518 = 1036 by decide, phi1036]; decide +kernel)
theorem grid517x519 : Covered 517 519 := pair cell517 cell518
theorem grid516x519 : Covered 516 519 := pair cell516 grid517x519
theorem grid514x519 : Covered 514 519 := pair grid514x516 grid516x519
theorem grid510x519 : Covered 510 519 := pair grid510x514 grid514x519
theorem phi519 : Nat.totient 519 = 344 := step (p := 3) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem phi1038 : Nat.totient 1038 = 344 := step (p := 2) (m := 519) (by decide +kernel) (by decide) phi519 (by decide +kernel)
theorem cell519 : Covered 519 520 := singleton (i := 519) (by rw [show 2*519 = 1038 by decide, phi1038]; decide +kernel)
theorem phi1040 : Nat.totient 1040 = 384 := step (p := 2) (m := 520) (by decide +kernel) (by decide) phi520 (by decide +kernel)
theorem cell520 : Covered 520 521 := singleton (i := 520) (by rw [show 2*520 = 1040 by decide, phi1040]; decide +kernel)
theorem grid519x521 : Covered 519 521 := pair cell519 cell520
theorem phi521 : Nat.totient 521 = 520 := step (p := 521) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1042 : Nat.totient 1042 = 520 := step (p := 2) (m := 521) (by decide +kernel) (by decide) phi521 (by decide +kernel)
theorem cell521 : Covered 521 522 := singleton (i := 521) (by rw [show 2*521 = 1042 by decide, phi1042]; decide +kernel)
theorem phi1044 : Nat.totient 1044 = 336 := step (p := 2) (m := 522) (by decide +kernel) (by decide) phi522 (by decide +kernel)
theorem cell522 : Covered 522 523 := singleton (i := 522) (by rw [show 2*522 = 1044 by decide, phi1044]; decide +kernel)
theorem grid521x523 : Covered 521 523 := pair cell521 cell522
theorem grid519x523 : Covered 519 523 := pair grid519x521 grid521x523
theorem phi523 : Nat.totient 523 = 522 := step (p := 523) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1046 : Nat.totient 1046 = 522 := step (p := 2) (m := 523) (by decide +kernel) (by decide) phi523 (by decide +kernel)
theorem cell523 : Covered 523 524 := singleton (i := 523) (by rw [show 2*523 = 1046 by decide, phi1046]; decide +kernel)
theorem phi1048 : Nat.totient 1048 = 520 := step (p := 2) (m := 524) (by decide +kernel) (by decide) phi524 (by decide +kernel)
theorem cell524 : Covered 524 525 := singleton (i := 524) (by rw [show 2*524 = 1048 by decide, phi1048]; decide +kernel)
theorem grid523x525 : Covered 523 525 := pair cell523 cell524
theorem phi525 : Nat.totient 525 = 240 := step (p := 3) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem phi1050 : Nat.totient 1050 = 240 := step (p := 2) (m := 525) (by decide +kernel) (by decide) phi525 (by decide +kernel)
theorem cell525 : Covered 525 526 := singleton (i := 525) (by rw [show 2*525 = 1050 by decide, phi1050]; decide +kernel)
theorem phi1052 : Nat.totient 1052 = 524 := step (p := 2) (m := 526) (by decide +kernel) (by decide) phi526 (by decide +kernel)
theorem cell526 : Covered 526 527 := singleton (i := 526) (by rw [show 2*526 = 1052 by decide, phi1052]; decide +kernel)
theorem phi527 : Nat.totient 527 = 480 := step (p := 17) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi1054 : Nat.totient 1054 = 480 := step (p := 2) (m := 527) (by decide +kernel) (by decide) phi527 (by decide +kernel)
theorem cell527 : Covered 527 528 := singleton (i := 527) (by rw [show 2*527 = 1054 by decide, phi1054]; decide +kernel)
theorem grid526x528 : Covered 526 528 := pair cell526 cell527
theorem grid525x528 : Covered 525 528 := pair cell525 grid526x528
theorem grid523x528 : Covered 523 528 := pair grid523x525 grid525x528
theorem grid519x528 : Covered 519 528 := pair grid519x523 grid523x528
theorem grid510x528 : Covered 510 528 := pair grid510x519 grid519x528
theorem phi1056 : Nat.totient 1056 = 320 := step (p := 2) (m := 528) (by decide +kernel) (by decide) phi528 (by decide +kernel)
theorem cell528 : Covered 528 529 := singleton (i := 528) (by rw [show 2*528 = 1056 by decide, phi1056]; decide +kernel)
theorem phi529 : Nat.totient 529 = 506 := step (p := 23) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi1058 : Nat.totient 1058 = 506 := step (p := 2) (m := 529) (by decide +kernel) (by decide) phi529 (by decide +kernel)
theorem cell529 : Covered 529 530 := singleton (i := 529) (by rw [show 2*529 = 1058 by decide, phi1058]; decide +kernel)
theorem grid528x530 : Covered 528 530 := pair cell528 cell529
theorem phi1060 : Nat.totient 1060 = 416 := step (p := 2) (m := 530) (by decide +kernel) (by decide) phi530 (by decide +kernel)
theorem cell530 : Covered 530 531 := singleton (i := 530) (by rw [show 2*530 = 1060 by decide, phi1060]; decide +kernel)
theorem phi531 : Nat.totient 531 = 348 := step (p := 3) (m := 177) (by decide +kernel) (by decide) phi177 (by decide +kernel)
theorem phi1062 : Nat.totient 1062 = 348 := step (p := 2) (m := 531) (by decide +kernel) (by decide) phi531 (by decide +kernel)
theorem cell531 : Covered 531 532 := singleton (i := 531) (by rw [show 2*531 = 1062 by decide, phi1062]; decide +kernel)
theorem grid530x532 : Covered 530 532 := pair cell530 cell531
theorem grid528x532 : Covered 528 532 := pair grid528x530 grid530x532
theorem phi1064 : Nat.totient 1064 = 432 := step (p := 2) (m := 532) (by decide +kernel) (by decide) phi532 (by decide +kernel)
theorem cell532 : Covered 532 533 := singleton (i := 532) (by rw [show 2*532 = 1064 by decide, phi1064]; decide +kernel)
theorem phi533 : Nat.totient 533 = 480 := step (p := 13) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi1066 : Nat.totient 1066 = 480 := step (p := 2) (m := 533) (by decide +kernel) (by decide) phi533 (by decide +kernel)
theorem cell533 : Covered 533 534 := singleton (i := 533) (by rw [show 2*533 = 1066 by decide, phi1066]; decide +kernel)
theorem grid532x534 : Covered 532 534 := pair cell532 cell533
theorem phi1068 : Nat.totient 1068 = 352 := step (p := 2) (m := 534) (by decide +kernel) (by decide) phi534 (by decide +kernel)
theorem cell534 : Covered 534 535 := singleton (i := 534) (by rw [show 2*534 = 1068 by decide, phi1068]; decide +kernel)
theorem phi535 : Nat.totient 535 = 424 := step (p := 5) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi1070 : Nat.totient 1070 = 424 := step (p := 2) (m := 535) (by decide +kernel) (by decide) phi535 (by decide +kernel)
theorem cell535 : Covered 535 536 := singleton (i := 535) (by rw [show 2*535 = 1070 by decide, phi1070]; decide +kernel)
theorem phi1072 : Nat.totient 1072 = 528 := step (p := 2) (m := 536) (by decide +kernel) (by decide) phi536 (by decide +kernel)
theorem cell536 : Covered 536 537 := singleton (i := 536) (by rw [show 2*536 = 1072 by decide, phi1072]; decide +kernel)
theorem grid535x537 : Covered 535 537 := pair cell535 cell536
theorem grid534x537 : Covered 534 537 := pair cell534 grid535x537
theorem grid532x537 : Covered 532 537 := pair grid532x534 grid534x537
theorem grid528x537 : Covered 528 537 := pair grid528x532 grid532x537
theorem phi537 : Nat.totient 537 = 356 := step (p := 3) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem phi1074 : Nat.totient 1074 = 356 := step (p := 2) (m := 537) (by decide +kernel) (by decide) phi537 (by decide +kernel)
theorem cell537 : Covered 537 538 := singleton (i := 537) (by rw [show 2*537 = 1074 by decide, phi1074]; decide +kernel)
theorem phi1076 : Nat.totient 1076 = 536 := step (p := 2) (m := 538) (by decide +kernel) (by decide) phi538 (by decide +kernel)
theorem cell538 : Covered 538 539 := singleton (i := 538) (by rw [show 2*538 = 1076 by decide, phi1076]; decide +kernel)
theorem grid537x539 : Covered 537 539 := pair cell537 cell538
theorem phi539 : Nat.totient 539 = 420 := step (p := 7) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem phi1078 : Nat.totient 1078 = 420 := step (p := 2) (m := 539) (by decide +kernel) (by decide) phi539 (by decide +kernel)
theorem cell539 : Covered 539 540 := singleton (i := 539) (by rw [show 2*539 = 1078 by decide, phi1078]; decide +kernel)
theorem phi1080 : Nat.totient 1080 = 288 := step (p := 2) (m := 540) (by decide +kernel) (by decide) phi540 (by decide +kernel)
theorem cell540 : Covered 540 541 := singleton (i := 540) (by rw [show 2*540 = 1080 by decide, phi1080]; decide +kernel)
theorem grid539x541 : Covered 539 541 := pair cell539 cell540
theorem grid537x541 : Covered 537 541 := pair grid537x539 grid539x541
theorem phi541 : Nat.totient 541 = 540 := step (p := 541) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1082 : Nat.totient 1082 = 540 := step (p := 2) (m := 541) (by decide +kernel) (by decide) phi541 (by decide +kernel)
theorem cell541 : Covered 541 542 := singleton (i := 541) (by rw [show 2*541 = 1082 by decide, phi1082]; decide +kernel)
theorem phi1084 : Nat.totient 1084 = 540 := step (p := 2) (m := 542) (by decide +kernel) (by decide) phi542 (by decide +kernel)
theorem cell542 : Covered 542 543 := singleton (i := 542) (by rw [show 2*542 = 1084 by decide, phi1084]; decide +kernel)
theorem grid541x543 : Covered 541 543 := pair cell541 cell542
theorem phi543 : Nat.totient 543 = 360 := step (p := 3) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem phi1086 : Nat.totient 1086 = 360 := step (p := 2) (m := 543) (by decide +kernel) (by decide) phi543 (by decide +kernel)
theorem cell543 : Covered 543 544 := singleton (i := 543) (by rw [show 2*543 = 1086 by decide, phi1086]; decide +kernel)
theorem phi1088 : Nat.totient 1088 = 512 := step (p := 2) (m := 544) (by decide +kernel) (by decide) phi544 (by decide +kernel)
theorem cell544 : Covered 544 545 := singleton (i := 544) (by rw [show 2*544 = 1088 by decide, phi1088]; decide +kernel)
theorem phi545 : Nat.totient 545 = 432 := step (p := 5) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi1090 : Nat.totient 1090 = 432 := step (p := 2) (m := 545) (by decide +kernel) (by decide) phi545 (by decide +kernel)
theorem cell545 : Covered 545 546 := singleton (i := 545) (by rw [show 2*545 = 1090 by decide, phi1090]; decide +kernel)
theorem grid544x546 : Covered 544 546 := pair cell544 cell545
theorem grid543x546 : Covered 543 546 := pair cell543 grid544x546
theorem grid541x546 : Covered 541 546 := pair grid541x543 grid543x546
theorem grid537x546 : Covered 537 546 := pair grid537x541 grid541x546
theorem grid528x546 : Covered 528 546 := pair grid528x537 grid537x546
theorem grid510x546 : Covered 510 546 := pair grid510x528 grid528x546
theorem phi1092 : Nat.totient 1092 = 288 := step (p := 2) (m := 546) (by decide +kernel) (by decide) phi546 (by decide +kernel)
theorem cell546 : Covered 546 547 := singleton (i := 546) (by rw [show 2*546 = 1092 by decide, phi1092]; decide +kernel)
theorem phi547 : Nat.totient 547 = 546 := step (p := 547) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1094 : Nat.totient 1094 = 546 := step (p := 2) (m := 547) (by decide +kernel) (by decide) phi547 (by decide +kernel)
theorem cell547 : Covered 547 548 := singleton (i := 547) (by rw [show 2*547 = 1094 by decide, phi1094]; decide +kernel)
theorem grid546x548 : Covered 546 548 := pair cell546 cell547
theorem phi1096 : Nat.totient 1096 = 544 := step (p := 2) (m := 548) (by decide +kernel) (by decide) phi548 (by decide +kernel)
theorem cell548 : Covered 548 549 := singleton (i := 548) (by rw [show 2*548 = 1096 by decide, phi1096]; decide +kernel)
theorem phi549 : Nat.totient 549 = 360 := step (p := 3) (m := 183) (by decide +kernel) (by decide) phi183 (by decide +kernel)
theorem phi1098 : Nat.totient 1098 = 360 := step (p := 2) (m := 549) (by decide +kernel) (by decide) phi549 (by decide +kernel)
theorem cell549 : Covered 549 550 := singleton (i := 549) (by rw [show 2*549 = 1098 by decide, phi1098]; decide +kernel)
theorem grid548x550 : Covered 548 550 := pair cell548 cell549
theorem grid546x550 : Covered 546 550 := pair grid546x548 grid548x550
theorem phi1100 : Nat.totient 1100 = 400 := step (p := 2) (m := 550) (by decide +kernel) (by decide) phi550 (by decide +kernel)
theorem cell550 : Covered 550 551 := singleton (i := 550) (by rw [show 2*550 = 1100 by decide, phi1100]; decide +kernel)
theorem phi551 : Nat.totient 551 = 504 := step (p := 19) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi1102 : Nat.totient 1102 = 504 := step (p := 2) (m := 551) (by decide +kernel) (by decide) phi551 (by decide +kernel)
theorem cell551 : Covered 551 552 := singleton (i := 551) (by rw [show 2*551 = 1102 by decide, phi1102]; decide +kernel)
theorem grid550x552 : Covered 550 552 := pair cell550 cell551
theorem phi1104 : Nat.totient 1104 = 352 := step (p := 2) (m := 552) (by decide +kernel) (by decide) phi552 (by decide +kernel)
theorem cell552 : Covered 552 553 := singleton (i := 552) (by rw [show 2*552 = 1104 by decide, phi1104]; decide +kernel)
theorem phi553 : Nat.totient 553 = 468 := step (p := 7) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi1106 : Nat.totient 1106 = 468 := step (p := 2) (m := 553) (by decide +kernel) (by decide) phi553 (by decide +kernel)
theorem cell553 : Covered 553 554 := singleton (i := 553) (by rw [show 2*553 = 1106 by decide, phi1106]; decide +kernel)
theorem phi1108 : Nat.totient 1108 = 552 := step (p := 2) (m := 554) (by decide +kernel) (by decide) phi554 (by decide +kernel)
theorem cell554 : Covered 554 555 := singleton (i := 554) (by rw [show 2*554 = 1108 by decide, phi1108]; decide +kernel)
theorem grid553x555 : Covered 553 555 := pair cell553 cell554
theorem grid552x555 : Covered 552 555 := pair cell552 grid553x555
theorem grid550x555 : Covered 550 555 := pair grid550x552 grid552x555
theorem grid546x555 : Covered 546 555 := pair grid546x550 grid550x555
theorem phi555 : Nat.totient 555 = 288 := step (p := 3) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem phi1110 : Nat.totient 1110 = 288 := step (p := 2) (m := 555) (by decide +kernel) (by decide) phi555 (by decide +kernel)
theorem cell555 : Covered 555 556 := singleton (i := 555) (by rw [show 2*555 = 1110 by decide, phi1110]; decide +kernel)
theorem phi1112 : Nat.totient 1112 = 552 := step (p := 2) (m := 556) (by decide +kernel) (by decide) phi556 (by decide +kernel)
theorem cell556 : Covered 556 557 := singleton (i := 556) (by rw [show 2*556 = 1112 by decide, phi1112]; decide +kernel)
theorem grid555x557 : Covered 555 557 := pair cell555 cell556
theorem phi557 : Nat.totient 557 = 556 := step (p := 557) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1114 : Nat.totient 1114 = 556 := step (p := 2) (m := 557) (by decide +kernel) (by decide) phi557 (by decide +kernel)
theorem cell557 : Covered 557 558 := singleton (i := 557) (by rw [show 2*557 = 1114 by decide, phi1114]; decide +kernel)
theorem phi1116 : Nat.totient 1116 = 360 := step (p := 2) (m := 558) (by decide +kernel) (by decide) phi558 (by decide +kernel)
theorem cell558 : Covered 558 559 := singleton (i := 558) (by rw [show 2*558 = 1116 by decide, phi1116]; decide +kernel)
theorem grid557x559 : Covered 557 559 := pair cell557 cell558
theorem grid555x559 : Covered 555 559 := pair grid555x557 grid557x559
theorem phi559 : Nat.totient 559 = 504 := step (p := 13) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1118 : Nat.totient 1118 = 504 := step (p := 2) (m := 559) (by decide +kernel) (by decide) phi559 (by decide +kernel)
theorem cell559 : Covered 559 560 := singleton (i := 559) (by rw [show 2*559 = 1118 by decide, phi1118]; decide +kernel)
theorem phi1120 : Nat.totient 1120 = 384 := step (p := 2) (m := 560) (by decide +kernel) (by decide) phi560 (by decide +kernel)
theorem cell560 : Covered 560 561 := singleton (i := 560) (by rw [show 2*560 = 1120 by decide, phi1120]; decide +kernel)
theorem grid559x561 : Covered 559 561 := pair cell559 cell560
theorem phi561 : Nat.totient 561 = 320 := step (p := 3) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
theorem phi1122 : Nat.totient 1122 = 320 := step (p := 2) (m := 561) (by decide +kernel) (by decide) phi561 (by decide +kernel)
theorem cell561 : Covered 561 562 := singleton (i := 561) (by rw [show 2*561 = 1122 by decide, phi1122]; decide +kernel)
theorem phi1124 : Nat.totient 1124 = 560 := step (p := 2) (m := 562) (by decide +kernel) (by decide) phi562 (by decide +kernel)
theorem cell562 : Covered 562 563 := singleton (i := 562) (by rw [show 2*562 = 1124 by decide, phi1124]; decide +kernel)
theorem phi563 : Nat.totient 563 = 562 := step (p := 563) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1126 : Nat.totient 1126 = 562 := step (p := 2) (m := 563) (by decide +kernel) (by decide) phi563 (by decide +kernel)
theorem cell563 : Covered 563 564 := singleton (i := 563) (by rw [show 2*563 = 1126 by decide, phi1126]; decide +kernel)
theorem grid562x564 : Covered 562 564 := pair cell562 cell563
theorem grid561x564 : Covered 561 564 := pair cell561 grid562x564
theorem grid559x564 : Covered 559 564 := pair grid559x561 grid561x564
theorem grid555x564 : Covered 555 564 := pair grid555x559 grid559x564
theorem grid546x564 : Covered 546 564 := pair grid546x555 grid555x564
theorem phi1128 : Nat.totient 1128 = 368 := step (p := 2) (m := 564) (by decide +kernel) (by decide) phi564 (by decide +kernel)
theorem cell564 : Covered 564 565 := singleton (i := 564) (by rw [show 2*564 = 1128 by decide, phi1128]; decide +kernel)
theorem phi565 : Nat.totient 565 = 448 := step (p := 5) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi1130 : Nat.totient 1130 = 448 := step (p := 2) (m := 565) (by decide +kernel) (by decide) phi565 (by decide +kernel)
theorem cell565 : Covered 565 566 := singleton (i := 565) (by rw [show 2*565 = 1130 by decide, phi1130]; decide +kernel)
theorem grid564x566 : Covered 564 566 := pair cell564 cell565
theorem phi1132 : Nat.totient 1132 = 564 := step (p := 2) (m := 566) (by decide +kernel) (by decide) phi566 (by decide +kernel)
theorem cell566 : Covered 566 567 := singleton (i := 566) (by rw [show 2*566 = 1132 by decide, phi1132]; decide +kernel)
theorem phi567 : Nat.totient 567 = 324 := step (p := 3) (m := 189) (by decide +kernel) (by decide) phi189 (by decide +kernel)
theorem phi1134 : Nat.totient 1134 = 324 := step (p := 2) (m := 567) (by decide +kernel) (by decide) phi567 (by decide +kernel)
theorem cell567 : Covered 567 568 := singleton (i := 567) (by rw [show 2*567 = 1134 by decide, phi1134]; decide +kernel)
theorem grid566x568 : Covered 566 568 := pair cell566 cell567
theorem grid564x568 : Covered 564 568 := pair grid564x566 grid566x568
theorem phi1136 : Nat.totient 1136 = 560 := step (p := 2) (m := 568) (by decide +kernel) (by decide) phi568 (by decide +kernel)
theorem cell568 : Covered 568 569 := singleton (i := 568) (by rw [show 2*568 = 1136 by decide, phi1136]; decide +kernel)
theorem phi569 : Nat.totient 569 = 568 := step (p := 569) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1138 : Nat.totient 1138 = 568 := step (p := 2) (m := 569) (by decide +kernel) (by decide) phi569 (by decide +kernel)
theorem cell569 : Covered 569 570 := singleton (i := 569) (by rw [show 2*569 = 1138 by decide, phi1138]; decide +kernel)
theorem grid568x570 : Covered 568 570 := pair cell568 cell569
theorem phi1140 : Nat.totient 1140 = 288 := step (p := 2) (m := 570) (by decide +kernel) (by decide) phi570 (by decide +kernel)
theorem cell570 : Covered 570 571 := singleton (i := 570) (by rw [show 2*570 = 1140 by decide, phi1140]; decide +kernel)
theorem phi571 : Nat.totient 571 = 570 := step (p := 571) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1142 : Nat.totient 1142 = 570 := step (p := 2) (m := 571) (by decide +kernel) (by decide) phi571 (by decide +kernel)
theorem cell571 : Covered 571 572 := singleton (i := 571) (by rw [show 2*571 = 1142 by decide, phi1142]; decide +kernel)
theorem phi1144 : Nat.totient 1144 = 480 := step (p := 2) (m := 572) (by decide +kernel) (by decide) phi572 (by decide +kernel)
theorem cell572 : Covered 572 573 := singleton (i := 572) (by rw [show 2*572 = 1144 by decide, phi1144]; decide +kernel)
theorem grid571x573 : Covered 571 573 := pair cell571 cell572
theorem grid570x573 : Covered 570 573 := pair cell570 grid571x573
theorem grid568x573 : Covered 568 573 := pair grid568x570 grid570x573
theorem grid564x573 : Covered 564 573 := pair grid564x568 grid568x573
theorem phi573 : Nat.totient 573 = 380 := step (p := 3) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem phi1146 : Nat.totient 1146 = 380 := step (p := 2) (m := 573) (by decide +kernel) (by decide) phi573 (by decide +kernel)
theorem cell573 : Covered 573 574 := singleton (i := 573) (by rw [show 2*573 = 1146 by decide, phi1146]; decide +kernel)
theorem phi1148 : Nat.totient 1148 = 480 := step (p := 2) (m := 574) (by decide +kernel) (by decide) phi574 (by decide +kernel)
theorem cell574 : Covered 574 575 := singleton (i := 574) (by rw [show 2*574 = 1148 by decide, phi1148]; decide +kernel)
theorem grid573x575 : Covered 573 575 := pair cell573 cell574
theorem phi575 : Nat.totient 575 = 440 := step (p := 5) (m := 115) (by decide +kernel) (by decide) phi115 (by decide +kernel)
theorem phi1150 : Nat.totient 1150 = 440 := step (p := 2) (m := 575) (by decide +kernel) (by decide) phi575 (by decide +kernel)
theorem cell575 : Covered 575 576 := singleton (i := 575) (by rw [show 2*575 = 1150 by decide, phi1150]; decide +kernel)
theorem phi1152 : Nat.totient 1152 = 384 := step (p := 2) (m := 576) (by decide +kernel) (by decide) phi576 (by decide +kernel)
theorem cell576 : Covered 576 577 := singleton (i := 576) (by rw [show 2*576 = 1152 by decide, phi1152]; decide +kernel)
theorem phi577 : Nat.totient 577 = 576 := step (p := 577) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1154 : Nat.totient 1154 = 576 := step (p := 2) (m := 577) (by decide +kernel) (by decide) phi577 (by decide +kernel)
theorem cell577 : Covered 577 578 := singleton (i := 577) (by rw [show 2*577 = 1154 by decide, phi1154]; decide +kernel)
theorem grid576x578 : Covered 576 578 := pair cell576 cell577
theorem grid575x578 : Covered 575 578 := pair cell575 grid576x578
theorem grid573x578 : Covered 573 578 := pair grid573x575 grid575x578
theorem phi1156 : Nat.totient 1156 = 544 := step (p := 2) (m := 578) (by decide +kernel) (by decide) phi578 (by decide +kernel)
theorem cell578 : Covered 578 579 := singleton (i := 578) (by rw [show 2*578 = 1156 by decide, phi1156]; decide +kernel)
theorem phi579 : Nat.totient 579 = 384 := step (p := 3) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem phi1158 : Nat.totient 1158 = 384 := step (p := 2) (m := 579) (by decide +kernel) (by decide) phi579 (by decide +kernel)
theorem cell579 : Covered 579 580 := singleton (i := 579) (by rw [show 2*579 = 1158 by decide, phi1158]; decide +kernel)
theorem grid578x580 : Covered 578 580 := pair cell578 cell579
theorem phi1160 : Nat.totient 1160 = 448 := step (p := 2) (m := 580) (by decide +kernel) (by decide) phi580 (by decide +kernel)
theorem cell580 : Covered 580 581 := singleton (i := 580) (by rw [show 2*580 = 1160 by decide, phi1160]; decide +kernel)
theorem phi581 : Nat.totient 581 = 492 := step (p := 7) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi1162 : Nat.totient 1162 = 492 := step (p := 2) (m := 581) (by decide +kernel) (by decide) phi581 (by decide +kernel)
theorem cell581 : Covered 581 582 := singleton (i := 581) (by rw [show 2*581 = 1162 by decide, phi1162]; decide +kernel)
theorem phi1164 : Nat.totient 1164 = 384 := step (p := 2) (m := 582) (by decide +kernel) (by decide) phi582 (by decide +kernel)
theorem cell582 : Covered 582 583 := singleton (i := 582) (by rw [show 2*582 = 1164 by decide, phi1164]; decide +kernel)
theorem grid581x583 : Covered 581 583 := pair cell581 cell582
theorem grid580x583 : Covered 580 583 := pair cell580 grid581x583
theorem grid578x583 : Covered 578 583 := pair grid578x580 grid580x583
theorem grid573x583 : Covered 573 583 := pair grid573x578 grid578x583
theorem grid564x583 : Covered 564 583 := pair grid564x573 grid573x583
theorem grid546x583 : Covered 546 583 := pair grid546x564 grid564x583
theorem grid510x583 : Covered 510 583 := pair grid510x546 grid546x583
theorem grid437x583 : Covered 437 583 := pair grid437x510 grid510x583
theorem grid292x583 : Covered 292 583 := pair grid292x437 grid437x583
theorem grid1x583 : Covered 1 583 := pair grid1x292 grid292x583
theorem phi583 : Nat.totient 583 = 520 := step (p := 11) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi1166 : Nat.totient 1166 = 520 := step (p := 2) (m := 583) (by decide +kernel) (by decide) phi583 (by decide +kernel)
theorem cell583 : Covered 583 584 := singleton (i := 583) (by rw [show 2*583 = 1166 by decide, phi1166]; decide +kernel)
theorem phi1168 : Nat.totient 1168 = 576 := step (p := 2) (m := 584) (by decide +kernel) (by decide) phi584 (by decide +kernel)
theorem cell584 : Covered 584 585 := singleton (i := 584) (by rw [show 2*584 = 1168 by decide, phi1168]; decide +kernel)
theorem grid583x585 : Covered 583 585 := pair cell583 cell584
theorem phi585 : Nat.totient 585 = 288 := step (p := 3) (m := 195) (by decide +kernel) (by decide) phi195 (by decide +kernel)
theorem phi1170 : Nat.totient 1170 = 288 := step (p := 2) (m := 585) (by decide +kernel) (by decide) phi585 (by decide +kernel)
theorem cell585 : Covered 585 586 := singleton (i := 585) (by rw [show 2*585 = 1170 by decide, phi1170]; decide +kernel)
theorem phi1172 : Nat.totient 1172 = 584 := step (p := 2) (m := 586) (by decide +kernel) (by decide) phi586 (by decide +kernel)
theorem cell586 : Covered 586 587 := singleton (i := 586) (by rw [show 2*586 = 1172 by decide, phi1172]; decide +kernel)
theorem grid585x587 : Covered 585 587 := pair cell585 cell586
theorem grid583x587 : Covered 583 587 := pair grid583x585 grid585x587
theorem phi587 : Nat.totient 587 = 586 := step (p := 587) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1174 : Nat.totient 1174 = 586 := step (p := 2) (m := 587) (by decide +kernel) (by decide) phi587 (by decide +kernel)
theorem cell587 : Covered 587 588 := singleton (i := 587) (by rw [show 2*587 = 1174 by decide, phi1174]; decide +kernel)
theorem phi1176 : Nat.totient 1176 = 336 := step (p := 2) (m := 588) (by decide +kernel) (by decide) phi588 (by decide +kernel)
theorem cell588 : Covered 588 589 := singleton (i := 588) (by rw [show 2*588 = 1176 by decide, phi1176]; decide +kernel)
theorem grid587x589 : Covered 587 589 := pair cell587 cell588
theorem phi589 : Nat.totient 589 = 540 := step (p := 19) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi1178 : Nat.totient 1178 = 540 := step (p := 2) (m := 589) (by decide +kernel) (by decide) phi589 (by decide +kernel)
theorem cell589 : Covered 589 590 := singleton (i := 589) (by rw [show 2*589 = 1178 by decide, phi1178]; decide +kernel)
theorem phi1180 : Nat.totient 1180 = 464 := step (p := 2) (m := 590) (by decide +kernel) (by decide) phi590 (by decide +kernel)
theorem cell590 : Covered 590 591 := singleton (i := 590) (by rw [show 2*590 = 1180 by decide, phi1180]; decide +kernel)
theorem phi591 : Nat.totient 591 = 392 := step (p := 3) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
theorem phi1182 : Nat.totient 1182 = 392 := step (p := 2) (m := 591) (by decide +kernel) (by decide) phi591 (by decide +kernel)
theorem cell591 : Covered 591 592 := singleton (i := 591) (by rw [show 2*591 = 1182 by decide, phi1182]; decide +kernel)
theorem grid590x592 : Covered 590 592 := pair cell590 cell591
theorem grid589x592 : Covered 589 592 := pair cell589 grid590x592
theorem grid587x592 : Covered 587 592 := pair grid587x589 grid589x592
theorem grid583x592 : Covered 583 592 := pair grid583x587 grid587x592
theorem phi1184 : Nat.totient 1184 = 576 := step (p := 2) (m := 592) (by decide +kernel) (by decide) phi592 (by decide +kernel)
theorem cell592 : Covered 592 593 := singleton (i := 592) (by rw [show 2*592 = 1184 by decide, phi1184]; decide +kernel)
theorem phi593 : Nat.totient 593 = 592 := step (p := 593) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1186 : Nat.totient 1186 = 592 := step (p := 2) (m := 593) (by decide +kernel) (by decide) phi593 (by decide +kernel)
theorem cell593 : Covered 593 594 := singleton (i := 593) (by rw [show 2*593 = 1186 by decide, phi1186]; decide +kernel)
theorem grid592x594 : Covered 592 594 := pair cell592 cell593
theorem phi1188 : Nat.totient 1188 = 360 := step (p := 2) (m := 594) (by decide +kernel) (by decide) phi594 (by decide +kernel)
theorem cell594 : Covered 594 595 := singleton (i := 594) (by rw [show 2*594 = 1188 by decide, phi1188]; decide +kernel)
theorem phi595 : Nat.totient 595 = 384 := step (p := 5) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi1190 : Nat.totient 1190 = 384 := step (p := 2) (m := 595) (by decide +kernel) (by decide) phi595 (by decide +kernel)
theorem cell595 : Covered 595 596 := singleton (i := 595) (by rw [show 2*595 = 1190 by decide, phi1190]; decide +kernel)
theorem grid594x596 : Covered 594 596 := pair cell594 cell595
theorem grid592x596 : Covered 592 596 := pair grid592x594 grid594x596
theorem phi1192 : Nat.totient 1192 = 592 := step (p := 2) (m := 596) (by decide +kernel) (by decide) phi596 (by decide +kernel)
theorem cell596 : Covered 596 597 := singleton (i := 596) (by rw [show 2*596 = 1192 by decide, phi1192]; decide +kernel)
theorem phi597 : Nat.totient 597 = 396 := step (p := 3) (m := 199) (by decide +kernel) (by decide) phi199 (by decide +kernel)
theorem phi1194 : Nat.totient 1194 = 396 := step (p := 2) (m := 597) (by decide +kernel) (by decide) phi597 (by decide +kernel)
theorem cell597 : Covered 597 598 := singleton (i := 597) (by rw [show 2*597 = 1194 by decide, phi1194]; decide +kernel)
theorem grid596x598 : Covered 596 598 := pair cell596 cell597
theorem phi1196 : Nat.totient 1196 = 528 := step (p := 2) (m := 598) (by decide +kernel) (by decide) phi598 (by decide +kernel)
theorem cell598 : Covered 598 599 := singleton (i := 598) (by rw [show 2*598 = 1196 by decide, phi1196]; decide +kernel)
theorem phi599 : Nat.totient 599 = 598 := step (p := 599) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1198 : Nat.totient 1198 = 598 := step (p := 2) (m := 599) (by decide +kernel) (by decide) phi599 (by decide +kernel)
theorem cell599 : Covered 599 600 := singleton (i := 599) (by rw [show 2*599 = 1198 by decide, phi1198]; decide +kernel)
theorem phi1200 : Nat.totient 1200 = 320 := step (p := 2) (m := 600) (by decide +kernel) (by decide) phi600 (by decide +kernel)
theorem cell600 : Covered 600 601 := singleton (i := 600) (by rw [show 2*600 = 1200 by decide, phi1200]; decide +kernel)
theorem grid599x601 : Covered 599 601 := pair cell599 cell600
theorem grid598x601 : Covered 598 601 := pair cell598 grid599x601
theorem grid596x601 : Covered 596 601 := pair grid596x598 grid598x601
theorem grid592x601 : Covered 592 601 := pair grid592x596 grid596x601
theorem grid583x601 : Covered 583 601 := pair grid583x592 grid592x601
theorem phi601 : Nat.totient 601 = 600 := step (p := 601) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1202 : Nat.totient 1202 = 600 := step (p := 2) (m := 601) (by decide +kernel) (by decide) phi601 (by decide +kernel)
theorem cell601 : Covered 601 602 := singleton (i := 601) (by rw [show 2*601 = 1202 by decide, phi1202]; decide +kernel)
theorem phi1204 : Nat.totient 1204 = 504 := step (p := 2) (m := 602) (by decide +kernel) (by decide) phi602 (by decide +kernel)
theorem cell602 : Covered 602 603 := singleton (i := 602) (by rw [show 2*602 = 1204 by decide, phi1204]; decide +kernel)
theorem grid601x603 : Covered 601 603 := pair cell601 cell602
theorem phi603 : Nat.totient 603 = 396 := step (p := 3) (m := 201) (by decide +kernel) (by decide) phi201 (by decide +kernel)
theorem phi1206 : Nat.totient 1206 = 396 := step (p := 2) (m := 603) (by decide +kernel) (by decide) phi603 (by decide +kernel)
theorem cell603 : Covered 603 604 := singleton (i := 603) (by rw [show 2*603 = 1206 by decide, phi1206]; decide +kernel)
theorem phi1208 : Nat.totient 1208 = 600 := step (p := 2) (m := 604) (by decide +kernel) (by decide) phi604 (by decide +kernel)
theorem cell604 : Covered 604 605 := singleton (i := 604) (by rw [show 2*604 = 1208 by decide, phi1208]; decide +kernel)
theorem grid603x605 : Covered 603 605 := pair cell603 cell604
theorem grid601x605 : Covered 601 605 := pair grid601x603 grid603x605
theorem phi605 : Nat.totient 605 = 440 := step (p := 5) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem phi1210 : Nat.totient 1210 = 440 := step (p := 2) (m := 605) (by decide +kernel) (by decide) phi605 (by decide +kernel)
theorem cell605 : Covered 605 606 := singleton (i := 605) (by rw [show 2*605 = 1210 by decide, phi1210]; decide +kernel)
theorem phi1212 : Nat.totient 1212 = 400 := step (p := 2) (m := 606) (by decide +kernel) (by decide) phi606 (by decide +kernel)
theorem cell606 : Covered 606 607 := singleton (i := 606) (by rw [show 2*606 = 1212 by decide, phi1212]; decide +kernel)
theorem grid605x607 : Covered 605 607 := pair cell605 cell606
theorem phi607 : Nat.totient 607 = 606 := step (p := 607) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1214 : Nat.totient 1214 = 606 := step (p := 2) (m := 607) (by decide +kernel) (by decide) phi607 (by decide +kernel)
theorem cell607 : Covered 607 608 := singleton (i := 607) (by rw [show 2*607 = 1214 by decide, phi1214]; decide +kernel)
theorem phi1216 : Nat.totient 1216 = 576 := step (p := 2) (m := 608) (by decide +kernel) (by decide) phi608 (by decide +kernel)
theorem cell608 : Covered 608 609 := singleton (i := 608) (by rw [show 2*608 = 1216 by decide, phi1216]; decide +kernel)
theorem phi609 : Nat.totient 609 = 336 := step (p := 3) (m := 203) (by decide +kernel) (by decide) phi203 (by decide +kernel)
theorem phi1218 : Nat.totient 1218 = 336 := step (p := 2) (m := 609) (by decide +kernel) (by decide) phi609 (by decide +kernel)
theorem cell609 : Covered 609 610 := singleton (i := 609) (by rw [show 2*609 = 1218 by decide, phi1218]; decide +kernel)
theorem grid608x610 : Covered 608 610 := pair cell608 cell609
theorem grid607x610 : Covered 607 610 := pair cell607 grid608x610
theorem grid605x610 : Covered 605 610 := pair grid605x607 grid607x610
theorem grid601x610 : Covered 601 610 := pair grid601x605 grid605x610
theorem phi1220 : Nat.totient 1220 = 480 := step (p := 2) (m := 610) (by decide +kernel) (by decide) phi610 (by decide +kernel)
theorem cell610 : Covered 610 611 := singleton (i := 610) (by rw [show 2*610 = 1220 by decide, phi1220]; decide +kernel)
theorem phi611 : Nat.totient 611 = 552 := step (p := 13) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi1222 : Nat.totient 1222 = 552 := step (p := 2) (m := 611) (by decide +kernel) (by decide) phi611 (by decide +kernel)
theorem cell611 : Covered 611 612 := singleton (i := 611) (by rw [show 2*611 = 1222 by decide, phi1222]; decide +kernel)
theorem grid610x612 : Covered 610 612 := pair cell610 cell611
theorem phi1224 : Nat.totient 1224 = 384 := step (p := 2) (m := 612) (by decide +kernel) (by decide) phi612 (by decide +kernel)
theorem cell612 : Covered 612 613 := singleton (i := 612) (by rw [show 2*612 = 1224 by decide, phi1224]; decide +kernel)
theorem phi613 : Nat.totient 613 = 612 := step (p := 613) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1226 : Nat.totient 1226 = 612 := step (p := 2) (m := 613) (by decide +kernel) (by decide) phi613 (by decide +kernel)
theorem cell613 : Covered 613 614 := singleton (i := 613) (by rw [show 2*613 = 1226 by decide, phi1226]; decide +kernel)
theorem grid612x614 : Covered 612 614 := pair cell612 cell613
theorem grid610x614 : Covered 610 614 := pair grid610x612 grid612x614
theorem phi1228 : Nat.totient 1228 = 612 := step (p := 2) (m := 614) (by decide +kernel) (by decide) phi614 (by decide +kernel)
theorem cell614 : Covered 614 615 := singleton (i := 614) (by rw [show 2*614 = 1228 by decide, phi1228]; decide +kernel)
theorem phi615 : Nat.totient 615 = 320 := step (p := 3) (m := 205) (by decide +kernel) (by decide) phi205 (by decide +kernel)
theorem phi1230 : Nat.totient 1230 = 320 := step (p := 2) (m := 615) (by decide +kernel) (by decide) phi615 (by decide +kernel)
theorem cell615 : Covered 615 616 := singleton (i := 615) (by rw [show 2*615 = 1230 by decide, phi1230]; decide +kernel)
theorem grid614x616 : Covered 614 616 := pair cell614 cell615
theorem phi1232 : Nat.totient 1232 = 480 := step (p := 2) (m := 616) (by decide +kernel) (by decide) phi616 (by decide +kernel)
theorem cell616 : Covered 616 617 := singleton (i := 616) (by rw [show 2*616 = 1232 by decide, phi1232]; decide +kernel)
theorem phi617 : Nat.totient 617 = 616 := step (p := 617) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1234 : Nat.totient 1234 = 616 := step (p := 2) (m := 617) (by decide +kernel) (by decide) phi617 (by decide +kernel)
theorem cell617 : Covered 617 618 := singleton (i := 617) (by rw [show 2*617 = 1234 by decide, phi1234]; decide +kernel)
theorem phi1236 : Nat.totient 1236 = 408 := step (p := 2) (m := 618) (by decide +kernel) (by decide) phi618 (by decide +kernel)
theorem cell618 : Covered 618 619 := singleton (i := 618) (by rw [show 2*618 = 1236 by decide, phi1236]; decide +kernel)
theorem grid617x619 : Covered 617 619 := pair cell617 cell618
theorem grid616x619 : Covered 616 619 := pair cell616 grid617x619
theorem grid614x619 : Covered 614 619 := pair grid614x616 grid616x619
theorem grid610x619 : Covered 610 619 := pair grid610x614 grid614x619
theorem grid601x619 : Covered 601 619 := pair grid601x610 grid610x619
theorem grid583x619 : Covered 583 619 := pair grid583x601 grid601x619
theorem phi619 : Nat.totient 619 = 618 := step (p := 619) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1238 : Nat.totient 1238 = 618 := step (p := 2) (m := 619) (by decide +kernel) (by decide) phi619 (by decide +kernel)
theorem cell619 : Covered 619 620 := singleton (i := 619) (by rw [show 2*619 = 1238 by decide, phi1238]; decide +kernel)
theorem phi1240 : Nat.totient 1240 = 480 := step (p := 2) (m := 620) (by decide +kernel) (by decide) phi620 (by decide +kernel)
theorem cell620 : Covered 620 621 := singleton (i := 620) (by rw [show 2*620 = 1240 by decide, phi1240]; decide +kernel)
theorem grid619x621 : Covered 619 621 := pair cell619 cell620
theorem phi621 : Nat.totient 621 = 396 := step (p := 3) (m := 207) (by decide +kernel) (by decide) phi207 (by decide +kernel)
theorem phi1242 : Nat.totient 1242 = 396 := step (p := 2) (m := 621) (by decide +kernel) (by decide) phi621 (by decide +kernel)
theorem cell621 : Covered 621 622 := singleton (i := 621) (by rw [show 2*621 = 1242 by decide, phi1242]; decide +kernel)
theorem phi1244 : Nat.totient 1244 = 620 := step (p := 2) (m := 622) (by decide +kernel) (by decide) phi622 (by decide +kernel)
theorem cell622 : Covered 622 623 := singleton (i := 622) (by rw [show 2*622 = 1244 by decide, phi1244]; decide +kernel)
theorem grid621x623 : Covered 621 623 := pair cell621 cell622
theorem grid619x623 : Covered 619 623 := pair grid619x621 grid621x623
theorem phi623 : Nat.totient 623 = 528 := step (p := 7) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi1246 : Nat.totient 1246 = 528 := step (p := 2) (m := 623) (by decide +kernel) (by decide) phi623 (by decide +kernel)
theorem cell623 : Covered 623 624 := singleton (i := 623) (by rw [show 2*623 = 1246 by decide, phi1246]; decide +kernel)
theorem phi1248 : Nat.totient 1248 = 384 := step (p := 2) (m := 624) (by decide +kernel) (by decide) phi624 (by decide +kernel)
theorem cell624 : Covered 624 625 := singleton (i := 624) (by rw [show 2*624 = 1248 by decide, phi1248]; decide +kernel)
theorem grid623x625 : Covered 623 625 := pair cell623 cell624
theorem phi625 : Nat.totient 625 = 500 := step (p := 5) (m := 125) (by decide +kernel) (by decide) phi125 (by decide +kernel)
theorem phi1250 : Nat.totient 1250 = 500 := step (p := 2) (m := 625) (by decide +kernel) (by decide) phi625 (by decide +kernel)
theorem cell625 : Covered 625 626 := singleton (i := 625) (by rw [show 2*625 = 1250 by decide, phi1250]; decide +kernel)
theorem phi1252 : Nat.totient 1252 = 624 := step (p := 2) (m := 626) (by decide +kernel) (by decide) phi626 (by decide +kernel)
theorem cell626 : Covered 626 627 := singleton (i := 626) (by rw [show 2*626 = 1252 by decide, phi1252]; decide +kernel)
theorem phi627 : Nat.totient 627 = 360 := step (p := 3) (m := 209) (by decide +kernel) (by decide) phi209 (by decide +kernel)
theorem phi1254 : Nat.totient 1254 = 360 := step (p := 2) (m := 627) (by decide +kernel) (by decide) phi627 (by decide +kernel)
theorem cell627 : Covered 627 628 := singleton (i := 627) (by rw [show 2*627 = 1254 by decide, phi1254]; decide +kernel)
theorem grid626x628 : Covered 626 628 := pair cell626 cell627
theorem grid625x628 : Covered 625 628 := pair cell625 grid626x628
theorem grid623x628 : Covered 623 628 := pair grid623x625 grid625x628
theorem grid619x628 : Covered 619 628 := pair grid619x623 grid623x628
theorem phi1256 : Nat.totient 1256 = 624 := step (p := 2) (m := 628) (by decide +kernel) (by decide) phi628 (by decide +kernel)
theorem cell628 : Covered 628 629 := singleton (i := 628) (by rw [show 2*628 = 1256 by decide, phi1256]; decide +kernel)
theorem phi629 : Nat.totient 629 = 576 := step (p := 17) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi1258 : Nat.totient 1258 = 576 := step (p := 2) (m := 629) (by decide +kernel) (by decide) phi629 (by decide +kernel)
theorem cell629 : Covered 629 630 := singleton (i := 629) (by rw [show 2*629 = 1258 by decide, phi1258]; decide +kernel)
theorem grid628x630 : Covered 628 630 := pair cell628 cell629
theorem phi1260 : Nat.totient 1260 = 288 := step (p := 2) (m := 630) (by decide +kernel) (by decide) phi630 (by decide +kernel)
theorem cell630 : Covered 630 631 := singleton (i := 630) (by rw [show 2*630 = 1260 by decide, phi1260]; decide +kernel)
theorem phi631 : Nat.totient 631 = 630 := step (p := 631) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1262 : Nat.totient 1262 = 630 := step (p := 2) (m := 631) (by decide +kernel) (by decide) phi631 (by decide +kernel)
theorem cell631 : Covered 631 632 := singleton (i := 631) (by rw [show 2*631 = 1262 by decide, phi1262]; decide +kernel)
theorem grid630x632 : Covered 630 632 := pair cell630 cell631
theorem grid628x632 : Covered 628 632 := pair grid628x630 grid630x632
theorem phi1264 : Nat.totient 1264 = 624 := step (p := 2) (m := 632) (by decide +kernel) (by decide) phi632 (by decide +kernel)
theorem cell632 : Covered 632 633 := singleton (i := 632) (by rw [show 2*632 = 1264 by decide, phi1264]; decide +kernel)
theorem phi633 : Nat.totient 633 = 420 := step (p := 3) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem phi1266 : Nat.totient 1266 = 420 := step (p := 2) (m := 633) (by decide +kernel) (by decide) phi633 (by decide +kernel)
theorem cell633 : Covered 633 634 := singleton (i := 633) (by rw [show 2*633 = 1266 by decide, phi1266]; decide +kernel)
theorem grid632x634 : Covered 632 634 := pair cell632 cell633
theorem phi1268 : Nat.totient 1268 = 632 := step (p := 2) (m := 634) (by decide +kernel) (by decide) phi634 (by decide +kernel)
theorem cell634 : Covered 634 635 := singleton (i := 634) (by rw [show 2*634 = 1268 by decide, phi1268]; decide +kernel)
theorem phi635 : Nat.totient 635 = 504 := step (p := 5) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi1270 : Nat.totient 1270 = 504 := step (p := 2) (m := 635) (by decide +kernel) (by decide) phi635 (by decide +kernel)
theorem cell635 : Covered 635 636 := singleton (i := 635) (by rw [show 2*635 = 1270 by decide, phi1270]; decide +kernel)
theorem phi1272 : Nat.totient 1272 = 416 := step (p := 2) (m := 636) (by decide +kernel) (by decide) phi636 (by decide +kernel)
theorem cell636 : Covered 636 637 := singleton (i := 636) (by rw [show 2*636 = 1272 by decide, phi1272]; decide +kernel)
theorem grid635x637 : Covered 635 637 := pair cell635 cell636
theorem grid634x637 : Covered 634 637 := pair cell634 grid635x637
theorem grid632x637 : Covered 632 637 := pair grid632x634 grid634x637
theorem grid628x637 : Covered 628 637 := pair grid628x632 grid632x637
theorem grid619x637 : Covered 619 637 := pair grid619x628 grid628x637
theorem phi637 : Nat.totient 637 = 504 := step (p := 7) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi1274 : Nat.totient 1274 = 504 := step (p := 2) (m := 637) (by decide +kernel) (by decide) phi637 (by decide +kernel)
theorem cell637 : Covered 637 638 := singleton (i := 637) (by rw [show 2*637 = 1274 by decide, phi1274]; decide +kernel)
theorem phi1276 : Nat.totient 1276 = 560 := step (p := 2) (m := 638) (by decide +kernel) (by decide) phi638 (by decide +kernel)
theorem cell638 : Covered 638 639 := singleton (i := 638) (by rw [show 2*638 = 1276 by decide, phi1276]; decide +kernel)
theorem grid637x639 : Covered 637 639 := pair cell637 cell638
theorem phi639 : Nat.totient 639 = 420 := step (p := 3) (m := 213) (by decide +kernel) (by decide) phi213 (by decide +kernel)
theorem phi1278 : Nat.totient 1278 = 420 := step (p := 2) (m := 639) (by decide +kernel) (by decide) phi639 (by decide +kernel)
theorem cell639 : Covered 639 640 := singleton (i := 639) (by rw [show 2*639 = 1278 by decide, phi1278]; decide +kernel)
theorem phi1280 : Nat.totient 1280 = 512 := step (p := 2) (m := 640) (by decide +kernel) (by decide) phi640 (by decide +kernel)
theorem cell640 : Covered 640 641 := singleton (i := 640) (by rw [show 2*640 = 1280 by decide, phi1280]; decide +kernel)
theorem grid639x641 : Covered 639 641 := pair cell639 cell640
theorem grid637x641 : Covered 637 641 := pair grid637x639 grid639x641
theorem phi641 : Nat.totient 641 = 640 := step (p := 641) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1282 : Nat.totient 1282 = 640 := step (p := 2) (m := 641) (by decide +kernel) (by decide) phi641 (by decide +kernel)
theorem cell641 : Covered 641 642 := singleton (i := 641) (by rw [show 2*641 = 1282 by decide, phi1282]; decide +kernel)
theorem phi1284 : Nat.totient 1284 = 424 := step (p := 2) (m := 642) (by decide +kernel) (by decide) phi642 (by decide +kernel)
theorem cell642 : Covered 642 643 := singleton (i := 642) (by rw [show 2*642 = 1284 by decide, phi1284]; decide +kernel)
theorem grid641x643 : Covered 641 643 := pair cell641 cell642
theorem phi643 : Nat.totient 643 = 642 := step (p := 643) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1286 : Nat.totient 1286 = 642 := step (p := 2) (m := 643) (by decide +kernel) (by decide) phi643 (by decide +kernel)
theorem cell643 : Covered 643 644 := singleton (i := 643) (by rw [show 2*643 = 1286 by decide, phi1286]; decide +kernel)
theorem phi1288 : Nat.totient 1288 = 528 := step (p := 2) (m := 644) (by decide +kernel) (by decide) phi644 (by decide +kernel)
theorem cell644 : Covered 644 645 := singleton (i := 644) (by rw [show 2*644 = 1288 by decide, phi1288]; decide +kernel)
theorem phi645 : Nat.totient 645 = 336 := step (p := 3) (m := 215) (by decide +kernel) (by decide) phi215 (by decide +kernel)
theorem phi1290 : Nat.totient 1290 = 336 := step (p := 2) (m := 645) (by decide +kernel) (by decide) phi645 (by decide +kernel)
theorem cell645 : Covered 645 646 := singleton (i := 645) (by rw [show 2*645 = 1290 by decide, phi1290]; decide +kernel)
theorem grid644x646 : Covered 644 646 := pair cell644 cell645
theorem grid643x646 : Covered 643 646 := pair cell643 grid644x646
theorem grid641x646 : Covered 641 646 := pair grid641x643 grid643x646
theorem grid637x646 : Covered 637 646 := pair grid637x641 grid641x646
theorem phi1292 : Nat.totient 1292 = 576 := step (p := 2) (m := 646) (by decide +kernel) (by decide) phi646 (by decide +kernel)
theorem cell646 : Covered 646 647 := singleton (i := 646) (by rw [show 2*646 = 1292 by decide, phi1292]; decide +kernel)
theorem phi647 : Nat.totient 647 = 646 := step (p := 647) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1294 : Nat.totient 1294 = 646 := step (p := 2) (m := 647) (by decide +kernel) (by decide) phi647 (by decide +kernel)
theorem cell647 : Covered 647 648 := singleton (i := 647) (by rw [show 2*647 = 1294 by decide, phi1294]; decide +kernel)
theorem grid646x648 : Covered 646 648 := pair cell646 cell647
theorem phi1296 : Nat.totient 1296 = 432 := step (p := 2) (m := 648) (by decide +kernel) (by decide) phi648 (by decide +kernel)
theorem cell648 : Covered 648 649 := singleton (i := 648) (by rw [show 2*648 = 1296 by decide, phi1296]; decide +kernel)
theorem phi649 : Nat.totient 649 = 580 := step (p := 11) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi1298 : Nat.totient 1298 = 580 := step (p := 2) (m := 649) (by decide +kernel) (by decide) phi649 (by decide +kernel)
theorem cell649 : Covered 649 650 := singleton (i := 649) (by rw [show 2*649 = 1298 by decide, phi1298]; decide +kernel)
theorem grid648x650 : Covered 648 650 := pair cell648 cell649
theorem grid646x650 : Covered 646 650 := pair grid646x648 grid648x650
theorem phi1300 : Nat.totient 1300 = 480 := step (p := 2) (m := 650) (by decide +kernel) (by decide) phi650 (by decide +kernel)
theorem cell650 : Covered 650 651 := singleton (i := 650) (by rw [show 2*650 = 1300 by decide, phi1300]; decide +kernel)
theorem phi651 : Nat.totient 651 = 360 := step (p := 3) (m := 217) (by decide +kernel) (by decide) phi217 (by decide +kernel)
theorem phi1302 : Nat.totient 1302 = 360 := step (p := 2) (m := 651) (by decide +kernel) (by decide) phi651 (by decide +kernel)
theorem cell651 : Covered 651 652 := singleton (i := 651) (by rw [show 2*651 = 1302 by decide, phi1302]; decide +kernel)
theorem grid650x652 : Covered 650 652 := pair cell650 cell651
theorem phi1304 : Nat.totient 1304 = 648 := step (p := 2) (m := 652) (by decide +kernel) (by decide) phi652 (by decide +kernel)
theorem cell652 : Covered 652 653 := singleton (i := 652) (by rw [show 2*652 = 1304 by decide, phi1304]; decide +kernel)
theorem phi653 : Nat.totient 653 = 652 := step (p := 653) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1306 : Nat.totient 1306 = 652 := step (p := 2) (m := 653) (by decide +kernel) (by decide) phi653 (by decide +kernel)
theorem cell653 : Covered 653 654 := singleton (i := 653) (by rw [show 2*653 = 1306 by decide, phi1306]; decide +kernel)
theorem phi1308 : Nat.totient 1308 = 432 := step (p := 2) (m := 654) (by decide +kernel) (by decide) phi654 (by decide +kernel)
theorem cell654 : Covered 654 655 := singleton (i := 654) (by rw [show 2*654 = 1308 by decide, phi1308]; decide +kernel)
theorem grid653x655 : Covered 653 655 := pair cell653 cell654
theorem grid652x655 : Covered 652 655 := pair cell652 grid653x655
theorem grid650x655 : Covered 650 655 := pair grid650x652 grid652x655
theorem grid646x655 : Covered 646 655 := pair grid646x650 grid650x655
theorem grid637x655 : Covered 637 655 := pair grid637x646 grid646x655
theorem grid619x655 : Covered 619 655 := pair grid619x637 grid637x655
theorem grid583x655 : Covered 583 655 := pair grid583x619 grid619x655
theorem phi655 : Nat.totient 655 = 520 := step (p := 5) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem phi1310 : Nat.totient 1310 = 520 := step (p := 2) (m := 655) (by decide +kernel) (by decide) phi655 (by decide +kernel)
theorem cell655 : Covered 655 656 := singleton (i := 655) (by rw [show 2*655 = 1310 by decide, phi1310]; decide +kernel)
theorem phi1312 : Nat.totient 1312 = 640 := step (p := 2) (m := 656) (by decide +kernel) (by decide) phi656 (by decide +kernel)
theorem cell656 : Covered 656 657 := singleton (i := 656) (by rw [show 2*656 = 1312 by decide, phi1312]; decide +kernel)
theorem grid655x657 : Covered 655 657 := pair cell655 cell656
theorem phi657 : Nat.totient 657 = 432 := step (p := 3) (m := 219) (by decide +kernel) (by decide) phi219 (by decide +kernel)
theorem phi1314 : Nat.totient 1314 = 432 := step (p := 2) (m := 657) (by decide +kernel) (by decide) phi657 (by decide +kernel)
theorem cell657 : Covered 657 658 := singleton (i := 657) (by rw [show 2*657 = 1314 by decide, phi1314]; decide +kernel)
theorem phi1316 : Nat.totient 1316 = 552 := step (p := 2) (m := 658) (by decide +kernel) (by decide) phi658 (by decide +kernel)
theorem cell658 : Covered 658 659 := singleton (i := 658) (by rw [show 2*658 = 1316 by decide, phi1316]; decide +kernel)
theorem grid657x659 : Covered 657 659 := pair cell657 cell658
theorem grid655x659 : Covered 655 659 := pair grid655x657 grid657x659
theorem phi659 : Nat.totient 659 = 658 := step (p := 659) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1318 : Nat.totient 1318 = 658 := step (p := 2) (m := 659) (by decide +kernel) (by decide) phi659 (by decide +kernel)
theorem cell659 : Covered 659 660 := singleton (i := 659) (by rw [show 2*659 = 1318 by decide, phi1318]; decide +kernel)
theorem phi1320 : Nat.totient 1320 = 320 := step (p := 2) (m := 660) (by decide +kernel) (by decide) phi660 (by decide +kernel)
theorem cell660 : Covered 660 661 := singleton (i := 660) (by rw [show 2*660 = 1320 by decide, phi1320]; decide +kernel)
theorem grid659x661 : Covered 659 661 := pair cell659 cell660
theorem phi661 : Nat.totient 661 = 660 := step (p := 661) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1322 : Nat.totient 1322 = 660 := step (p := 2) (m := 661) (by decide +kernel) (by decide) phi661 (by decide +kernel)
theorem cell661 : Covered 661 662 := singleton (i := 661) (by rw [show 2*661 = 1322 by decide, phi1322]; decide +kernel)
theorem phi1324 : Nat.totient 1324 = 660 := step (p := 2) (m := 662) (by decide +kernel) (by decide) phi662 (by decide +kernel)
theorem cell662 : Covered 662 663 := singleton (i := 662) (by rw [show 2*662 = 1324 by decide, phi1324]; decide +kernel)
theorem phi663 : Nat.totient 663 = 384 := step (p := 3) (m := 221) (by decide +kernel) (by decide) phi221 (by decide +kernel)
theorem phi1326 : Nat.totient 1326 = 384 := step (p := 2) (m := 663) (by decide +kernel) (by decide) phi663 (by decide +kernel)
theorem cell663 : Covered 663 664 := singleton (i := 663) (by rw [show 2*663 = 1326 by decide, phi1326]; decide +kernel)
theorem grid662x664 : Covered 662 664 := pair cell662 cell663
theorem grid661x664 : Covered 661 664 := pair cell661 grid662x664
theorem grid659x664 : Covered 659 664 := pair grid659x661 grid661x664
theorem grid655x664 : Covered 655 664 := pair grid655x659 grid659x664
theorem phi1328 : Nat.totient 1328 = 656 := step (p := 2) (m := 664) (by decide +kernel) (by decide) phi664 (by decide +kernel)
theorem cell664 : Covered 664 665 := singleton (i := 664) (by rw [show 2*664 = 1328 by decide, phi1328]; decide +kernel)
theorem phi665 : Nat.totient 665 = 432 := step (p := 5) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi1330 : Nat.totient 1330 = 432 := step (p := 2) (m := 665) (by decide +kernel) (by decide) phi665 (by decide +kernel)
theorem cell665 : Covered 665 666 := singleton (i := 665) (by rw [show 2*665 = 1330 by decide, phi1330]; decide +kernel)
theorem grid664x666 : Covered 664 666 := pair cell664 cell665
theorem phi1332 : Nat.totient 1332 = 432 := step (p := 2) (m := 666) (by decide +kernel) (by decide) phi666 (by decide +kernel)
theorem cell666 : Covered 666 667 := singleton (i := 666) (by rw [show 2*666 = 1332 by decide, phi1332]; decide +kernel)
theorem phi667 : Nat.totient 667 = 616 := step (p := 23) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi1334 : Nat.totient 1334 = 616 := step (p := 2) (m := 667) (by decide +kernel) (by decide) phi667 (by decide +kernel)
theorem cell667 : Covered 667 668 := singleton (i := 667) (by rw [show 2*667 = 1334 by decide, phi1334]; decide +kernel)
theorem grid666x668 : Covered 666 668 := pair cell666 cell667
theorem grid664x668 : Covered 664 668 := pair grid664x666 grid666x668
theorem phi1336 : Nat.totient 1336 = 664 := step (p := 2) (m := 668) (by decide +kernel) (by decide) phi668 (by decide +kernel)
theorem cell668 : Covered 668 669 := singleton (i := 668) (by rw [show 2*668 = 1336 by decide, phi1336]; decide +kernel)
theorem phi669 : Nat.totient 669 = 444 := step (p := 3) (m := 223) (by decide +kernel) (by decide) phi223 (by decide +kernel)
theorem phi1338 : Nat.totient 1338 = 444 := step (p := 2) (m := 669) (by decide +kernel) (by decide) phi669 (by decide +kernel)
theorem cell669 : Covered 669 670 := singleton (i := 669) (by rw [show 2*669 = 1338 by decide, phi1338]; decide +kernel)
theorem grid668x670 : Covered 668 670 := pair cell668 cell669
theorem phi1340 : Nat.totient 1340 = 528 := step (p := 2) (m := 670) (by decide +kernel) (by decide) phi670 (by decide +kernel)
theorem cell670 : Covered 670 671 := singleton (i := 670) (by rw [show 2*670 = 1340 by decide, phi1340]; decide +kernel)
theorem phi671 : Nat.totient 671 = 600 := step (p := 11) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi1342 : Nat.totient 1342 = 600 := step (p := 2) (m := 671) (by decide +kernel) (by decide) phi671 (by decide +kernel)
theorem cell671 : Covered 671 672 := singleton (i := 671) (by rw [show 2*671 = 1342 by decide, phi1342]; decide +kernel)
theorem phi1344 : Nat.totient 1344 = 384 := step (p := 2) (m := 672) (by decide +kernel) (by decide) phi672 (by decide +kernel)
theorem cell672 : Covered 672 673 := singleton (i := 672) (by rw [show 2*672 = 1344 by decide, phi1344]; decide +kernel)
theorem grid671x673 : Covered 671 673 := pair cell671 cell672
theorem grid670x673 : Covered 670 673 := pair cell670 grid671x673
theorem grid668x673 : Covered 668 673 := pair grid668x670 grid670x673
theorem grid664x673 : Covered 664 673 := pair grid664x668 grid668x673
theorem grid655x673 : Covered 655 673 := pair grid655x664 grid664x673
theorem phi673 : Nat.totient 673 = 672 := step (p := 673) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1346 : Nat.totient 1346 = 672 := step (p := 2) (m := 673) (by decide +kernel) (by decide) phi673 (by decide +kernel)
theorem cell673 : Covered 673 674 := singleton (i := 673) (by rw [show 2*673 = 1346 by decide, phi1346]; decide +kernel)
theorem phi1348 : Nat.totient 1348 = 672 := step (p := 2) (m := 674) (by decide +kernel) (by decide) phi674 (by decide +kernel)
theorem cell674 : Covered 674 675 := singleton (i := 674) (by rw [show 2*674 = 1348 by decide, phi1348]; decide +kernel)
theorem grid673x675 : Covered 673 675 := pair cell673 cell674
theorem phi675 : Nat.totient 675 = 360 := step (p := 3) (m := 225) (by decide +kernel) (by decide) phi225 (by decide +kernel)
theorem phi1350 : Nat.totient 1350 = 360 := step (p := 2) (m := 675) (by decide +kernel) (by decide) phi675 (by decide +kernel)
theorem cell675 : Covered 675 676 := singleton (i := 675) (by rw [show 2*675 = 1350 by decide, phi1350]; decide +kernel)
theorem phi1352 : Nat.totient 1352 = 624 := step (p := 2) (m := 676) (by decide +kernel) (by decide) phi676 (by decide +kernel)
theorem cell676 : Covered 676 677 := singleton (i := 676) (by rw [show 2*676 = 1352 by decide, phi1352]; decide +kernel)
theorem grid675x677 : Covered 675 677 := pair cell675 cell676
theorem grid673x677 : Covered 673 677 := pair grid673x675 grid675x677
theorem phi677 : Nat.totient 677 = 676 := step (p := 677) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1354 : Nat.totient 1354 = 676 := step (p := 2) (m := 677) (by decide +kernel) (by decide) phi677 (by decide +kernel)
theorem cell677 : Covered 677 678 := singleton (i := 677) (by rw [show 2*677 = 1354 by decide, phi1354]; decide +kernel)
theorem phi1356 : Nat.totient 1356 = 448 := step (p := 2) (m := 678) (by decide +kernel) (by decide) phi678 (by decide +kernel)
theorem cell678 : Covered 678 679 := singleton (i := 678) (by rw [show 2*678 = 1356 by decide, phi1356]; decide +kernel)
theorem grid677x679 : Covered 677 679 := pair cell677 cell678
theorem phi679 : Nat.totient 679 = 576 := step (p := 7) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi1358 : Nat.totient 1358 = 576 := step (p := 2) (m := 679) (by decide +kernel) (by decide) phi679 (by decide +kernel)
theorem cell679 : Covered 679 680 := singleton (i := 679) (by rw [show 2*679 = 1358 by decide, phi1358]; decide +kernel)
theorem phi1360 : Nat.totient 1360 = 512 := step (p := 2) (m := 680) (by decide +kernel) (by decide) phi680 (by decide +kernel)
theorem cell680 : Covered 680 681 := singleton (i := 680) (by rw [show 2*680 = 1360 by decide, phi1360]; decide +kernel)
theorem phi681 : Nat.totient 681 = 452 := step (p := 3) (m := 227) (by decide +kernel) (by decide) phi227 (by decide +kernel)
theorem phi1362 : Nat.totient 1362 = 452 := step (p := 2) (m := 681) (by decide +kernel) (by decide) phi681 (by decide +kernel)
theorem cell681 : Covered 681 682 := singleton (i := 681) (by rw [show 2*681 = 1362 by decide, phi1362]; decide +kernel)
theorem grid680x682 : Covered 680 682 := pair cell680 cell681
theorem grid679x682 : Covered 679 682 := pair cell679 grid680x682
theorem grid677x682 : Covered 677 682 := pair grid677x679 grid679x682
theorem grid673x682 : Covered 673 682 := pair grid673x677 grid677x682
theorem phi1364 : Nat.totient 1364 = 600 := step (p := 2) (m := 682) (by decide +kernel) (by decide) phi682 (by decide +kernel)
theorem cell682 : Covered 682 683 := singleton (i := 682) (by rw [show 2*682 = 1364 by decide, phi1364]; decide +kernel)
theorem phi683 : Nat.totient 683 = 682 := step (p := 683) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1366 : Nat.totient 1366 = 682 := step (p := 2) (m := 683) (by decide +kernel) (by decide) phi683 (by decide +kernel)
theorem cell683 : Covered 683 684 := singleton (i := 683) (by rw [show 2*683 = 1366 by decide, phi1366]; decide +kernel)
theorem grid682x684 : Covered 682 684 := pair cell682 cell683
theorem phi1368 : Nat.totient 1368 = 432 := step (p := 2) (m := 684) (by decide +kernel) (by decide) phi684 (by decide +kernel)
theorem cell684 : Covered 684 685 := singleton (i := 684) (by rw [show 2*684 = 1368 by decide, phi1368]; decide +kernel)
theorem phi685 : Nat.totient 685 = 544 := step (p := 5) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi1370 : Nat.totient 1370 = 544 := step (p := 2) (m := 685) (by decide +kernel) (by decide) phi685 (by decide +kernel)
theorem cell685 : Covered 685 686 := singleton (i := 685) (by rw [show 2*685 = 1370 by decide, phi1370]; decide +kernel)
theorem grid684x686 : Covered 684 686 := pair cell684 cell685
theorem grid682x686 : Covered 682 686 := pair grid682x684 grid684x686
theorem phi1372 : Nat.totient 1372 = 588 := step (p := 2) (m := 686) (by decide +kernel) (by decide) phi686 (by decide +kernel)
theorem cell686 : Covered 686 687 := singleton (i := 686) (by rw [show 2*686 = 1372 by decide, phi1372]; decide +kernel)
theorem phi687 : Nat.totient 687 = 456 := step (p := 3) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem phi1374 : Nat.totient 1374 = 456 := step (p := 2) (m := 687) (by decide +kernel) (by decide) phi687 (by decide +kernel)
theorem cell687 : Covered 687 688 := singleton (i := 687) (by rw [show 2*687 = 1374 by decide, phi1374]; decide +kernel)
theorem grid686x688 : Covered 686 688 := pair cell686 cell687
theorem phi1376 : Nat.totient 1376 = 672 := step (p := 2) (m := 688) (by decide +kernel) (by decide) phi688 (by decide +kernel)
theorem cell688 : Covered 688 689 := singleton (i := 688) (by rw [show 2*688 = 1376 by decide, phi1376]; decide +kernel)
theorem phi689 : Nat.totient 689 = 624 := step (p := 13) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi1378 : Nat.totient 1378 = 624 := step (p := 2) (m := 689) (by decide +kernel) (by decide) phi689 (by decide +kernel)
theorem cell689 : Covered 689 690 := singleton (i := 689) (by rw [show 2*689 = 1378 by decide, phi1378]; decide +kernel)
theorem phi1380 : Nat.totient 1380 = 352 := step (p := 2) (m := 690) (by decide +kernel) (by decide) phi690 (by decide +kernel)
theorem cell690 : Covered 690 691 := singleton (i := 690) (by rw [show 2*690 = 1380 by decide, phi1380]; decide +kernel)
theorem grid689x691 : Covered 689 691 := pair cell689 cell690
theorem grid688x691 : Covered 688 691 := pair cell688 grid689x691
theorem grid686x691 : Covered 686 691 := pair grid686x688 grid688x691
theorem grid682x691 : Covered 682 691 := pair grid682x686 grid686x691
theorem grid673x691 : Covered 673 691 := pair grid673x682 grid682x691
theorem grid655x691 : Covered 655 691 := pair grid655x673 grid673x691
theorem phi691 : Nat.totient 691 = 690 := step (p := 691) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1382 : Nat.totient 1382 = 690 := step (p := 2) (m := 691) (by decide +kernel) (by decide) phi691 (by decide +kernel)
theorem cell691 : Covered 691 692 := singleton (i := 691) (by rw [show 2*691 = 1382 by decide, phi1382]; decide +kernel)
theorem phi1384 : Nat.totient 1384 = 688 := step (p := 2) (m := 692) (by decide +kernel) (by decide) phi692 (by decide +kernel)
theorem cell692 : Covered 692 693 := singleton (i := 692) (by rw [show 2*692 = 1384 by decide, phi1384]; decide +kernel)
theorem grid691x693 : Covered 691 693 := pair cell691 cell692
theorem phi693 : Nat.totient 693 = 360 := step (p := 3) (m := 231) (by decide +kernel) (by decide) phi231 (by decide +kernel)
theorem phi1386 : Nat.totient 1386 = 360 := step (p := 2) (m := 693) (by decide +kernel) (by decide) phi693 (by decide +kernel)
theorem cell693 : Covered 693 694 := singleton (i := 693) (by rw [show 2*693 = 1386 by decide, phi1386]; decide +kernel)
theorem phi1388 : Nat.totient 1388 = 692 := step (p := 2) (m := 694) (by decide +kernel) (by decide) phi694 (by decide +kernel)
theorem cell694 : Covered 694 695 := singleton (i := 694) (by rw [show 2*694 = 1388 by decide, phi1388]; decide +kernel)
theorem grid693x695 : Covered 693 695 := pair cell693 cell694
theorem grid691x695 : Covered 691 695 := pair grid691x693 grid693x695
theorem phi695 : Nat.totient 695 = 552 := step (p := 5) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi1390 : Nat.totient 1390 = 552 := step (p := 2) (m := 695) (by decide +kernel) (by decide) phi695 (by decide +kernel)
theorem cell695 : Covered 695 696 := singleton (i := 695) (by rw [show 2*695 = 1390 by decide, phi1390]; decide +kernel)
theorem phi1392 : Nat.totient 1392 = 448 := step (p := 2) (m := 696) (by decide +kernel) (by decide) phi696 (by decide +kernel)
theorem cell696 : Covered 696 697 := singleton (i := 696) (by rw [show 2*696 = 1392 by decide, phi1392]; decide +kernel)
theorem grid695x697 : Covered 695 697 := pair cell695 cell696
theorem phi697 : Nat.totient 697 = 640 := step (p := 17) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi1394 : Nat.totient 1394 = 640 := step (p := 2) (m := 697) (by decide +kernel) (by decide) phi697 (by decide +kernel)
theorem cell697 : Covered 697 698 := singleton (i := 697) (by rw [show 2*697 = 1394 by decide, phi1394]; decide +kernel)
theorem phi1396 : Nat.totient 1396 = 696 := step (p := 2) (m := 698) (by decide +kernel) (by decide) phi698 (by decide +kernel)
theorem cell698 : Covered 698 699 := singleton (i := 698) (by rw [show 2*698 = 1396 by decide, phi1396]; decide +kernel)
theorem phi699 : Nat.totient 699 = 464 := step (p := 3) (m := 233) (by decide +kernel) (by decide) phi233 (by decide +kernel)
theorem phi1398 : Nat.totient 1398 = 464 := step (p := 2) (m := 699) (by decide +kernel) (by decide) phi699 (by decide +kernel)
theorem cell699 : Covered 699 700 := singleton (i := 699) (by rw [show 2*699 = 1398 by decide, phi1398]; decide +kernel)
theorem grid698x700 : Covered 698 700 := pair cell698 cell699
theorem grid697x700 : Covered 697 700 := pair cell697 grid698x700
theorem grid695x700 : Covered 695 700 := pair grid695x697 grid697x700
theorem grid691x700 : Covered 691 700 := pair grid691x695 grid695x700
theorem phi1400 : Nat.totient 1400 = 480 := step (p := 2) (m := 700) (by decide +kernel) (by decide) phi700 (by decide +kernel)
theorem cell700 : Covered 700 701 := singleton (i := 700) (by rw [show 2*700 = 1400 by decide, phi1400]; decide +kernel)
theorem phi701 : Nat.totient 701 = 700 := step (p := 701) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1402 : Nat.totient 1402 = 700 := step (p := 2) (m := 701) (by decide +kernel) (by decide) phi701 (by decide +kernel)
theorem cell701 : Covered 701 702 := singleton (i := 701) (by rw [show 2*701 = 1402 by decide, phi1402]; decide +kernel)
theorem grid700x702 : Covered 700 702 := pair cell700 cell701
theorem phi1404 : Nat.totient 1404 = 432 := step (p := 2) (m := 702) (by decide +kernel) (by decide) phi702 (by decide +kernel)
theorem cell702 : Covered 702 703 := singleton (i := 702) (by rw [show 2*702 = 1404 by decide, phi1404]; decide +kernel)
theorem phi703 : Nat.totient 703 = 648 := step (p := 19) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi1406 : Nat.totient 1406 = 648 := step (p := 2) (m := 703) (by decide +kernel) (by decide) phi703 (by decide +kernel)
theorem cell703 : Covered 703 704 := singleton (i := 703) (by rw [show 2*703 = 1406 by decide, phi1406]; decide +kernel)
theorem grid702x704 : Covered 702 704 := pair cell702 cell703
theorem grid700x704 : Covered 700 704 := pair grid700x702 grid702x704
theorem phi1408 : Nat.totient 1408 = 640 := step (p := 2) (m := 704) (by decide +kernel) (by decide) phi704 (by decide +kernel)
theorem cell704 : Covered 704 705 := singleton (i := 704) (by rw [show 2*704 = 1408 by decide, phi1408]; decide +kernel)
theorem phi705 : Nat.totient 705 = 368 := step (p := 3) (m := 235) (by decide +kernel) (by decide) phi235 (by decide +kernel)
theorem phi1410 : Nat.totient 1410 = 368 := step (p := 2) (m := 705) (by decide +kernel) (by decide) phi705 (by decide +kernel)
theorem cell705 : Covered 705 706 := singleton (i := 705) (by rw [show 2*705 = 1410 by decide, phi1410]; decide +kernel)
theorem grid704x706 : Covered 704 706 := pair cell704 cell705
theorem phi1412 : Nat.totient 1412 = 704 := step (p := 2) (m := 706) (by decide +kernel) (by decide) phi706 (by decide +kernel)
theorem cell706 : Covered 706 707 := singleton (i := 706) (by rw [show 2*706 = 1412 by decide, phi1412]; decide +kernel)
theorem phi707 : Nat.totient 707 = 600 := step (p := 7) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi1414 : Nat.totient 1414 = 600 := step (p := 2) (m := 707) (by decide +kernel) (by decide) phi707 (by decide +kernel)
theorem cell707 : Covered 707 708 := singleton (i := 707) (by rw [show 2*707 = 1414 by decide, phi1414]; decide +kernel)
theorem phi1416 : Nat.totient 1416 = 464 := step (p := 2) (m := 708) (by decide +kernel) (by decide) phi708 (by decide +kernel)
theorem cell708 : Covered 708 709 := singleton (i := 708) (by rw [show 2*708 = 1416 by decide, phi1416]; decide +kernel)
theorem grid707x709 : Covered 707 709 := pair cell707 cell708
theorem grid706x709 : Covered 706 709 := pair cell706 grid707x709
theorem grid704x709 : Covered 704 709 := pair grid704x706 grid706x709
theorem grid700x709 : Covered 700 709 := pair grid700x704 grid704x709
theorem grid691x709 : Covered 691 709 := pair grid691x700 grid700x709
theorem phi709 : Nat.totient 709 = 708 := step (p := 709) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1418 : Nat.totient 1418 = 708 := step (p := 2) (m := 709) (by decide +kernel) (by decide) phi709 (by decide +kernel)
theorem cell709 : Covered 709 710 := singleton (i := 709) (by rw [show 2*709 = 1418 by decide, phi1418]; decide +kernel)
theorem phi1420 : Nat.totient 1420 = 560 := step (p := 2) (m := 710) (by decide +kernel) (by decide) phi710 (by decide +kernel)
theorem cell710 : Covered 710 711 := singleton (i := 710) (by rw [show 2*710 = 1420 by decide, phi1420]; decide +kernel)
theorem grid709x711 : Covered 709 711 := pair cell709 cell710
theorem phi711 : Nat.totient 711 = 468 := step (p := 3) (m := 237) (by decide +kernel) (by decide) phi237 (by decide +kernel)
theorem phi1422 : Nat.totient 1422 = 468 := step (p := 2) (m := 711) (by decide +kernel) (by decide) phi711 (by decide +kernel)
theorem cell711 : Covered 711 712 := singleton (i := 711) (by rw [show 2*711 = 1422 by decide, phi1422]; decide +kernel)
theorem phi1424 : Nat.totient 1424 = 704 := step (p := 2) (m := 712) (by decide +kernel) (by decide) phi712 (by decide +kernel)
theorem cell712 : Covered 712 713 := singleton (i := 712) (by rw [show 2*712 = 1424 by decide, phi1424]; decide +kernel)
theorem grid711x713 : Covered 711 713 := pair cell711 cell712
theorem grid709x713 : Covered 709 713 := pair grid709x711 grid711x713
theorem phi713 : Nat.totient 713 = 660 := step (p := 23) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi1426 : Nat.totient 1426 = 660 := step (p := 2) (m := 713) (by decide +kernel) (by decide) phi713 (by decide +kernel)
theorem cell713 : Covered 713 714 := singleton (i := 713) (by rw [show 2*713 = 1426 by decide, phi1426]; decide +kernel)
theorem phi1428 : Nat.totient 1428 = 384 := step (p := 2) (m := 714) (by decide +kernel) (by decide) phi714 (by decide +kernel)
theorem cell714 : Covered 714 715 := singleton (i := 714) (by rw [show 2*714 = 1428 by decide, phi1428]; decide +kernel)
theorem grid713x715 : Covered 713 715 := pair cell713 cell714
theorem phi715 : Nat.totient 715 = 480 := step (p := 5) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi1430 : Nat.totient 1430 = 480 := step (p := 2) (m := 715) (by decide +kernel) (by decide) phi715 (by decide +kernel)
theorem cell715 : Covered 715 716 := singleton (i := 715) (by rw [show 2*715 = 1430 by decide, phi1430]; decide +kernel)
theorem phi1432 : Nat.totient 1432 = 712 := step (p := 2) (m := 716) (by decide +kernel) (by decide) phi716 (by decide +kernel)
theorem cell716 : Covered 716 717 := singleton (i := 716) (by rw [show 2*716 = 1432 by decide, phi1432]; decide +kernel)
theorem phi717 : Nat.totient 717 = 476 := step (p := 3) (m := 239) (by decide +kernel) (by decide) phi239 (by decide +kernel)
theorem phi1434 : Nat.totient 1434 = 476 := step (p := 2) (m := 717) (by decide +kernel) (by decide) phi717 (by decide +kernel)
theorem cell717 : Covered 717 718 := singleton (i := 717) (by rw [show 2*717 = 1434 by decide, phi1434]; decide +kernel)
theorem grid716x718 : Covered 716 718 := pair cell716 cell717
theorem grid715x718 : Covered 715 718 := pair cell715 grid716x718
theorem grid713x718 : Covered 713 718 := pair grid713x715 grid715x718
theorem grid709x718 : Covered 709 718 := pair grid709x713 grid713x718
theorem phi1436 : Nat.totient 1436 = 716 := step (p := 2) (m := 718) (by decide +kernel) (by decide) phi718 (by decide +kernel)
theorem cell718 : Covered 718 719 := singleton (i := 718) (by rw [show 2*718 = 1436 by decide, phi1436]; decide +kernel)
theorem phi719 : Nat.totient 719 = 718 := step (p := 719) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1438 : Nat.totient 1438 = 718 := step (p := 2) (m := 719) (by decide +kernel) (by decide) phi719 (by decide +kernel)
theorem cell719 : Covered 719 720 := singleton (i := 719) (by rw [show 2*719 = 1438 by decide, phi1438]; decide +kernel)
theorem grid718x720 : Covered 718 720 := pair cell718 cell719
theorem phi1440 : Nat.totient 1440 = 384 := step (p := 2) (m := 720) (by decide +kernel) (by decide) phi720 (by decide +kernel)
theorem cell720 : Covered 720 721 := singleton (i := 720) (by rw [show 2*720 = 1440 by decide, phi1440]; decide +kernel)
theorem phi721 : Nat.totient 721 = 612 := step (p := 7) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi1442 : Nat.totient 1442 = 612 := step (p := 2) (m := 721) (by decide +kernel) (by decide) phi721 (by decide +kernel)
theorem cell721 : Covered 721 722 := singleton (i := 721) (by rw [show 2*721 = 1442 by decide, phi1442]; decide +kernel)
theorem phi1444 : Nat.totient 1444 = 684 := step (p := 2) (m := 722) (by decide +kernel) (by decide) phi722 (by decide +kernel)
theorem cell722 : Covered 722 723 := singleton (i := 722) (by rw [show 2*722 = 1444 by decide, phi1444]; decide +kernel)
theorem grid721x723 : Covered 721 723 := pair cell721 cell722
theorem grid720x723 : Covered 720 723 := pair cell720 grid721x723
theorem grid718x723 : Covered 718 723 := pair grid718x720 grid720x723
theorem phi723 : Nat.totient 723 = 480 := step (p := 3) (m := 241) (by decide +kernel) (by decide) phi241 (by decide +kernel)
theorem phi1446 : Nat.totient 1446 = 480 := step (p := 2) (m := 723) (by decide +kernel) (by decide) phi723 (by decide +kernel)
theorem cell723 : Covered 723 724 := singleton (i := 723) (by rw [show 2*723 = 1446 by decide, phi1446]; decide +kernel)
theorem phi1448 : Nat.totient 1448 = 720 := step (p := 2) (m := 724) (by decide +kernel) (by decide) phi724 (by decide +kernel)
theorem cell724 : Covered 724 725 := singleton (i := 724) (by rw [show 2*724 = 1448 by decide, phi1448]; decide +kernel)
theorem grid723x725 : Covered 723 725 := pair cell723 cell724
theorem phi725 : Nat.totient 725 = 560 := step (p := 5) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem phi1450 : Nat.totient 1450 = 560 := step (p := 2) (m := 725) (by decide +kernel) (by decide) phi725 (by decide +kernel)
theorem cell725 : Covered 725 726 := singleton (i := 725) (by rw [show 2*725 = 1450 by decide, phi1450]; decide +kernel)
theorem phi1452 : Nat.totient 1452 = 440 := step (p := 2) (m := 726) (by decide +kernel) (by decide) phi726 (by decide +kernel)
theorem cell726 : Covered 726 727 := singleton (i := 726) (by rw [show 2*726 = 1452 by decide, phi1452]; decide +kernel)
theorem phi727 : Nat.totient 727 = 726 := step (p := 727) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1454 : Nat.totient 1454 = 726 := step (p := 2) (m := 727) (by decide +kernel) (by decide) phi727 (by decide +kernel)
theorem cell727 : Covered 727 728 := singleton (i := 727) (by rw [show 2*727 = 1454 by decide, phi1454]; decide +kernel)
theorem grid726x728 : Covered 726 728 := pair cell726 cell727
theorem grid725x728 : Covered 725 728 := pair cell725 grid726x728
theorem grid723x728 : Covered 723 728 := pair grid723x725 grid725x728
theorem grid718x728 : Covered 718 728 := pair grid718x723 grid723x728
theorem grid709x728 : Covered 709 728 := pair grid709x718 grid718x728
theorem grid691x728 : Covered 691 728 := pair grid691x709 grid709x728
theorem grid655x728 : Covered 655 728 := pair grid655x691 grid691x728
theorem grid583x728 : Covered 583 728 := pair grid583x655 grid655x728
theorem phi1456 : Nat.totient 1456 = 576 := step (p := 2) (m := 728) (by decide +kernel) (by decide) phi728 (by decide +kernel)
theorem cell728 : Covered 728 729 := singleton (i := 728) (by rw [show 2*728 = 1456 by decide, phi1456]; decide +kernel)
theorem phi729 : Nat.totient 729 = 486 := step (p := 3) (m := 243) (by decide +kernel) (by decide) phi243 (by decide +kernel)
theorem phi1458 : Nat.totient 1458 = 486 := step (p := 2) (m := 729) (by decide +kernel) (by decide) phi729 (by decide +kernel)
theorem cell729 : Covered 729 730 := singleton (i := 729) (by rw [show 2*729 = 1458 by decide, phi1458]; decide +kernel)
theorem grid728x730 : Covered 728 730 := pair cell728 cell729
theorem phi1460 : Nat.totient 1460 = 576 := step (p := 2) (m := 730) (by decide +kernel) (by decide) phi730 (by decide +kernel)
theorem cell730 : Covered 730 731 := singleton (i := 730) (by rw [show 2*730 = 1460 by decide, phi1460]; decide +kernel)
theorem phi731 : Nat.totient 731 = 672 := step (p := 17) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1462 : Nat.totient 1462 = 672 := step (p := 2) (m := 731) (by decide +kernel) (by decide) phi731 (by decide +kernel)
theorem cell731 : Covered 731 732 := singleton (i := 731) (by rw [show 2*731 = 1462 by decide, phi1462]; decide +kernel)
theorem grid730x732 : Covered 730 732 := pair cell730 cell731
theorem grid728x732 : Covered 728 732 := pair grid728x730 grid730x732
theorem phi1464 : Nat.totient 1464 = 480 := step (p := 2) (m := 732) (by decide +kernel) (by decide) phi732 (by decide +kernel)
theorem cell732 : Covered 732 733 := singleton (i := 732) (by rw [show 2*732 = 1464 by decide, phi1464]; decide +kernel)
theorem phi733 : Nat.totient 733 = 732 := step (p := 733) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1466 : Nat.totient 1466 = 732 := step (p := 2) (m := 733) (by decide +kernel) (by decide) phi733 (by decide +kernel)
theorem cell733 : Covered 733 734 := singleton (i := 733) (by rw [show 2*733 = 1466 by decide, phi1466]; decide +kernel)
theorem grid732x734 : Covered 732 734 := pair cell732 cell733
theorem phi1468 : Nat.totient 1468 = 732 := step (p := 2) (m := 734) (by decide +kernel) (by decide) phi734 (by decide +kernel)
theorem cell734 : Covered 734 735 := singleton (i := 734) (by rw [show 2*734 = 1468 by decide, phi1468]; decide +kernel)
theorem phi735 : Nat.totient 735 = 336 := step (p := 3) (m := 245) (by decide +kernel) (by decide) phi245 (by decide +kernel)
theorem phi1470 : Nat.totient 1470 = 336 := step (p := 2) (m := 735) (by decide +kernel) (by decide) phi735 (by decide +kernel)
theorem cell735 : Covered 735 736 := singleton (i := 735) (by rw [show 2*735 = 1470 by decide, phi1470]; decide +kernel)
theorem phi1472 : Nat.totient 1472 = 704 := step (p := 2) (m := 736) (by decide +kernel) (by decide) phi736 (by decide +kernel)
theorem cell736 : Covered 736 737 := singleton (i := 736) (by rw [show 2*736 = 1472 by decide, phi1472]; decide +kernel)
theorem grid735x737 : Covered 735 737 := pair cell735 cell736
theorem grid734x737 : Covered 734 737 := pair cell734 grid735x737
theorem grid732x737 : Covered 732 737 := pair grid732x734 grid734x737
theorem grid728x737 : Covered 728 737 := pair grid728x732 grid732x737
theorem phi737 : Nat.totient 737 = 660 := step (p := 11) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi1474 : Nat.totient 1474 = 660 := step (p := 2) (m := 737) (by decide +kernel) (by decide) phi737 (by decide +kernel)
theorem cell737 : Covered 737 738 := singleton (i := 737) (by rw [show 2*737 = 1474 by decide, phi1474]; decide +kernel)
theorem phi1476 : Nat.totient 1476 = 480 := step (p := 2) (m := 738) (by decide +kernel) (by decide) phi738 (by decide +kernel)
theorem cell738 : Covered 738 739 := singleton (i := 738) (by rw [show 2*738 = 1476 by decide, phi1476]; decide +kernel)
theorem grid737x739 : Covered 737 739 := pair cell737 cell738
theorem phi739 : Nat.totient 739 = 738 := step (p := 739) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1478 : Nat.totient 1478 = 738 := step (p := 2) (m := 739) (by decide +kernel) (by decide) phi739 (by decide +kernel)
theorem cell739 : Covered 739 740 := singleton (i := 739) (by rw [show 2*739 = 1478 by decide, phi1478]; decide +kernel)
theorem phi1480 : Nat.totient 1480 = 576 := step (p := 2) (m := 740) (by decide +kernel) (by decide) phi740 (by decide +kernel)
theorem cell740 : Covered 740 741 := singleton (i := 740) (by rw [show 2*740 = 1480 by decide, phi1480]; decide +kernel)
theorem grid739x741 : Covered 739 741 := pair cell739 cell740
theorem grid737x741 : Covered 737 741 := pair grid737x739 grid739x741
theorem phi741 : Nat.totient 741 = 432 := step (p := 3) (m := 247) (by decide +kernel) (by decide) phi247 (by decide +kernel)
theorem phi1482 : Nat.totient 1482 = 432 := step (p := 2) (m := 741) (by decide +kernel) (by decide) phi741 (by decide +kernel)
theorem cell741 : Covered 741 742 := singleton (i := 741) (by rw [show 2*741 = 1482 by decide, phi1482]; decide +kernel)

end GoldbachEnergy.TailGrid
