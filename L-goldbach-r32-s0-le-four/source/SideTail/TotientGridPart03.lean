module

public import SideTail.TotientGridPart02

@[expose] public section
namespace GoldbachEnergy.TailGrid
set_option maxRecDepth 5000
theorem phi1484 : Nat.totient 1484 = 624 := step (p := 2) (m := 742) (by decide +kernel) (by decide) phi742 (by decide +kernel)
theorem cell742 : Covered 742 743 := singleton (i := 742) (by rw [show 2*742 = 1484 by decide, phi1484]; decide +kernel)
theorem grid741x743 : Covered 741 743 := pair cell741 cell742
theorem phi743 : Nat.totient 743 = 742 := step (p := 743) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1486 : Nat.totient 1486 = 742 := step (p := 2) (m := 743) (by decide +kernel) (by decide) phi743 (by decide +kernel)
theorem cell743 : Covered 743 744 := singleton (i := 743) (by rw [show 2*743 = 1486 by decide, phi1486]; decide +kernel)
theorem phi1488 : Nat.totient 1488 = 480 := step (p := 2) (m := 744) (by decide +kernel) (by decide) phi744 (by decide +kernel)
theorem cell744 : Covered 744 745 := singleton (i := 744) (by rw [show 2*744 = 1488 by decide, phi1488]; decide +kernel)
theorem phi745 : Nat.totient 745 = 592 := step (p := 5) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi1490 : Nat.totient 1490 = 592 := step (p := 2) (m := 745) (by decide +kernel) (by decide) phi745 (by decide +kernel)
theorem cell745 : Covered 745 746 := singleton (i := 745) (by rw [show 2*745 = 1490 by decide, phi1490]; decide +kernel)
theorem grid744x746 : Covered 744 746 := pair cell744 cell745
theorem grid743x746 : Covered 743 746 := pair cell743 grid744x746
theorem grid741x746 : Covered 741 746 := pair grid741x743 grid743x746
theorem grid737x746 : Covered 737 746 := pair grid737x741 grid741x746
theorem grid728x746 : Covered 728 746 := pair grid728x737 grid737x746
theorem phi1492 : Nat.totient 1492 = 744 := step (p := 2) (m := 746) (by decide +kernel) (by decide) phi746 (by decide +kernel)
theorem cell746 : Covered 746 747 := singleton (i := 746) (by rw [show 2*746 = 1492 by decide, phi1492]; decide +kernel)
theorem phi747 : Nat.totient 747 = 492 := step (p := 3) (m := 249) (by decide +kernel) (by decide) phi249 (by decide +kernel)
theorem phi1494 : Nat.totient 1494 = 492 := step (p := 2) (m := 747) (by decide +kernel) (by decide) phi747 (by decide +kernel)
theorem cell747 : Covered 747 748 := singleton (i := 747) (by rw [show 2*747 = 1494 by decide, phi1494]; decide +kernel)
theorem grid746x748 : Covered 746 748 := pair cell746 cell747
theorem phi1496 : Nat.totient 1496 = 640 := step (p := 2) (m := 748) (by decide +kernel) (by decide) phi748 (by decide +kernel)
theorem cell748 : Covered 748 749 := singleton (i := 748) (by rw [show 2*748 = 1496 by decide, phi1496]; decide +kernel)
theorem phi749 : Nat.totient 749 = 636 := step (p := 7) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi1498 : Nat.totient 1498 = 636 := step (p := 2) (m := 749) (by decide +kernel) (by decide) phi749 (by decide +kernel)
theorem cell749 : Covered 749 750 := singleton (i := 749) (by rw [show 2*749 = 1498 by decide, phi1498]; decide +kernel)
theorem grid748x750 : Covered 748 750 := pair cell748 cell749
theorem grid746x750 : Covered 746 750 := pair grid746x748 grid748x750
theorem phi1500 : Nat.totient 1500 = 400 := step (p := 2) (m := 750) (by decide +kernel) (by decide) phi750 (by decide +kernel)
theorem cell750 : Covered 750 751 := singleton (i := 750) (by rw [show 2*750 = 1500 by decide, phi1500]; decide +kernel)
theorem phi751 : Nat.totient 751 = 750 := step (p := 751) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1502 : Nat.totient 1502 = 750 := step (p := 2) (m := 751) (by decide +kernel) (by decide) phi751 (by decide +kernel)
theorem cell751 : Covered 751 752 := singleton (i := 751) (by rw [show 2*751 = 1502 by decide, phi1502]; decide +kernel)
theorem grid750x752 : Covered 750 752 := pair cell750 cell751
theorem phi1504 : Nat.totient 1504 = 736 := step (p := 2) (m := 752) (by decide +kernel) (by decide) phi752 (by decide +kernel)
theorem cell752 : Covered 752 753 := singleton (i := 752) (by rw [show 2*752 = 1504 by decide, phi1504]; decide +kernel)
theorem phi753 : Nat.totient 753 = 500 := step (p := 3) (m := 251) (by decide +kernel) (by decide) phi251 (by decide +kernel)
theorem phi1506 : Nat.totient 1506 = 500 := step (p := 2) (m := 753) (by decide +kernel) (by decide) phi753 (by decide +kernel)
theorem cell753 : Covered 753 754 := singleton (i := 753) (by rw [show 2*753 = 1506 by decide, phi1506]; decide +kernel)
theorem phi1508 : Nat.totient 1508 = 672 := step (p := 2) (m := 754) (by decide +kernel) (by decide) phi754 (by decide +kernel)
theorem cell754 : Covered 754 755 := singleton (i := 754) (by rw [show 2*754 = 1508 by decide, phi1508]; decide +kernel)
theorem grid753x755 : Covered 753 755 := pair cell753 cell754
theorem grid752x755 : Covered 752 755 := pair cell752 grid753x755
theorem grid750x755 : Covered 750 755 := pair grid750x752 grid752x755
theorem grid746x755 : Covered 746 755 := pair grid746x750 grid750x755
theorem phi755 : Nat.totient 755 = 600 := step (p := 5) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi1510 : Nat.totient 1510 = 600 := step (p := 2) (m := 755) (by decide +kernel) (by decide) phi755 (by decide +kernel)
theorem cell755 : Covered 755 756 := singleton (i := 755) (by rw [show 2*755 = 1510 by decide, phi1510]; decide +kernel)
theorem phi1512 : Nat.totient 1512 = 432 := step (p := 2) (m := 756) (by decide +kernel) (by decide) phi756 (by decide +kernel)
theorem cell756 : Covered 756 757 := singleton (i := 756) (by rw [show 2*756 = 1512 by decide, phi1512]; decide +kernel)
theorem grid755x757 : Covered 755 757 := pair cell755 cell756
theorem phi757 : Nat.totient 757 = 756 := step (p := 757) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1514 : Nat.totient 1514 = 756 := step (p := 2) (m := 757) (by decide +kernel) (by decide) phi757 (by decide +kernel)
theorem cell757 : Covered 757 758 := singleton (i := 757) (by rw [show 2*757 = 1514 by decide, phi1514]; decide +kernel)
theorem phi1516 : Nat.totient 1516 = 756 := step (p := 2) (m := 758) (by decide +kernel) (by decide) phi758 (by decide +kernel)
theorem cell758 : Covered 758 759 := singleton (i := 758) (by rw [show 2*758 = 1516 by decide, phi1516]; decide +kernel)
theorem grid757x759 : Covered 757 759 := pair cell757 cell758
theorem grid755x759 : Covered 755 759 := pair grid755x757 grid757x759
theorem phi759 : Nat.totient 759 = 440 := step (p := 3) (m := 253) (by decide +kernel) (by decide) phi253 (by decide +kernel)
theorem phi1518 : Nat.totient 1518 = 440 := step (p := 2) (m := 759) (by decide +kernel) (by decide) phi759 (by decide +kernel)
theorem cell759 : Covered 759 760 := singleton (i := 759) (by rw [show 2*759 = 1518 by decide, phi1518]; decide +kernel)
theorem phi1520 : Nat.totient 1520 = 576 := step (p := 2) (m := 760) (by decide +kernel) (by decide) phi760 (by decide +kernel)
theorem cell760 : Covered 760 761 := singleton (i := 760) (by rw [show 2*760 = 1520 by decide, phi1520]; decide +kernel)
theorem grid759x761 : Covered 759 761 := pair cell759 cell760
theorem phi761 : Nat.totient 761 = 760 := step (p := 761) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1522 : Nat.totient 1522 = 760 := step (p := 2) (m := 761) (by decide +kernel) (by decide) phi761 (by decide +kernel)
theorem cell761 : Covered 761 762 := singleton (i := 761) (by rw [show 2*761 = 1522 by decide, phi1522]; decide +kernel)
theorem phi1524 : Nat.totient 1524 = 504 := step (p := 2) (m := 762) (by decide +kernel) (by decide) phi762 (by decide +kernel)
theorem cell762 : Covered 762 763 := singleton (i := 762) (by rw [show 2*762 = 1524 by decide, phi1524]; decide +kernel)
theorem phi763 : Nat.totient 763 = 648 := step (p := 7) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi1526 : Nat.totient 1526 = 648 := step (p := 2) (m := 763) (by decide +kernel) (by decide) phi763 (by decide +kernel)
theorem cell763 : Covered 763 764 := singleton (i := 763) (by rw [show 2*763 = 1526 by decide, phi1526]; decide +kernel)
theorem grid762x764 : Covered 762 764 := pair cell762 cell763
theorem grid761x764 : Covered 761 764 := pair cell761 grid762x764
theorem grid759x764 : Covered 759 764 := pair grid759x761 grid761x764
theorem grid755x764 : Covered 755 764 := pair grid755x759 grid759x764
theorem grid746x764 : Covered 746 764 := pair grid746x755 grid755x764
theorem grid728x764 : Covered 728 764 := pair grid728x746 grid746x764
theorem phi1528 : Nat.totient 1528 = 760 := step (p := 2) (m := 764) (by decide +kernel) (by decide) phi764 (by decide +kernel)
theorem cell764 : Covered 764 765 := singleton (i := 764) (by rw [show 2*764 = 1528 by decide, phi1528]; decide +kernel)
theorem phi765 : Nat.totient 765 = 384 := step (p := 3) (m := 255) (by decide +kernel) (by decide) phi255 (by decide +kernel)
theorem phi1530 : Nat.totient 1530 = 384 := step (p := 2) (m := 765) (by decide +kernel) (by decide) phi765 (by decide +kernel)
theorem cell765 : Covered 765 766 := singleton (i := 765) (by rw [show 2*765 = 1530 by decide, phi1530]; decide +kernel)
theorem grid764x766 : Covered 764 766 := pair cell764 cell765
theorem phi1532 : Nat.totient 1532 = 764 := step (p := 2) (m := 766) (by decide +kernel) (by decide) phi766 (by decide +kernel)
theorem cell766 : Covered 766 767 := singleton (i := 766) (by rw [show 2*766 = 1532 by decide, phi1532]; decide +kernel)
theorem phi767 : Nat.totient 767 = 696 := step (p := 13) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi1534 : Nat.totient 1534 = 696 := step (p := 2) (m := 767) (by decide +kernel) (by decide) phi767 (by decide +kernel)
theorem cell767 : Covered 767 768 := singleton (i := 767) (by rw [show 2*767 = 1534 by decide, phi1534]; decide +kernel)
theorem grid766x768 : Covered 766 768 := pair cell766 cell767
theorem grid764x768 : Covered 764 768 := pair grid764x766 grid766x768
theorem phi1536 : Nat.totient 1536 = 512 := step (p := 2) (m := 768) (by decide +kernel) (by decide) phi768 (by decide +kernel)
theorem cell768 : Covered 768 769 := singleton (i := 768) (by rw [show 2*768 = 1536 by decide, phi1536]; decide +kernel)
theorem phi769 : Nat.totient 769 = 768 := step (p := 769) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1538 : Nat.totient 1538 = 768 := step (p := 2) (m := 769) (by decide +kernel) (by decide) phi769 (by decide +kernel)
theorem cell769 : Covered 769 770 := singleton (i := 769) (by rw [show 2*769 = 1538 by decide, phi1538]; decide +kernel)
theorem grid768x770 : Covered 768 770 := pair cell768 cell769
theorem phi1540 : Nat.totient 1540 = 480 := step (p := 2) (m := 770) (by decide +kernel) (by decide) phi770 (by decide +kernel)
theorem cell770 : Covered 770 771 := singleton (i := 770) (by rw [show 2*770 = 1540 by decide, phi1540]; decide +kernel)
theorem phi771 : Nat.totient 771 = 512 := step (p := 3) (m := 257) (by decide +kernel) (by decide) phi257 (by decide +kernel)
theorem phi1542 : Nat.totient 1542 = 512 := step (p := 2) (m := 771) (by decide +kernel) (by decide) phi771 (by decide +kernel)
theorem cell771 : Covered 771 772 := singleton (i := 771) (by rw [show 2*771 = 1542 by decide, phi1542]; decide +kernel)
theorem phi1544 : Nat.totient 1544 = 768 := step (p := 2) (m := 772) (by decide +kernel) (by decide) phi772 (by decide +kernel)
theorem cell772 : Covered 772 773 := singleton (i := 772) (by rw [show 2*772 = 1544 by decide, phi1544]; decide +kernel)
theorem grid771x773 : Covered 771 773 := pair cell771 cell772
theorem grid770x773 : Covered 770 773 := pair cell770 grid771x773
theorem grid768x773 : Covered 768 773 := pair grid768x770 grid770x773
theorem grid764x773 : Covered 764 773 := pair grid764x768 grid768x773
theorem phi773 : Nat.totient 773 = 772 := step (p := 773) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1546 : Nat.totient 1546 = 772 := step (p := 2) (m := 773) (by decide +kernel) (by decide) phi773 (by decide +kernel)
theorem cell773 : Covered 773 774 := singleton (i := 773) (by rw [show 2*773 = 1546 by decide, phi1546]; decide +kernel)
theorem phi1548 : Nat.totient 1548 = 504 := step (p := 2) (m := 774) (by decide +kernel) (by decide) phi774 (by decide +kernel)
theorem cell774 : Covered 774 775 := singleton (i := 774) (by rw [show 2*774 = 1548 by decide, phi1548]; decide +kernel)
theorem grid773x775 : Covered 773 775 := pair cell773 cell774
theorem phi775 : Nat.totient 775 = 600 := step (p := 5) (m := 155) (by decide +kernel) (by decide) phi155 (by decide +kernel)
theorem phi1550 : Nat.totient 1550 = 600 := step (p := 2) (m := 775) (by decide +kernel) (by decide) phi775 (by decide +kernel)
theorem cell775 : Covered 775 776 := singleton (i := 775) (by rw [show 2*775 = 1550 by decide, phi1550]; decide +kernel)
theorem phi1552 : Nat.totient 1552 = 768 := step (p := 2) (m := 776) (by decide +kernel) (by decide) phi776 (by decide +kernel)
theorem cell776 : Covered 776 777 := singleton (i := 776) (by rw [show 2*776 = 1552 by decide, phi1552]; decide +kernel)
theorem grid775x777 : Covered 775 777 := pair cell775 cell776
theorem grid773x777 : Covered 773 777 := pair grid773x775 grid775x777
theorem phi777 : Nat.totient 777 = 432 := step (p := 3) (m := 259) (by decide +kernel) (by decide) phi259 (by decide +kernel)
theorem phi1554 : Nat.totient 1554 = 432 := step (p := 2) (m := 777) (by decide +kernel) (by decide) phi777 (by decide +kernel)
theorem cell777 : Covered 777 778 := singleton (i := 777) (by rw [show 2*777 = 1554 by decide, phi1554]; decide +kernel)
theorem phi1556 : Nat.totient 1556 = 776 := step (p := 2) (m := 778) (by decide +kernel) (by decide) phi778 (by decide +kernel)
theorem cell778 : Covered 778 779 := singleton (i := 778) (by rw [show 2*778 = 1556 by decide, phi1556]; decide +kernel)
theorem grid777x779 : Covered 777 779 := pair cell777 cell778
theorem phi779 : Nat.totient 779 = 720 := step (p := 19) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi1558 : Nat.totient 1558 = 720 := step (p := 2) (m := 779) (by decide +kernel) (by decide) phi779 (by decide +kernel)
theorem cell779 : Covered 779 780 := singleton (i := 779) (by rw [show 2*779 = 1558 by decide, phi1558]; decide +kernel)
theorem phi1560 : Nat.totient 1560 = 384 := step (p := 2) (m := 780) (by decide +kernel) (by decide) phi780 (by decide +kernel)
theorem cell780 : Covered 780 781 := singleton (i := 780) (by rw [show 2*780 = 1560 by decide, phi1560]; decide +kernel)
theorem phi781 : Nat.totient 781 = 700 := step (p := 11) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi1562 : Nat.totient 1562 = 700 := step (p := 2) (m := 781) (by decide +kernel) (by decide) phi781 (by decide +kernel)
theorem cell781 : Covered 781 782 := singleton (i := 781) (by rw [show 2*781 = 1562 by decide, phi1562]; decide +kernel)
theorem grid780x782 : Covered 780 782 := pair cell780 cell781
theorem grid779x782 : Covered 779 782 := pair cell779 grid780x782
theorem grid777x782 : Covered 777 782 := pair grid777x779 grid779x782
theorem grid773x782 : Covered 773 782 := pair grid773x777 grid777x782
theorem grid764x782 : Covered 764 782 := pair grid764x773 grid773x782
theorem phi1564 : Nat.totient 1564 = 704 := step (p := 2) (m := 782) (by decide +kernel) (by decide) phi782 (by decide +kernel)
theorem cell782 : Covered 782 783 := singleton (i := 782) (by rw [show 2*782 = 1564 by decide, phi1564]; decide +kernel)
theorem phi783 : Nat.totient 783 = 504 := step (p := 3) (m := 261) (by decide +kernel) (by decide) phi261 (by decide +kernel)
theorem phi1566 : Nat.totient 1566 = 504 := step (p := 2) (m := 783) (by decide +kernel) (by decide) phi783 (by decide +kernel)
theorem cell783 : Covered 783 784 := singleton (i := 783) (by rw [show 2*783 = 1566 by decide, phi1566]; decide +kernel)
theorem grid782x784 : Covered 782 784 := pair cell782 cell783
theorem phi1568 : Nat.totient 1568 = 672 := step (p := 2) (m := 784) (by decide +kernel) (by decide) phi784 (by decide +kernel)
theorem cell784 : Covered 784 785 := singleton (i := 784) (by rw [show 2*784 = 1568 by decide, phi1568]; decide +kernel)
theorem phi785 : Nat.totient 785 = 624 := step (p := 5) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi1570 : Nat.totient 1570 = 624 := step (p := 2) (m := 785) (by decide +kernel) (by decide) phi785 (by decide +kernel)
theorem cell785 : Covered 785 786 := singleton (i := 785) (by rw [show 2*785 = 1570 by decide, phi1570]; decide +kernel)
theorem grid784x786 : Covered 784 786 := pair cell784 cell785
theorem grid782x786 : Covered 782 786 := pair grid782x784 grid784x786
theorem phi1572 : Nat.totient 1572 = 520 := step (p := 2) (m := 786) (by decide +kernel) (by decide) phi786 (by decide +kernel)
theorem cell786 : Covered 786 787 := singleton (i := 786) (by rw [show 2*786 = 1572 by decide, phi1572]; decide +kernel)
theorem phi787 : Nat.totient 787 = 786 := step (p := 787) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1574 : Nat.totient 1574 = 786 := step (p := 2) (m := 787) (by decide +kernel) (by decide) phi787 (by decide +kernel)
theorem cell787 : Covered 787 788 := singleton (i := 787) (by rw [show 2*787 = 1574 by decide, phi1574]; decide +kernel)
theorem grid786x788 : Covered 786 788 := pair cell786 cell787
theorem phi1576 : Nat.totient 1576 = 784 := step (p := 2) (m := 788) (by decide +kernel) (by decide) phi788 (by decide +kernel)
theorem cell788 : Covered 788 789 := singleton (i := 788) (by rw [show 2*788 = 1576 by decide, phi1576]; decide +kernel)
theorem phi789 : Nat.totient 789 = 524 := step (p := 3) (m := 263) (by decide +kernel) (by decide) phi263 (by decide +kernel)
theorem phi1578 : Nat.totient 1578 = 524 := step (p := 2) (m := 789) (by decide +kernel) (by decide) phi789 (by decide +kernel)
theorem cell789 : Covered 789 790 := singleton (i := 789) (by rw [show 2*789 = 1578 by decide, phi1578]; decide +kernel)
theorem phi1580 : Nat.totient 1580 = 624 := step (p := 2) (m := 790) (by decide +kernel) (by decide) phi790 (by decide +kernel)
theorem cell790 : Covered 790 791 := singleton (i := 790) (by rw [show 2*790 = 1580 by decide, phi1580]; decide +kernel)
theorem grid789x791 : Covered 789 791 := pair cell789 cell790
theorem grid788x791 : Covered 788 791 := pair cell788 grid789x791
theorem grid786x791 : Covered 786 791 := pair grid786x788 grid788x791
theorem grid782x791 : Covered 782 791 := pair grid782x786 grid786x791
theorem phi791 : Nat.totient 791 = 672 := step (p := 7) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi1582 : Nat.totient 1582 = 672 := step (p := 2) (m := 791) (by decide +kernel) (by decide) phi791 (by decide +kernel)
theorem cell791 : Covered 791 792 := singleton (i := 791) (by rw [show 2*791 = 1582 by decide, phi1582]; decide +kernel)
theorem phi1584 : Nat.totient 1584 = 480 := step (p := 2) (m := 792) (by decide +kernel) (by decide) phi792 (by decide +kernel)
theorem cell792 : Covered 792 793 := singleton (i := 792) (by rw [show 2*792 = 1584 by decide, phi1584]; decide +kernel)
theorem grid791x793 : Covered 791 793 := pair cell791 cell792
theorem phi793 : Nat.totient 793 = 720 := step (p := 13) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi1586 : Nat.totient 1586 = 720 := step (p := 2) (m := 793) (by decide +kernel) (by decide) phi793 (by decide +kernel)
theorem cell793 : Covered 793 794 := singleton (i := 793) (by rw [show 2*793 = 1586 by decide, phi1586]; decide +kernel)
theorem phi1588 : Nat.totient 1588 = 792 := step (p := 2) (m := 794) (by decide +kernel) (by decide) phi794 (by decide +kernel)
theorem cell794 : Covered 794 795 := singleton (i := 794) (by rw [show 2*794 = 1588 by decide, phi1588]; decide +kernel)
theorem phi795 : Nat.totient 795 = 416 := step (p := 3) (m := 265) (by decide +kernel) (by decide) phi265 (by decide +kernel)
theorem phi1590 : Nat.totient 1590 = 416 := step (p := 2) (m := 795) (by decide +kernel) (by decide) phi795 (by decide +kernel)
theorem cell795 : Covered 795 796 := singleton (i := 795) (by rw [show 2*795 = 1590 by decide, phi1590]; decide +kernel)
theorem grid794x796 : Covered 794 796 := pair cell794 cell795
theorem grid793x796 : Covered 793 796 := pair cell793 grid794x796
theorem grid791x796 : Covered 791 796 := pair grid791x793 grid793x796
theorem phi1592 : Nat.totient 1592 = 792 := step (p := 2) (m := 796) (by decide +kernel) (by decide) phi796 (by decide +kernel)
theorem cell796 : Covered 796 797 := singleton (i := 796) (by rw [show 2*796 = 1592 by decide, phi1592]; decide +kernel)
theorem phi797 : Nat.totient 797 = 796 := step (p := 797) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1594 : Nat.totient 1594 = 796 := step (p := 2) (m := 797) (by decide +kernel) (by decide) phi797 (by decide +kernel)
theorem cell797 : Covered 797 798 := singleton (i := 797) (by rw [show 2*797 = 1594 by decide, phi1594]; decide +kernel)
theorem grid796x798 : Covered 796 798 := pair cell796 cell797
theorem phi1596 : Nat.totient 1596 = 432 := step (p := 2) (m := 798) (by decide +kernel) (by decide) phi798 (by decide +kernel)
theorem cell798 : Covered 798 799 := singleton (i := 798) (by rw [show 2*798 = 1596 by decide, phi1596]; decide +kernel)
theorem phi799 : Nat.totient 799 = 736 := step (p := 17) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi1598 : Nat.totient 1598 = 736 := step (p := 2) (m := 799) (by decide +kernel) (by decide) phi799 (by decide +kernel)
theorem cell799 : Covered 799 800 := singleton (i := 799) (by rw [show 2*799 = 1598 by decide, phi1598]; decide +kernel)
theorem phi1600 : Nat.totient 1600 = 640 := step (p := 2) (m := 800) (by decide +kernel) (by decide) phi800 (by decide +kernel)
theorem cell800 : Covered 800 801 := singleton (i := 800) (by rw [show 2*800 = 1600 by decide, phi1600]; decide +kernel)
theorem grid799x801 : Covered 799 801 := pair cell799 cell800
theorem grid798x801 : Covered 798 801 := pair cell798 grid799x801
theorem grid796x801 : Covered 796 801 := pair grid796x798 grid798x801
theorem grid791x801 : Covered 791 801 := pair grid791x796 grid796x801
theorem grid782x801 : Covered 782 801 := pair grid782x791 grid791x801
theorem grid764x801 : Covered 764 801 := pair grid764x782 grid782x801
theorem grid728x801 : Covered 728 801 := pair grid728x764 grid764x801
theorem phi801 : Nat.totient 801 = 528 := step (p := 3) (m := 267) (by decide +kernel) (by decide) phi267 (by decide +kernel)
theorem phi1602 : Nat.totient 1602 = 528 := step (p := 2) (m := 801) (by decide +kernel) (by decide) phi801 (by decide +kernel)
theorem cell801 : Covered 801 802 := singleton (i := 801) (by rw [show 2*801 = 1602 by decide, phi1602]; decide +kernel)
theorem phi1604 : Nat.totient 1604 = 800 := step (p := 2) (m := 802) (by decide +kernel) (by decide) phi802 (by decide +kernel)
theorem cell802 : Covered 802 803 := singleton (i := 802) (by rw [show 2*802 = 1604 by decide, phi1604]; decide +kernel)
theorem grid801x803 : Covered 801 803 := pair cell801 cell802
theorem phi803 : Nat.totient 803 = 720 := step (p := 11) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi1606 : Nat.totient 1606 = 720 := step (p := 2) (m := 803) (by decide +kernel) (by decide) phi803 (by decide +kernel)
theorem cell803 : Covered 803 804 := singleton (i := 803) (by rw [show 2*803 = 1606 by decide, phi1606]; decide +kernel)
theorem phi1608 : Nat.totient 1608 = 528 := step (p := 2) (m := 804) (by decide +kernel) (by decide) phi804 (by decide +kernel)
theorem cell804 : Covered 804 805 := singleton (i := 804) (by rw [show 2*804 = 1608 by decide, phi1608]; decide +kernel)
theorem grid803x805 : Covered 803 805 := pair cell803 cell804
theorem grid801x805 : Covered 801 805 := pair grid801x803 grid803x805
theorem phi805 : Nat.totient 805 = 528 := step (p := 5) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem phi1610 : Nat.totient 1610 = 528 := step (p := 2) (m := 805) (by decide +kernel) (by decide) phi805 (by decide +kernel)
theorem cell805 : Covered 805 806 := singleton (i := 805) (by rw [show 2*805 = 1610 by decide, phi1610]; decide +kernel)
theorem phi1612 : Nat.totient 1612 = 720 := step (p := 2) (m := 806) (by decide +kernel) (by decide) phi806 (by decide +kernel)
theorem cell806 : Covered 806 807 := singleton (i := 806) (by rw [show 2*806 = 1612 by decide, phi1612]; decide +kernel)
theorem grid805x807 : Covered 805 807 := pair cell805 cell806
theorem phi807 : Nat.totient 807 = 536 := step (p := 3) (m := 269) (by decide +kernel) (by decide) phi269 (by decide +kernel)
theorem phi1614 : Nat.totient 1614 = 536 := step (p := 2) (m := 807) (by decide +kernel) (by decide) phi807 (by decide +kernel)
theorem cell807 : Covered 807 808 := singleton (i := 807) (by rw [show 2*807 = 1614 by decide, phi1614]; decide +kernel)
theorem phi1616 : Nat.totient 1616 = 800 := step (p := 2) (m := 808) (by decide +kernel) (by decide) phi808 (by decide +kernel)
theorem cell808 : Covered 808 809 := singleton (i := 808) (by rw [show 2*808 = 1616 by decide, phi1616]; decide +kernel)
theorem phi809 : Nat.totient 809 = 808 := step (p := 809) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1618 : Nat.totient 1618 = 808 := step (p := 2) (m := 809) (by decide +kernel) (by decide) phi809 (by decide +kernel)
theorem cell809 : Covered 809 810 := singleton (i := 809) (by rw [show 2*809 = 1618 by decide, phi1618]; decide +kernel)
theorem grid808x810 : Covered 808 810 := pair cell808 cell809
theorem grid807x810 : Covered 807 810 := pair cell807 grid808x810
theorem grid805x810 : Covered 805 810 := pair grid805x807 grid807x810
theorem grid801x810 : Covered 801 810 := pair grid801x805 grid805x810
theorem phi1620 : Nat.totient 1620 = 432 := step (p := 2) (m := 810) (by decide +kernel) (by decide) phi810 (by decide +kernel)
theorem cell810 : Covered 810 811 := singleton (i := 810) (by rw [show 2*810 = 1620 by decide, phi1620]; decide +kernel)
theorem phi811 : Nat.totient 811 = 810 := step (p := 811) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1622 : Nat.totient 1622 = 810 := step (p := 2) (m := 811) (by decide +kernel) (by decide) phi811 (by decide +kernel)
theorem cell811 : Covered 811 812 := singleton (i := 811) (by rw [show 2*811 = 1622 by decide, phi1622]; decide +kernel)
theorem grid810x812 : Covered 810 812 := pair cell810 cell811
theorem phi1624 : Nat.totient 1624 = 672 := step (p := 2) (m := 812) (by decide +kernel) (by decide) phi812 (by decide +kernel)
theorem cell812 : Covered 812 813 := singleton (i := 812) (by rw [show 2*812 = 1624 by decide, phi1624]; decide +kernel)
theorem phi813 : Nat.totient 813 = 540 := step (p := 3) (m := 271) (by decide +kernel) (by decide) phi271 (by decide +kernel)
theorem phi1626 : Nat.totient 1626 = 540 := step (p := 2) (m := 813) (by decide +kernel) (by decide) phi813 (by decide +kernel)
theorem cell813 : Covered 813 814 := singleton (i := 813) (by rw [show 2*813 = 1626 by decide, phi1626]; decide +kernel)
theorem grid812x814 : Covered 812 814 := pair cell812 cell813
theorem grid810x814 : Covered 810 814 := pair grid810x812 grid812x814
theorem phi1628 : Nat.totient 1628 = 720 := step (p := 2) (m := 814) (by decide +kernel) (by decide) phi814 (by decide +kernel)
theorem cell814 : Covered 814 815 := singleton (i := 814) (by rw [show 2*814 = 1628 by decide, phi1628]; decide +kernel)
theorem phi815 : Nat.totient 815 = 648 := step (p := 5) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi1630 : Nat.totient 1630 = 648 := step (p := 2) (m := 815) (by decide +kernel) (by decide) phi815 (by decide +kernel)
theorem cell815 : Covered 815 816 := singleton (i := 815) (by rw [show 2*815 = 1630 by decide, phi1630]; decide +kernel)
theorem grid814x816 : Covered 814 816 := pair cell814 cell815
theorem phi1632 : Nat.totient 1632 = 512 := step (p := 2) (m := 816) (by decide +kernel) (by decide) phi816 (by decide +kernel)
theorem cell816 : Covered 816 817 := singleton (i := 816) (by rw [show 2*816 = 1632 by decide, phi1632]; decide +kernel)
theorem phi817 : Nat.totient 817 = 756 := step (p := 19) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1634 : Nat.totient 1634 = 756 := step (p := 2) (m := 817) (by decide +kernel) (by decide) phi817 (by decide +kernel)
theorem cell817 : Covered 817 818 := singleton (i := 817) (by rw [show 2*817 = 1634 by decide, phi1634]; decide +kernel)
theorem phi1636 : Nat.totient 1636 = 816 := step (p := 2) (m := 818) (by decide +kernel) (by decide) phi818 (by decide +kernel)
theorem cell818 : Covered 818 819 := singleton (i := 818) (by rw [show 2*818 = 1636 by decide, phi1636]; decide +kernel)
theorem grid817x819 : Covered 817 819 := pair cell817 cell818
theorem grid816x819 : Covered 816 819 := pair cell816 grid817x819
theorem grid814x819 : Covered 814 819 := pair grid814x816 grid816x819
theorem grid810x819 : Covered 810 819 := pair grid810x814 grid814x819
theorem grid801x819 : Covered 801 819 := pair grid801x810 grid810x819
theorem phi819 : Nat.totient 819 = 432 := step (p := 3) (m := 273) (by decide +kernel) (by decide) phi273 (by decide +kernel)
theorem phi1638 : Nat.totient 1638 = 432 := step (p := 2) (m := 819) (by decide +kernel) (by decide) phi819 (by decide +kernel)
theorem cell819 : Covered 819 820 := singleton (i := 819) (by rw [show 2*819 = 1638 by decide, phi1638]; decide +kernel)
theorem phi1640 : Nat.totient 1640 = 640 := step (p := 2) (m := 820) (by decide +kernel) (by decide) phi820 (by decide +kernel)
theorem cell820 : Covered 820 821 := singleton (i := 820) (by rw [show 2*820 = 1640 by decide, phi1640]; decide +kernel)
theorem grid819x821 : Covered 819 821 := pair cell819 cell820
theorem phi821 : Nat.totient 821 = 820 := step (p := 821) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1642 : Nat.totient 1642 = 820 := step (p := 2) (m := 821) (by decide +kernel) (by decide) phi821 (by decide +kernel)
theorem cell821 : Covered 821 822 := singleton (i := 821) (by rw [show 2*821 = 1642 by decide, phi1642]; decide +kernel)
theorem phi1644 : Nat.totient 1644 = 544 := step (p := 2) (m := 822) (by decide +kernel) (by decide) phi822 (by decide +kernel)
theorem cell822 : Covered 822 823 := singleton (i := 822) (by rw [show 2*822 = 1644 by decide, phi1644]; decide +kernel)
theorem grid821x823 : Covered 821 823 := pair cell821 cell822
theorem grid819x823 : Covered 819 823 := pair grid819x821 grid821x823
theorem phi823 : Nat.totient 823 = 822 := step (p := 823) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1646 : Nat.totient 1646 = 822 := step (p := 2) (m := 823) (by decide +kernel) (by decide) phi823 (by decide +kernel)
theorem cell823 : Covered 823 824 := singleton (i := 823) (by rw [show 2*823 = 1646 by decide, phi1646]; decide +kernel)
theorem phi1648 : Nat.totient 1648 = 816 := step (p := 2) (m := 824) (by decide +kernel) (by decide) phi824 (by decide +kernel)
theorem cell824 : Covered 824 825 := singleton (i := 824) (by rw [show 2*824 = 1648 by decide, phi1648]; decide +kernel)
theorem grid823x825 : Covered 823 825 := pair cell823 cell824
theorem phi825 : Nat.totient 825 = 400 := step (p := 3) (m := 275) (by decide +kernel) (by decide) phi275 (by decide +kernel)
theorem phi1650 : Nat.totient 1650 = 400 := step (p := 2) (m := 825) (by decide +kernel) (by decide) phi825 (by decide +kernel)
theorem cell825 : Covered 825 826 := singleton (i := 825) (by rw [show 2*825 = 1650 by decide, phi1650]; decide +kernel)
theorem phi1652 : Nat.totient 1652 = 696 := step (p := 2) (m := 826) (by decide +kernel) (by decide) phi826 (by decide +kernel)
theorem cell826 : Covered 826 827 := singleton (i := 826) (by rw [show 2*826 = 1652 by decide, phi1652]; decide +kernel)
theorem phi827 : Nat.totient 827 = 826 := step (p := 827) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1654 : Nat.totient 1654 = 826 := step (p := 2) (m := 827) (by decide +kernel) (by decide) phi827 (by decide +kernel)
theorem cell827 : Covered 827 828 := singleton (i := 827) (by rw [show 2*827 = 1654 by decide, phi1654]; decide +kernel)
theorem grid826x828 : Covered 826 828 := pair cell826 cell827
theorem grid825x828 : Covered 825 828 := pair cell825 grid826x828
theorem grid823x828 : Covered 823 828 := pair grid823x825 grid825x828
theorem grid819x828 : Covered 819 828 := pair grid819x823 grid823x828
theorem phi1656 : Nat.totient 1656 = 528 := step (p := 2) (m := 828) (by decide +kernel) (by decide) phi828 (by decide +kernel)
theorem cell828 : Covered 828 829 := singleton (i := 828) (by rw [show 2*828 = 1656 by decide, phi1656]; decide +kernel)
theorem phi829 : Nat.totient 829 = 828 := step (p := 829) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1658 : Nat.totient 1658 = 828 := step (p := 2) (m := 829) (by decide +kernel) (by decide) phi829 (by decide +kernel)
theorem cell829 : Covered 829 830 := singleton (i := 829) (by rw [show 2*829 = 1658 by decide, phi1658]; decide +kernel)
theorem grid828x830 : Covered 828 830 := pair cell828 cell829
theorem phi1660 : Nat.totient 1660 = 656 := step (p := 2) (m := 830) (by decide +kernel) (by decide) phi830 (by decide +kernel)
theorem cell830 : Covered 830 831 := singleton (i := 830) (by rw [show 2*830 = 1660 by decide, phi1660]; decide +kernel)
theorem phi831 : Nat.totient 831 = 552 := step (p := 3) (m := 277) (by decide +kernel) (by decide) phi277 (by decide +kernel)
theorem phi1662 : Nat.totient 1662 = 552 := step (p := 2) (m := 831) (by decide +kernel) (by decide) phi831 (by decide +kernel)
theorem cell831 : Covered 831 832 := singleton (i := 831) (by rw [show 2*831 = 1662 by decide, phi1662]; decide +kernel)
theorem grid830x832 : Covered 830 832 := pair cell830 cell831
theorem grid828x832 : Covered 828 832 := pair grid828x830 grid830x832
theorem phi1664 : Nat.totient 1664 = 768 := step (p := 2) (m := 832) (by decide +kernel) (by decide) phi832 (by decide +kernel)
theorem cell832 : Covered 832 833 := singleton (i := 832) (by rw [show 2*832 = 1664 by decide, phi1664]; decide +kernel)
theorem phi833 : Nat.totient 833 = 672 := step (p := 7) (m := 119) (by decide +kernel) (by decide) phi119 (by decide +kernel)
theorem phi1666 : Nat.totient 1666 = 672 := step (p := 2) (m := 833) (by decide +kernel) (by decide) phi833 (by decide +kernel)
theorem cell833 : Covered 833 834 := singleton (i := 833) (by rw [show 2*833 = 1666 by decide, phi1666]; decide +kernel)
theorem grid832x834 : Covered 832 834 := pair cell832 cell833
theorem phi1668 : Nat.totient 1668 = 552 := step (p := 2) (m := 834) (by decide +kernel) (by decide) phi834 (by decide +kernel)
theorem cell834 : Covered 834 835 := singleton (i := 834) (by rw [show 2*834 = 1668 by decide, phi1668]; decide +kernel)
theorem phi835 : Nat.totient 835 = 664 := step (p := 5) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
theorem phi1670 : Nat.totient 1670 = 664 := step (p := 2) (m := 835) (by decide +kernel) (by decide) phi835 (by decide +kernel)
theorem cell835 : Covered 835 836 := singleton (i := 835) (by rw [show 2*835 = 1670 by decide, phi1670]; decide +kernel)
theorem phi1672 : Nat.totient 1672 = 720 := step (p := 2) (m := 836) (by decide +kernel) (by decide) phi836 (by decide +kernel)
theorem cell836 : Covered 836 837 := singleton (i := 836) (by rw [show 2*836 = 1672 by decide, phi1672]; decide +kernel)
theorem grid835x837 : Covered 835 837 := pair cell835 cell836
theorem grid834x837 : Covered 834 837 := pair cell834 grid835x837
theorem grid832x837 : Covered 832 837 := pair grid832x834 grid834x837
theorem grid828x837 : Covered 828 837 := pair grid828x832 grid832x837
theorem grid819x837 : Covered 819 837 := pair grid819x828 grid828x837
theorem grid801x837 : Covered 801 837 := pair grid801x819 grid819x837
theorem phi837 : Nat.totient 837 = 540 := step (p := 3) (m := 279) (by decide +kernel) (by decide) phi279 (by decide +kernel)
theorem phi1674 : Nat.totient 1674 = 540 := step (p := 2) (m := 837) (by decide +kernel) (by decide) phi837 (by decide +kernel)
theorem cell837 : Covered 837 838 := singleton (i := 837) (by rw [show 2*837 = 1674 by decide, phi1674]; decide +kernel)
theorem phi1676 : Nat.totient 1676 = 836 := step (p := 2) (m := 838) (by decide +kernel) (by decide) phi838 (by decide +kernel)
theorem cell838 : Covered 838 839 := singleton (i := 838) (by rw [show 2*838 = 1676 by decide, phi1676]; decide +kernel)
theorem grid837x839 : Covered 837 839 := pair cell837 cell838
theorem phi839 : Nat.totient 839 = 838 := step (p := 839) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1678 : Nat.totient 1678 = 838 := step (p := 2) (m := 839) (by decide +kernel) (by decide) phi839 (by decide +kernel)
theorem cell839 : Covered 839 840 := singleton (i := 839) (by rw [show 2*839 = 1678 by decide, phi1678]; decide +kernel)
theorem phi1680 : Nat.totient 1680 = 384 := step (p := 2) (m := 840) (by decide +kernel) (by decide) phi840 (by decide +kernel)
theorem cell840 : Covered 840 841 := singleton (i := 840) (by rw [show 2*840 = 1680 by decide, phi1680]; decide +kernel)
theorem grid839x841 : Covered 839 841 := pair cell839 cell840
theorem grid837x841 : Covered 837 841 := pair grid837x839 grid839x841
theorem phi841 : Nat.totient 841 = 812 := step (p := 29) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi1682 : Nat.totient 1682 = 812 := step (p := 2) (m := 841) (by decide +kernel) (by decide) phi841 (by decide +kernel)
theorem cell841 : Covered 841 842 := singleton (i := 841) (by rw [show 2*841 = 1682 by decide, phi1682]; decide +kernel)
theorem phi1684 : Nat.totient 1684 = 840 := step (p := 2) (m := 842) (by decide +kernel) (by decide) phi842 (by decide +kernel)
theorem cell842 : Covered 842 843 := singleton (i := 842) (by rw [show 2*842 = 1684 by decide, phi1684]; decide +kernel)
theorem grid841x843 : Covered 841 843 := pair cell841 cell842
theorem phi843 : Nat.totient 843 = 560 := step (p := 3) (m := 281) (by decide +kernel) (by decide) phi281 (by decide +kernel)
theorem phi1686 : Nat.totient 1686 = 560 := step (p := 2) (m := 843) (by decide +kernel) (by decide) phi843 (by decide +kernel)
theorem cell843 : Covered 843 844 := singleton (i := 843) (by rw [show 2*843 = 1686 by decide, phi1686]; decide +kernel)
theorem phi1688 : Nat.totient 1688 = 840 := step (p := 2) (m := 844) (by decide +kernel) (by decide) phi844 (by decide +kernel)
theorem cell844 : Covered 844 845 := singleton (i := 844) (by rw [show 2*844 = 1688 by decide, phi1688]; decide +kernel)
theorem phi845 : Nat.totient 845 = 624 := step (p := 5) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
theorem phi1690 : Nat.totient 1690 = 624 := step (p := 2) (m := 845) (by decide +kernel) (by decide) phi845 (by decide +kernel)
theorem cell845 : Covered 845 846 := singleton (i := 845) (by rw [show 2*845 = 1690 by decide, phi1690]; decide +kernel)
theorem grid844x846 : Covered 844 846 := pair cell844 cell845
theorem grid843x846 : Covered 843 846 := pair cell843 grid844x846
theorem grid841x846 : Covered 841 846 := pair grid841x843 grid843x846
theorem grid837x846 : Covered 837 846 := pair grid837x841 grid841x846
theorem phi1692 : Nat.totient 1692 = 552 := step (p := 2) (m := 846) (by decide +kernel) (by decide) phi846 (by decide +kernel)
theorem cell846 : Covered 846 847 := singleton (i := 846) (by rw [show 2*846 = 1692 by decide, phi1692]; decide +kernel)
theorem phi847 : Nat.totient 847 = 660 := step (p := 7) (m := 121) (by decide +kernel) (by decide) phi121 (by decide +kernel)
theorem phi1694 : Nat.totient 1694 = 660 := step (p := 2) (m := 847) (by decide +kernel) (by decide) phi847 (by decide +kernel)
theorem cell847 : Covered 847 848 := singleton (i := 847) (by rw [show 2*847 = 1694 by decide, phi1694]; decide +kernel)
theorem grid846x848 : Covered 846 848 := pair cell846 cell847
theorem phi1696 : Nat.totient 1696 = 832 := step (p := 2) (m := 848) (by decide +kernel) (by decide) phi848 (by decide +kernel)
theorem cell848 : Covered 848 849 := singleton (i := 848) (by rw [show 2*848 = 1696 by decide, phi1696]; decide +kernel)
theorem phi849 : Nat.totient 849 = 564 := step (p := 3) (m := 283) (by decide +kernel) (by decide) phi283 (by decide +kernel)
theorem phi1698 : Nat.totient 1698 = 564 := step (p := 2) (m := 849) (by decide +kernel) (by decide) phi849 (by decide +kernel)
theorem cell849 : Covered 849 850 := singleton (i := 849) (by rw [show 2*849 = 1698 by decide, phi1698]; decide +kernel)
theorem grid848x850 : Covered 848 850 := pair cell848 cell849
theorem grid846x850 : Covered 846 850 := pair grid846x848 grid848x850
theorem phi1700 : Nat.totient 1700 = 640 := step (p := 2) (m := 850) (by decide +kernel) (by decide) phi850 (by decide +kernel)
theorem cell850 : Covered 850 851 := singleton (i := 850) (by rw [show 2*850 = 1700 by decide, phi1700]; decide +kernel)
theorem phi851 : Nat.totient 851 = 792 := step (p := 23) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi1702 : Nat.totient 1702 = 792 := step (p := 2) (m := 851) (by decide +kernel) (by decide) phi851 (by decide +kernel)
theorem cell851 : Covered 851 852 := singleton (i := 851) (by rw [show 2*851 = 1702 by decide, phi1702]; decide +kernel)
theorem grid850x852 : Covered 850 852 := pair cell850 cell851
theorem phi1704 : Nat.totient 1704 = 560 := step (p := 2) (m := 852) (by decide +kernel) (by decide) phi852 (by decide +kernel)
theorem cell852 : Covered 852 853 := singleton (i := 852) (by rw [show 2*852 = 1704 by decide, phi1704]; decide +kernel)
theorem phi853 : Nat.totient 853 = 852 := step (p := 853) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1706 : Nat.totient 1706 = 852 := step (p := 2) (m := 853) (by decide +kernel) (by decide) phi853 (by decide +kernel)
theorem cell853 : Covered 853 854 := singleton (i := 853) (by rw [show 2*853 = 1706 by decide, phi1706]; decide +kernel)
theorem phi1708 : Nat.totient 1708 = 720 := step (p := 2) (m := 854) (by decide +kernel) (by decide) phi854 (by decide +kernel)
theorem cell854 : Covered 854 855 := singleton (i := 854) (by rw [show 2*854 = 1708 by decide, phi1708]; decide +kernel)
theorem grid853x855 : Covered 853 855 := pair cell853 cell854
theorem grid852x855 : Covered 852 855 := pair cell852 grid853x855
theorem grid850x855 : Covered 850 855 := pair grid850x852 grid852x855
theorem grid846x855 : Covered 846 855 := pair grid846x850 grid850x855
theorem grid837x855 : Covered 837 855 := pair grid837x846 grid846x855
theorem phi855 : Nat.totient 855 = 432 := step (p := 3) (m := 285) (by decide +kernel) (by decide) phi285 (by decide +kernel)
theorem phi1710 : Nat.totient 1710 = 432 := step (p := 2) (m := 855) (by decide +kernel) (by decide) phi855 (by decide +kernel)
theorem cell855 : Covered 855 856 := singleton (i := 855) (by rw [show 2*855 = 1710 by decide, phi1710]; decide +kernel)
theorem phi1712 : Nat.totient 1712 = 848 := step (p := 2) (m := 856) (by decide +kernel) (by decide) phi856 (by decide +kernel)
theorem cell856 : Covered 856 857 := singleton (i := 856) (by rw [show 2*856 = 1712 by decide, phi1712]; decide +kernel)
theorem grid855x857 : Covered 855 857 := pair cell855 cell856
theorem phi857 : Nat.totient 857 = 856 := step (p := 857) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1714 : Nat.totient 1714 = 856 := step (p := 2) (m := 857) (by decide +kernel) (by decide) phi857 (by decide +kernel)
theorem cell857 : Covered 857 858 := singleton (i := 857) (by rw [show 2*857 = 1714 by decide, phi1714]; decide +kernel)
theorem phi1716 : Nat.totient 1716 = 480 := step (p := 2) (m := 858) (by decide +kernel) (by decide) phi858 (by decide +kernel)
theorem cell858 : Covered 858 859 := singleton (i := 858) (by rw [show 2*858 = 1716 by decide, phi1716]; decide +kernel)
theorem grid857x859 : Covered 857 859 := pair cell857 cell858
theorem grid855x859 : Covered 855 859 := pair grid855x857 grid857x859
theorem phi859 : Nat.totient 859 = 858 := step (p := 859) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1718 : Nat.totient 1718 = 858 := step (p := 2) (m := 859) (by decide +kernel) (by decide) phi859 (by decide +kernel)
theorem cell859 : Covered 859 860 := singleton (i := 859) (by rw [show 2*859 = 1718 by decide, phi1718]; decide +kernel)
theorem phi1720 : Nat.totient 1720 = 672 := step (p := 2) (m := 860) (by decide +kernel) (by decide) phi860 (by decide +kernel)
theorem cell860 : Covered 860 861 := singleton (i := 860) (by rw [show 2*860 = 1720 by decide, phi1720]; decide +kernel)
theorem grid859x861 : Covered 859 861 := pair cell859 cell860
theorem phi861 : Nat.totient 861 = 480 := step (p := 3) (m := 287) (by decide +kernel) (by decide) phi287 (by decide +kernel)
theorem phi1722 : Nat.totient 1722 = 480 := step (p := 2) (m := 861) (by decide +kernel) (by decide) phi861 (by decide +kernel)
theorem cell861 : Covered 861 862 := singleton (i := 861) (by rw [show 2*861 = 1722 by decide, phi1722]; decide +kernel)
theorem phi1724 : Nat.totient 1724 = 860 := step (p := 2) (m := 862) (by decide +kernel) (by decide) phi862 (by decide +kernel)
theorem cell862 : Covered 862 863 := singleton (i := 862) (by rw [show 2*862 = 1724 by decide, phi1724]; decide +kernel)
theorem phi863 : Nat.totient 863 = 862 := step (p := 863) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1726 : Nat.totient 1726 = 862 := step (p := 2) (m := 863) (by decide +kernel) (by decide) phi863 (by decide +kernel)
theorem cell863 : Covered 863 864 := singleton (i := 863) (by rw [show 2*863 = 1726 by decide, phi1726]; decide +kernel)
theorem grid862x864 : Covered 862 864 := pair cell862 cell863
theorem grid861x864 : Covered 861 864 := pair cell861 grid862x864
theorem grid859x864 : Covered 859 864 := pair grid859x861 grid861x864
theorem grid855x864 : Covered 855 864 := pair grid855x859 grid859x864
theorem phi1728 : Nat.totient 1728 = 576 := step (p := 2) (m := 864) (by decide +kernel) (by decide) phi864 (by decide +kernel)
theorem cell864 : Covered 864 865 := singleton (i := 864) (by rw [show 2*864 = 1728 by decide, phi1728]; decide +kernel)
theorem phi865 : Nat.totient 865 = 688 := step (p := 5) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem phi1730 : Nat.totient 1730 = 688 := step (p := 2) (m := 865) (by decide +kernel) (by decide) phi865 (by decide +kernel)
theorem cell865 : Covered 865 866 := singleton (i := 865) (by rw [show 2*865 = 1730 by decide, phi1730]; decide +kernel)
theorem grid864x866 : Covered 864 866 := pair cell864 cell865
theorem phi1732 : Nat.totient 1732 = 864 := step (p := 2) (m := 866) (by decide +kernel) (by decide) phi866 (by decide +kernel)
theorem cell866 : Covered 866 867 := singleton (i := 866) (by rw [show 2*866 = 1732 by decide, phi1732]; decide +kernel)
theorem phi867 : Nat.totient 867 = 544 := step (p := 3) (m := 289) (by decide +kernel) (by decide) phi289 (by decide +kernel)
theorem phi1734 : Nat.totient 1734 = 544 := step (p := 2) (m := 867) (by decide +kernel) (by decide) phi867 (by decide +kernel)
theorem cell867 : Covered 867 868 := singleton (i := 867) (by rw [show 2*867 = 1734 by decide, phi1734]; decide +kernel)
theorem phi1736 : Nat.totient 1736 = 720 := step (p := 2) (m := 868) (by decide +kernel) (by decide) phi868 (by decide +kernel)
theorem cell868 : Covered 868 869 := singleton (i := 868) (by rw [show 2*868 = 1736 by decide, phi1736]; decide +kernel)
theorem grid867x869 : Covered 867 869 := pair cell867 cell868
theorem grid866x869 : Covered 866 869 := pair cell866 grid867x869
theorem grid864x869 : Covered 864 869 := pair grid864x866 grid866x869
theorem phi869 : Nat.totient 869 = 780 := step (p := 11) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi1738 : Nat.totient 1738 = 780 := step (p := 2) (m := 869) (by decide +kernel) (by decide) phi869 (by decide +kernel)
theorem cell869 : Covered 869 870 := singleton (i := 869) (by rw [show 2*869 = 1738 by decide, phi1738]; decide +kernel)
theorem phi1740 : Nat.totient 1740 = 448 := step (p := 2) (m := 870) (by decide +kernel) (by decide) phi870 (by decide +kernel)
theorem cell870 : Covered 870 871 := singleton (i := 870) (by rw [show 2*870 = 1740 by decide, phi1740]; decide +kernel)
theorem grid869x871 : Covered 869 871 := pair cell869 cell870
theorem phi871 : Nat.totient 871 = 792 := step (p := 13) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi1742 : Nat.totient 1742 = 792 := step (p := 2) (m := 871) (by decide +kernel) (by decide) phi871 (by decide +kernel)
theorem cell871 : Covered 871 872 := singleton (i := 871) (by rw [show 2*871 = 1742 by decide, phi1742]; decide +kernel)
theorem phi1744 : Nat.totient 1744 = 864 := step (p := 2) (m := 872) (by decide +kernel) (by decide) phi872 (by decide +kernel)
theorem cell872 : Covered 872 873 := singleton (i := 872) (by rw [show 2*872 = 1744 by decide, phi1744]; decide +kernel)
theorem phi873 : Nat.totient 873 = 576 := step (p := 3) (m := 291) (by decide +kernel) (by decide) phi291 (by decide +kernel)
theorem phi1746 : Nat.totient 1746 = 576 := step (p := 2) (m := 873) (by decide +kernel) (by decide) phi873 (by decide +kernel)
theorem cell873 : Covered 873 874 := singleton (i := 873) (by rw [show 2*873 = 1746 by decide, phi1746]; decide +kernel)
theorem grid872x874 : Covered 872 874 := pair cell872 cell873
theorem grid871x874 : Covered 871 874 := pair cell871 grid872x874
theorem grid869x874 : Covered 869 874 := pair grid869x871 grid871x874
theorem grid864x874 : Covered 864 874 := pair grid864x869 grid869x874
theorem grid855x874 : Covered 855 874 := pair grid855x864 grid864x874
theorem grid837x874 : Covered 837 874 := pair grid837x855 grid855x874
theorem grid801x874 : Covered 801 874 := pair grid801x837 grid837x874
theorem grid728x874 : Covered 728 874 := pair grid728x801 grid801x874
theorem grid583x874 : Covered 583 874 := pair grid583x728 grid728x874
theorem phi1748 : Nat.totient 1748 = 792 := step (p := 2) (m := 874) (by decide +kernel) (by decide) phi874 (by decide +kernel)
theorem cell874 : Covered 874 875 := singleton (i := 874) (by rw [show 2*874 = 1748 by decide, phi1748]; decide +kernel)
theorem phi875 : Nat.totient 875 = 600 := step (p := 5) (m := 175) (by decide +kernel) (by decide) phi175 (by decide +kernel)
theorem phi1750 : Nat.totient 1750 = 600 := step (p := 2) (m := 875) (by decide +kernel) (by decide) phi875 (by decide +kernel)
theorem cell875 : Covered 875 876 := singleton (i := 875) (by rw [show 2*875 = 1750 by decide, phi1750]; decide +kernel)
theorem grid874x876 : Covered 874 876 := pair cell874 cell875
theorem phi1752 : Nat.totient 1752 = 576 := step (p := 2) (m := 876) (by decide +kernel) (by decide) phi876 (by decide +kernel)
theorem cell876 : Covered 876 877 := singleton (i := 876) (by rw [show 2*876 = 1752 by decide, phi1752]; decide +kernel)
theorem phi877 : Nat.totient 877 = 876 := step (p := 877) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1754 : Nat.totient 1754 = 876 := step (p := 2) (m := 877) (by decide +kernel) (by decide) phi877 (by decide +kernel)
theorem cell877 : Covered 877 878 := singleton (i := 877) (by rw [show 2*877 = 1754 by decide, phi1754]; decide +kernel)
theorem grid876x878 : Covered 876 878 := pair cell876 cell877
theorem grid874x878 : Covered 874 878 := pair grid874x876 grid876x878
theorem phi1756 : Nat.totient 1756 = 876 := step (p := 2) (m := 878) (by decide +kernel) (by decide) phi878 (by decide +kernel)
theorem cell878 : Covered 878 879 := singleton (i := 878) (by rw [show 2*878 = 1756 by decide, phi1756]; decide +kernel)
theorem phi879 : Nat.totient 879 = 584 := step (p := 3) (m := 293) (by decide +kernel) (by decide) phi293 (by decide +kernel)
theorem phi1758 : Nat.totient 1758 = 584 := step (p := 2) (m := 879) (by decide +kernel) (by decide) phi879 (by decide +kernel)
theorem cell879 : Covered 879 880 := singleton (i := 879) (by rw [show 2*879 = 1758 by decide, phi1758]; decide +kernel)
theorem grid878x880 : Covered 878 880 := pair cell878 cell879
theorem phi1760 : Nat.totient 1760 = 640 := step (p := 2) (m := 880) (by decide +kernel) (by decide) phi880 (by decide +kernel)
theorem cell880 : Covered 880 881 := singleton (i := 880) (by rw [show 2*880 = 1760 by decide, phi1760]; decide +kernel)
theorem phi881 : Nat.totient 881 = 880 := step (p := 881) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1762 : Nat.totient 1762 = 880 := step (p := 2) (m := 881) (by decide +kernel) (by decide) phi881 (by decide +kernel)
theorem cell881 : Covered 881 882 := singleton (i := 881) (by rw [show 2*881 = 1762 by decide, phi1762]; decide +kernel)
theorem phi1764 : Nat.totient 1764 = 504 := step (p := 2) (m := 882) (by decide +kernel) (by decide) phi882 (by decide +kernel)
theorem cell882 : Covered 882 883 := singleton (i := 882) (by rw [show 2*882 = 1764 by decide, phi1764]; decide +kernel)
theorem grid881x883 : Covered 881 883 := pair cell881 cell882
theorem grid880x883 : Covered 880 883 := pair cell880 grid881x883
theorem grid878x883 : Covered 878 883 := pair grid878x880 grid880x883
theorem grid874x883 : Covered 874 883 := pair grid874x878 grid878x883
theorem phi883 : Nat.totient 883 = 882 := step (p := 883) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1766 : Nat.totient 1766 = 882 := step (p := 2) (m := 883) (by decide +kernel) (by decide) phi883 (by decide +kernel)
theorem cell883 : Covered 883 884 := singleton (i := 883) (by rw [show 2*883 = 1766 by decide, phi1766]; decide +kernel)
theorem phi1768 : Nat.totient 1768 = 768 := step (p := 2) (m := 884) (by decide +kernel) (by decide) phi884 (by decide +kernel)
theorem cell884 : Covered 884 885 := singleton (i := 884) (by rw [show 2*884 = 1768 by decide, phi1768]; decide +kernel)
theorem grid883x885 : Covered 883 885 := pair cell883 cell884
theorem phi885 : Nat.totient 885 = 464 := step (p := 3) (m := 295) (by decide +kernel) (by decide) phi295 (by decide +kernel)
theorem phi1770 : Nat.totient 1770 = 464 := step (p := 2) (m := 885) (by decide +kernel) (by decide) phi885 (by decide +kernel)
theorem cell885 : Covered 885 886 := singleton (i := 885) (by rw [show 2*885 = 1770 by decide, phi1770]; decide +kernel)
theorem phi1772 : Nat.totient 1772 = 884 := step (p := 2) (m := 886) (by decide +kernel) (by decide) phi886 (by decide +kernel)
theorem cell886 : Covered 886 887 := singleton (i := 886) (by rw [show 2*886 = 1772 by decide, phi1772]; decide +kernel)
theorem grid885x887 : Covered 885 887 := pair cell885 cell886
theorem grid883x887 : Covered 883 887 := pair grid883x885 grid885x887
theorem phi887 : Nat.totient 887 = 886 := step (p := 887) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1774 : Nat.totient 1774 = 886 := step (p := 2) (m := 887) (by decide +kernel) (by decide) phi887 (by decide +kernel)
theorem cell887 : Covered 887 888 := singleton (i := 887) (by rw [show 2*887 = 1774 by decide, phi1774]; decide +kernel)
theorem phi1776 : Nat.totient 1776 = 576 := step (p := 2) (m := 888) (by decide +kernel) (by decide) phi888 (by decide +kernel)
theorem cell888 : Covered 888 889 := singleton (i := 888) (by rw [show 2*888 = 1776 by decide, phi1776]; decide +kernel)
theorem grid887x889 : Covered 887 889 := pair cell887 cell888
theorem phi889 : Nat.totient 889 = 756 := step (p := 7) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi1778 : Nat.totient 1778 = 756 := step (p := 2) (m := 889) (by decide +kernel) (by decide) phi889 (by decide +kernel)
theorem cell889 : Covered 889 890 := singleton (i := 889) (by rw [show 2*889 = 1778 by decide, phi1778]; decide +kernel)
theorem phi1780 : Nat.totient 1780 = 704 := step (p := 2) (m := 890) (by decide +kernel) (by decide) phi890 (by decide +kernel)
theorem cell890 : Covered 890 891 := singleton (i := 890) (by rw [show 2*890 = 1780 by decide, phi1780]; decide +kernel)
theorem phi891 : Nat.totient 891 = 540 := step (p := 3) (m := 297) (by decide +kernel) (by decide) phi297 (by decide +kernel)
theorem phi1782 : Nat.totient 1782 = 540 := step (p := 2) (m := 891) (by decide +kernel) (by decide) phi891 (by decide +kernel)
theorem cell891 : Covered 891 892 := singleton (i := 891) (by rw [show 2*891 = 1782 by decide, phi1782]; decide +kernel)
theorem grid890x892 : Covered 890 892 := pair cell890 cell891
theorem grid889x892 : Covered 889 892 := pair cell889 grid890x892
theorem grid887x892 : Covered 887 892 := pair grid887x889 grid889x892
theorem grid883x892 : Covered 883 892 := pair grid883x887 grid887x892
theorem grid874x892 : Covered 874 892 := pair grid874x883 grid883x892
theorem phi1784 : Nat.totient 1784 = 888 := step (p := 2) (m := 892) (by decide +kernel) (by decide) phi892 (by decide +kernel)
theorem cell892 : Covered 892 893 := singleton (i := 892) (by rw [show 2*892 = 1784 by decide, phi1784]; decide +kernel)
theorem phi893 : Nat.totient 893 = 828 := step (p := 19) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi1786 : Nat.totient 1786 = 828 := step (p := 2) (m := 893) (by decide +kernel) (by decide) phi893 (by decide +kernel)
theorem cell893 : Covered 893 894 := singleton (i := 893) (by rw [show 2*893 = 1786 by decide, phi1786]; decide +kernel)
theorem grid892x894 : Covered 892 894 := pair cell892 cell893
theorem phi1788 : Nat.totient 1788 = 592 := step (p := 2) (m := 894) (by decide +kernel) (by decide) phi894 (by decide +kernel)
theorem cell894 : Covered 894 895 := singleton (i := 894) (by rw [show 2*894 = 1788 by decide, phi1788]; decide +kernel)
theorem phi895 : Nat.totient 895 = 712 := step (p := 5) (m := 179) (by decide +kernel) (by decide) phi179 (by decide +kernel)
theorem phi1790 : Nat.totient 1790 = 712 := step (p := 2) (m := 895) (by decide +kernel) (by decide) phi895 (by decide +kernel)
theorem cell895 : Covered 895 896 := singleton (i := 895) (by rw [show 2*895 = 1790 by decide, phi1790]; decide +kernel)
theorem grid894x896 : Covered 894 896 := pair cell894 cell895
theorem grid892x896 : Covered 892 896 := pair grid892x894 grid894x896
theorem phi1792 : Nat.totient 1792 = 768 := step (p := 2) (m := 896) (by decide +kernel) (by decide) phi896 (by decide +kernel)
theorem cell896 : Covered 896 897 := singleton (i := 896) (by rw [show 2*896 = 1792 by decide, phi1792]; decide +kernel)
theorem phi897 : Nat.totient 897 = 528 := step (p := 3) (m := 299) (by decide +kernel) (by decide) phi299 (by decide +kernel)
theorem phi1794 : Nat.totient 1794 = 528 := step (p := 2) (m := 897) (by decide +kernel) (by decide) phi897 (by decide +kernel)
theorem cell897 : Covered 897 898 := singleton (i := 897) (by rw [show 2*897 = 1794 by decide, phi1794]; decide +kernel)
theorem grid896x898 : Covered 896 898 := pair cell896 cell897
theorem phi1796 : Nat.totient 1796 = 896 := step (p := 2) (m := 898) (by decide +kernel) (by decide) phi898 (by decide +kernel)
theorem cell898 : Covered 898 899 := singleton (i := 898) (by rw [show 2*898 = 1796 by decide, phi1796]; decide +kernel)
theorem phi899 : Nat.totient 899 = 840 := step (p := 29) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi1798 : Nat.totient 1798 = 840 := step (p := 2) (m := 899) (by decide +kernel) (by decide) phi899 (by decide +kernel)
theorem cell899 : Covered 899 900 := singleton (i := 899) (by rw [show 2*899 = 1798 by decide, phi1798]; decide +kernel)
theorem phi1800 : Nat.totient 1800 = 480 := step (p := 2) (m := 900) (by decide +kernel) (by decide) phi900 (by decide +kernel)
theorem cell900 : Covered 900 901 := singleton (i := 900) (by rw [show 2*900 = 1800 by decide, phi1800]; decide +kernel)
theorem grid899x901 : Covered 899 901 := pair cell899 cell900
theorem grid898x901 : Covered 898 901 := pair cell898 grid899x901
theorem grid896x901 : Covered 896 901 := pair grid896x898 grid898x901
theorem grid892x901 : Covered 892 901 := pair grid892x896 grid896x901
theorem phi901 : Nat.totient 901 = 832 := step (p := 17) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi1802 : Nat.totient 1802 = 832 := step (p := 2) (m := 901) (by decide +kernel) (by decide) phi901 (by decide +kernel)
theorem cell901 : Covered 901 902 := singleton (i := 901) (by rw [show 2*901 = 1802 by decide, phi1802]; decide +kernel)
theorem phi1804 : Nat.totient 1804 = 800 := step (p := 2) (m := 902) (by decide +kernel) (by decide) phi902 (by decide +kernel)
theorem cell902 : Covered 902 903 := singleton (i := 902) (by rw [show 2*902 = 1804 by decide, phi1804]; decide +kernel)
theorem grid901x903 : Covered 901 903 := pair cell901 cell902
theorem phi903 : Nat.totient 903 = 504 := step (p := 3) (m := 301) (by decide +kernel) (by decide) phi301 (by decide +kernel)
theorem phi1806 : Nat.totient 1806 = 504 := step (p := 2) (m := 903) (by decide +kernel) (by decide) phi903 (by decide +kernel)
theorem cell903 : Covered 903 904 := singleton (i := 903) (by rw [show 2*903 = 1806 by decide, phi1806]; decide +kernel)
theorem phi1808 : Nat.totient 1808 = 896 := step (p := 2) (m := 904) (by decide +kernel) (by decide) phi904 (by decide +kernel)
theorem cell904 : Covered 904 905 := singleton (i := 904) (by rw [show 2*904 = 1808 by decide, phi1808]; decide +kernel)
theorem grid903x905 : Covered 903 905 := pair cell903 cell904
theorem grid901x905 : Covered 901 905 := pair grid901x903 grid903x905
theorem phi905 : Nat.totient 905 = 720 := step (p := 5) (m := 181) (by decide +kernel) (by decide) phi181 (by decide +kernel)
theorem phi1810 : Nat.totient 1810 = 720 := step (p := 2) (m := 905) (by decide +kernel) (by decide) phi905 (by decide +kernel)
theorem cell905 : Covered 905 906 := singleton (i := 905) (by rw [show 2*905 = 1810 by decide, phi1810]; decide +kernel)
theorem phi1812 : Nat.totient 1812 = 600 := step (p := 2) (m := 906) (by decide +kernel) (by decide) phi906 (by decide +kernel)
theorem cell906 : Covered 906 907 := singleton (i := 906) (by rw [show 2*906 = 1812 by decide, phi1812]; decide +kernel)
theorem grid905x907 : Covered 905 907 := pair cell905 cell906
theorem phi907 : Nat.totient 907 = 906 := step (p := 907) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1814 : Nat.totient 1814 = 906 := step (p := 2) (m := 907) (by decide +kernel) (by decide) phi907 (by decide +kernel)
theorem cell907 : Covered 907 908 := singleton (i := 907) (by rw [show 2*907 = 1814 by decide, phi1814]; decide +kernel)
theorem phi1816 : Nat.totient 1816 = 904 := step (p := 2) (m := 908) (by decide +kernel) (by decide) phi908 (by decide +kernel)
theorem cell908 : Covered 908 909 := singleton (i := 908) (by rw [show 2*908 = 1816 by decide, phi1816]; decide +kernel)
theorem phi909 : Nat.totient 909 = 600 := step (p := 3) (m := 303) (by decide +kernel) (by decide) phi303 (by decide +kernel)
theorem phi1818 : Nat.totient 1818 = 600 := step (p := 2) (m := 909) (by decide +kernel) (by decide) phi909 (by decide +kernel)
theorem cell909 : Covered 909 910 := singleton (i := 909) (by rw [show 2*909 = 1818 by decide, phi1818]; decide +kernel)
theorem grid908x910 : Covered 908 910 := pair cell908 cell909
theorem grid907x910 : Covered 907 910 := pair cell907 grid908x910
theorem grid905x910 : Covered 905 910 := pair grid905x907 grid907x910
theorem grid901x910 : Covered 901 910 := pair grid901x905 grid905x910
theorem grid892x910 : Covered 892 910 := pair grid892x901 grid901x910
theorem grid874x910 : Covered 874 910 := pair grid874x892 grid892x910
theorem phi1820 : Nat.totient 1820 = 576 := step (p := 2) (m := 910) (by decide +kernel) (by decide) phi910 (by decide +kernel)
theorem cell910 : Covered 910 911 := singleton (i := 910) (by rw [show 2*910 = 1820 by decide, phi1820]; decide +kernel)
theorem phi911 : Nat.totient 911 = 910 := step (p := 911) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1822 : Nat.totient 1822 = 910 := step (p := 2) (m := 911) (by decide +kernel) (by decide) phi911 (by decide +kernel)
theorem cell911 : Covered 911 912 := singleton (i := 911) (by rw [show 2*911 = 1822 by decide, phi1822]; decide +kernel)
theorem grid910x912 : Covered 910 912 := pair cell910 cell911
theorem phi1824 : Nat.totient 1824 = 576 := step (p := 2) (m := 912) (by decide +kernel) (by decide) phi912 (by decide +kernel)
theorem cell912 : Covered 912 913 := singleton (i := 912) (by rw [show 2*912 = 1824 by decide, phi1824]; decide +kernel)
theorem phi913 : Nat.totient 913 = 820 := step (p := 11) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi1826 : Nat.totient 1826 = 820 := step (p := 2) (m := 913) (by decide +kernel) (by decide) phi913 (by decide +kernel)
theorem cell913 : Covered 913 914 := singleton (i := 913) (by rw [show 2*913 = 1826 by decide, phi1826]; decide +kernel)
theorem grid912x914 : Covered 912 914 := pair cell912 cell913
theorem grid910x914 : Covered 910 914 := pair grid910x912 grid912x914
theorem phi1828 : Nat.totient 1828 = 912 := step (p := 2) (m := 914) (by decide +kernel) (by decide) phi914 (by decide +kernel)
theorem cell914 : Covered 914 915 := singleton (i := 914) (by rw [show 2*914 = 1828 by decide, phi1828]; decide +kernel)
theorem phi915 : Nat.totient 915 = 480 := step (p := 3) (m := 305) (by decide +kernel) (by decide) phi305 (by decide +kernel)
theorem phi1830 : Nat.totient 1830 = 480 := step (p := 2) (m := 915) (by decide +kernel) (by decide) phi915 (by decide +kernel)
theorem cell915 : Covered 915 916 := singleton (i := 915) (by rw [show 2*915 = 1830 by decide, phi1830]; decide +kernel)
theorem grid914x916 : Covered 914 916 := pair cell914 cell915
theorem phi1832 : Nat.totient 1832 = 912 := step (p := 2) (m := 916) (by decide +kernel) (by decide) phi916 (by decide +kernel)
theorem cell916 : Covered 916 917 := singleton (i := 916) (by rw [show 2*916 = 1832 by decide, phi1832]; decide +kernel)
theorem phi917 : Nat.totient 917 = 780 := step (p := 7) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem phi1834 : Nat.totient 1834 = 780 := step (p := 2) (m := 917) (by decide +kernel) (by decide) phi917 (by decide +kernel)
theorem cell917 : Covered 917 918 := singleton (i := 917) (by rw [show 2*917 = 1834 by decide, phi1834]; decide +kernel)
theorem phi1836 : Nat.totient 1836 = 576 := step (p := 2) (m := 918) (by decide +kernel) (by decide) phi918 (by decide +kernel)
theorem cell918 : Covered 918 919 := singleton (i := 918) (by rw [show 2*918 = 1836 by decide, phi1836]; decide +kernel)
theorem grid917x919 : Covered 917 919 := pair cell917 cell918
theorem grid916x919 : Covered 916 919 := pair cell916 grid917x919
theorem grid914x919 : Covered 914 919 := pair grid914x916 grid916x919
theorem grid910x919 : Covered 910 919 := pair grid910x914 grid914x919
theorem phi919 : Nat.totient 919 = 918 := step (p := 919) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1838 : Nat.totient 1838 = 918 := step (p := 2) (m := 919) (by decide +kernel) (by decide) phi919 (by decide +kernel)
theorem cell919 : Covered 919 920 := singleton (i := 919) (by rw [show 2*919 = 1838 by decide, phi1838]; decide +kernel)
theorem phi1840 : Nat.totient 1840 = 704 := step (p := 2) (m := 920) (by decide +kernel) (by decide) phi920 (by decide +kernel)
theorem cell920 : Covered 920 921 := singleton (i := 920) (by rw [show 2*920 = 1840 by decide, phi1840]; decide +kernel)
theorem grid919x921 : Covered 919 921 := pair cell919 cell920
theorem phi921 : Nat.totient 921 = 612 := step (p := 3) (m := 307) (by decide +kernel) (by decide) phi307 (by decide +kernel)
theorem phi1842 : Nat.totient 1842 = 612 := step (p := 2) (m := 921) (by decide +kernel) (by decide) phi921 (by decide +kernel)
theorem cell921 : Covered 921 922 := singleton (i := 921) (by rw [show 2*921 = 1842 by decide, phi1842]; decide +kernel)
theorem phi1844 : Nat.totient 1844 = 920 := step (p := 2) (m := 922) (by decide +kernel) (by decide) phi922 (by decide +kernel)
theorem cell922 : Covered 922 923 := singleton (i := 922) (by rw [show 2*922 = 1844 by decide, phi1844]; decide +kernel)
theorem grid921x923 : Covered 921 923 := pair cell921 cell922
theorem grid919x923 : Covered 919 923 := pair grid919x921 grid921x923
theorem phi923 : Nat.totient 923 = 840 := step (p := 13) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi1846 : Nat.totient 1846 = 840 := step (p := 2) (m := 923) (by decide +kernel) (by decide) phi923 (by decide +kernel)
theorem cell923 : Covered 923 924 := singleton (i := 923) (by rw [show 2*923 = 1846 by decide, phi1846]; decide +kernel)
theorem phi1848 : Nat.totient 1848 = 480 := step (p := 2) (m := 924) (by decide +kernel) (by decide) phi924 (by decide +kernel)
theorem cell924 : Covered 924 925 := singleton (i := 924) (by rw [show 2*924 = 1848 by decide, phi1848]; decide +kernel)
theorem grid923x925 : Covered 923 925 := pair cell923 cell924
theorem phi925 : Nat.totient 925 = 720 := step (p := 5) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem phi1850 : Nat.totient 1850 = 720 := step (p := 2) (m := 925) (by decide +kernel) (by decide) phi925 (by decide +kernel)
theorem cell925 : Covered 925 926 := singleton (i := 925) (by rw [show 2*925 = 1850 by decide, phi1850]; decide +kernel)
theorem phi1852 : Nat.totient 1852 = 924 := step (p := 2) (m := 926) (by decide +kernel) (by decide) phi926 (by decide +kernel)
theorem cell926 : Covered 926 927 := singleton (i := 926) (by rw [show 2*926 = 1852 by decide, phi1852]; decide +kernel)
theorem phi927 : Nat.totient 927 = 612 := step (p := 3) (m := 309) (by decide +kernel) (by decide) phi309 (by decide +kernel)
theorem phi1854 : Nat.totient 1854 = 612 := step (p := 2) (m := 927) (by decide +kernel) (by decide) phi927 (by decide +kernel)
theorem cell927 : Covered 927 928 := singleton (i := 927) (by rw [show 2*927 = 1854 by decide, phi1854]; decide +kernel)
theorem grid926x928 : Covered 926 928 := pair cell926 cell927
theorem grid925x928 : Covered 925 928 := pair cell925 grid926x928
theorem grid923x928 : Covered 923 928 := pair grid923x925 grid925x928
theorem grid919x928 : Covered 919 928 := pair grid919x923 grid923x928
theorem grid910x928 : Covered 910 928 := pair grid910x919 grid919x928
theorem phi1856 : Nat.totient 1856 = 896 := step (p := 2) (m := 928) (by decide +kernel) (by decide) phi928 (by decide +kernel)
theorem cell928 : Covered 928 929 := singleton (i := 928) (by rw [show 2*928 = 1856 by decide, phi1856]; decide +kernel)
theorem phi929 : Nat.totient 929 = 928 := step (p := 929) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1858 : Nat.totient 1858 = 928 := step (p := 2) (m := 929) (by decide +kernel) (by decide) phi929 (by decide +kernel)
theorem cell929 : Covered 929 930 := singleton (i := 929) (by rw [show 2*929 = 1858 by decide, phi1858]; decide +kernel)
theorem grid928x930 : Covered 928 930 := pair cell928 cell929
theorem phi1860 : Nat.totient 1860 = 480 := step (p := 2) (m := 930) (by decide +kernel) (by decide) phi930 (by decide +kernel)
theorem cell930 : Covered 930 931 := singleton (i := 930) (by rw [show 2*930 = 1860 by decide, phi1860]; decide +kernel)
theorem phi931 : Nat.totient 931 = 756 := step (p := 7) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi1862 : Nat.totient 1862 = 756 := step (p := 2) (m := 931) (by decide +kernel) (by decide) phi931 (by decide +kernel)
theorem cell931 : Covered 931 932 := singleton (i := 931) (by rw [show 2*931 = 1862 by decide, phi1862]; decide +kernel)
theorem grid930x932 : Covered 930 932 := pair cell930 cell931
theorem grid928x932 : Covered 928 932 := pair grid928x930 grid930x932
theorem phi1864 : Nat.totient 1864 = 928 := step (p := 2) (m := 932) (by decide +kernel) (by decide) phi932 (by decide +kernel)
theorem cell932 : Covered 932 933 := singleton (i := 932) (by rw [show 2*932 = 1864 by decide, phi1864]; decide +kernel)
theorem phi933 : Nat.totient 933 = 620 := step (p := 3) (m := 311) (by decide +kernel) (by decide) phi311 (by decide +kernel)
theorem phi1866 : Nat.totient 1866 = 620 := step (p := 2) (m := 933) (by decide +kernel) (by decide) phi933 (by decide +kernel)
theorem cell933 : Covered 933 934 := singleton (i := 933) (by rw [show 2*933 = 1866 by decide, phi1866]; decide +kernel)
theorem grid932x934 : Covered 932 934 := pair cell932 cell933
theorem phi1868 : Nat.totient 1868 = 932 := step (p := 2) (m := 934) (by decide +kernel) (by decide) phi934 (by decide +kernel)
theorem cell934 : Covered 934 935 := singleton (i := 934) (by rw [show 2*934 = 1868 by decide, phi1868]; decide +kernel)
theorem phi935 : Nat.totient 935 = 640 := step (p := 5) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
theorem phi1870 : Nat.totient 1870 = 640 := step (p := 2) (m := 935) (by decide +kernel) (by decide) phi935 (by decide +kernel)
theorem cell935 : Covered 935 936 := singleton (i := 935) (by rw [show 2*935 = 1870 by decide, phi1870]; decide +kernel)
theorem phi1872 : Nat.totient 1872 = 576 := step (p := 2) (m := 936) (by decide +kernel) (by decide) phi936 (by decide +kernel)
theorem cell936 : Covered 936 937 := singleton (i := 936) (by rw [show 2*936 = 1872 by decide, phi1872]; decide +kernel)
theorem grid935x937 : Covered 935 937 := pair cell935 cell936
theorem grid934x937 : Covered 934 937 := pair cell934 grid935x937
theorem grid932x937 : Covered 932 937 := pair grid932x934 grid934x937
theorem grid928x937 : Covered 928 937 := pair grid928x932 grid932x937
theorem phi937 : Nat.totient 937 = 936 := step (p := 937) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1874 : Nat.totient 1874 = 936 := step (p := 2) (m := 937) (by decide +kernel) (by decide) phi937 (by decide +kernel)
theorem cell937 : Covered 937 938 := singleton (i := 937) (by rw [show 2*937 = 1874 by decide, phi1874]; decide +kernel)
theorem phi1876 : Nat.totient 1876 = 792 := step (p := 2) (m := 938) (by decide +kernel) (by decide) phi938 (by decide +kernel)
theorem cell938 : Covered 938 939 := singleton (i := 938) (by rw [show 2*938 = 1876 by decide, phi1876]; decide +kernel)
theorem grid937x939 : Covered 937 939 := pair cell937 cell938
theorem phi939 : Nat.totient 939 = 624 := step (p := 3) (m := 313) (by decide +kernel) (by decide) phi313 (by decide +kernel)
theorem phi1878 : Nat.totient 1878 = 624 := step (p := 2) (m := 939) (by decide +kernel) (by decide) phi939 (by decide +kernel)
theorem cell939 : Covered 939 940 := singleton (i := 939) (by rw [show 2*939 = 1878 by decide, phi1878]; decide +kernel)
theorem phi1880 : Nat.totient 1880 = 736 := step (p := 2) (m := 940) (by decide +kernel) (by decide) phi940 (by decide +kernel)
theorem cell940 : Covered 940 941 := singleton (i := 940) (by rw [show 2*940 = 1880 by decide, phi1880]; decide +kernel)
theorem phi941 : Nat.totient 941 = 940 := step (p := 941) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1882 : Nat.totient 1882 = 940 := step (p := 2) (m := 941) (by decide +kernel) (by decide) phi941 (by decide +kernel)
theorem cell941 : Covered 941 942 := singleton (i := 941) (by rw [show 2*941 = 1882 by decide, phi1882]; decide +kernel)
theorem grid940x942 : Covered 940 942 := pair cell940 cell941
theorem grid939x942 : Covered 939 942 := pair cell939 grid940x942
theorem grid937x942 : Covered 937 942 := pair grid937x939 grid939x942
theorem phi1884 : Nat.totient 1884 = 624 := step (p := 2) (m := 942) (by decide +kernel) (by decide) phi942 (by decide +kernel)
theorem cell942 : Covered 942 943 := singleton (i := 942) (by rw [show 2*942 = 1884 by decide, phi1884]; decide +kernel)
theorem phi943 : Nat.totient 943 = 880 := step (p := 23) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi1886 : Nat.totient 1886 = 880 := step (p := 2) (m := 943) (by decide +kernel) (by decide) phi943 (by decide +kernel)
theorem cell943 : Covered 943 944 := singleton (i := 943) (by rw [show 2*943 = 1886 by decide, phi1886]; decide +kernel)
theorem grid942x944 : Covered 942 944 := pair cell942 cell943
theorem phi1888 : Nat.totient 1888 = 928 := step (p := 2) (m := 944) (by decide +kernel) (by decide) phi944 (by decide +kernel)
theorem cell944 : Covered 944 945 := singleton (i := 944) (by rw [show 2*944 = 1888 by decide, phi1888]; decide +kernel)
theorem phi945 : Nat.totient 945 = 432 := step (p := 3) (m := 315) (by decide +kernel) (by decide) phi315 (by decide +kernel)
theorem phi1890 : Nat.totient 1890 = 432 := step (p := 2) (m := 945) (by decide +kernel) (by decide) phi945 (by decide +kernel)
theorem cell945 : Covered 945 946 := singleton (i := 945) (by rw [show 2*945 = 1890 by decide, phi1890]; decide +kernel)
theorem phi1892 : Nat.totient 1892 = 840 := step (p := 2) (m := 946) (by decide +kernel) (by decide) phi946 (by decide +kernel)
theorem cell946 : Covered 946 947 := singleton (i := 946) (by rw [show 2*946 = 1892 by decide, phi1892]; decide +kernel)
theorem grid945x947 : Covered 945 947 := pair cell945 cell946
theorem grid944x947 : Covered 944 947 := pair cell944 grid945x947
theorem grid942x947 : Covered 942 947 := pair grid942x944 grid944x947
theorem grid937x947 : Covered 937 947 := pair grid937x942 grid942x947
theorem grid928x947 : Covered 928 947 := pair grid928x937 grid937x947
theorem grid910x947 : Covered 910 947 := pair grid910x928 grid928x947
theorem grid874x947 : Covered 874 947 := pair grid874x910 grid910x947
theorem phi947 : Nat.totient 947 = 946 := step (p := 947) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1894 : Nat.totient 1894 = 946 := step (p := 2) (m := 947) (by decide +kernel) (by decide) phi947 (by decide +kernel)
theorem cell947 : Covered 947 948 := singleton (i := 947) (by rw [show 2*947 = 1894 by decide, phi1894]; decide +kernel)
theorem phi1896 : Nat.totient 1896 = 624 := step (p := 2) (m := 948) (by decide +kernel) (by decide) phi948 (by decide +kernel)
theorem cell948 : Covered 948 949 := singleton (i := 948) (by rw [show 2*948 = 1896 by decide, phi1896]; decide +kernel)
theorem grid947x949 : Covered 947 949 := pair cell947 cell948
theorem phi949 : Nat.totient 949 = 864 := step (p := 13) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi1898 : Nat.totient 1898 = 864 := step (p := 2) (m := 949) (by decide +kernel) (by decide) phi949 (by decide +kernel)
theorem cell949 : Covered 949 950 := singleton (i := 949) (by rw [show 2*949 = 1898 by decide, phi1898]; decide +kernel)
theorem phi1900 : Nat.totient 1900 = 720 := step (p := 2) (m := 950) (by decide +kernel) (by decide) phi950 (by decide +kernel)
theorem cell950 : Covered 950 951 := singleton (i := 950) (by rw [show 2*950 = 1900 by decide, phi1900]; decide +kernel)
theorem grid949x951 : Covered 949 951 := pair cell949 cell950
theorem grid947x951 : Covered 947 951 := pair grid947x949 grid949x951
theorem phi951 : Nat.totient 951 = 632 := step (p := 3) (m := 317) (by decide +kernel) (by decide) phi317 (by decide +kernel)
theorem phi1902 : Nat.totient 1902 = 632 := step (p := 2) (m := 951) (by decide +kernel) (by decide) phi951 (by decide +kernel)
theorem cell951 : Covered 951 952 := singleton (i := 951) (by rw [show 2*951 = 1902 by decide, phi1902]; decide +kernel)
theorem phi1904 : Nat.totient 1904 = 768 := step (p := 2) (m := 952) (by decide +kernel) (by decide) phi952 (by decide +kernel)
theorem cell952 : Covered 952 953 := singleton (i := 952) (by rw [show 2*952 = 1904 by decide, phi1904]; decide +kernel)
theorem grid951x953 : Covered 951 953 := pair cell951 cell952
theorem phi953 : Nat.totient 953 = 952 := step (p := 953) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1906 : Nat.totient 1906 = 952 := step (p := 2) (m := 953) (by decide +kernel) (by decide) phi953 (by decide +kernel)
theorem cell953 : Covered 953 954 := singleton (i := 953) (by rw [show 2*953 = 1906 by decide, phi1906]; decide +kernel)
theorem phi1908 : Nat.totient 1908 = 624 := step (p := 2) (m := 954) (by decide +kernel) (by decide) phi954 (by decide +kernel)
theorem cell954 : Covered 954 955 := singleton (i := 954) (by rw [show 2*954 = 1908 by decide, phi1908]; decide +kernel)
theorem phi955 : Nat.totient 955 = 760 := step (p := 5) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem phi1910 : Nat.totient 1910 = 760 := step (p := 2) (m := 955) (by decide +kernel) (by decide) phi955 (by decide +kernel)
theorem cell955 : Covered 955 956 := singleton (i := 955) (by rw [show 2*955 = 1910 by decide, phi1910]; decide +kernel)
theorem grid954x956 : Covered 954 956 := pair cell954 cell955
theorem grid953x956 : Covered 953 956 := pair cell953 grid954x956
theorem grid951x956 : Covered 951 956 := pair grid951x953 grid953x956
theorem grid947x956 : Covered 947 956 := pair grid947x951 grid951x956
theorem phi1912 : Nat.totient 1912 = 952 := step (p := 2) (m := 956) (by decide +kernel) (by decide) phi956 (by decide +kernel)
theorem cell956 : Covered 956 957 := singleton (i := 956) (by rw [show 2*956 = 1912 by decide, phi1912]; decide +kernel)
theorem phi957 : Nat.totient 957 = 560 := step (p := 3) (m := 319) (by decide +kernel) (by decide) phi319 (by decide +kernel)
theorem phi1914 : Nat.totient 1914 = 560 := step (p := 2) (m := 957) (by decide +kernel) (by decide) phi957 (by decide +kernel)
theorem cell957 : Covered 957 958 := singleton (i := 957) (by rw [show 2*957 = 1914 by decide, phi1914]; decide +kernel)
theorem grid956x958 : Covered 956 958 := pair cell956 cell957
theorem phi1916 : Nat.totient 1916 = 956 := step (p := 2) (m := 958) (by decide +kernel) (by decide) phi958 (by decide +kernel)
theorem cell958 : Covered 958 959 := singleton (i := 958) (by rw [show 2*958 = 1916 by decide, phi1916]; decide +kernel)
theorem phi959 : Nat.totient 959 = 816 := step (p := 7) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi1918 : Nat.totient 1918 = 816 := step (p := 2) (m := 959) (by decide +kernel) (by decide) phi959 (by decide +kernel)
theorem cell959 : Covered 959 960 := singleton (i := 959) (by rw [show 2*959 = 1918 by decide, phi1918]; decide +kernel)
theorem grid958x960 : Covered 958 960 := pair cell958 cell959
theorem grid956x960 : Covered 956 960 := pair grid956x958 grid958x960
theorem phi1920 : Nat.totient 1920 = 512 := step (p := 2) (m := 960) (by decide +kernel) (by decide) phi960 (by decide +kernel)
theorem cell960 : Covered 960 961 := singleton (i := 960) (by rw [show 2*960 = 1920 by decide, phi1920]; decide +kernel)
theorem phi961 : Nat.totient 961 = 930 := step (p := 31) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi1922 : Nat.totient 1922 = 930 := step (p := 2) (m := 961) (by decide +kernel) (by decide) phi961 (by decide +kernel)
theorem cell961 : Covered 961 962 := singleton (i := 961) (by rw [show 2*961 = 1922 by decide, phi1922]; decide +kernel)
theorem grid960x962 : Covered 960 962 := pair cell960 cell961
theorem phi1924 : Nat.totient 1924 = 864 := step (p := 2) (m := 962) (by decide +kernel) (by decide) phi962 (by decide +kernel)
theorem cell962 : Covered 962 963 := singleton (i := 962) (by rw [show 2*962 = 1924 by decide, phi1924]; decide +kernel)
theorem phi963 : Nat.totient 963 = 636 := step (p := 3) (m := 321) (by decide +kernel) (by decide) phi321 (by decide +kernel)
theorem phi1926 : Nat.totient 1926 = 636 := step (p := 2) (m := 963) (by decide +kernel) (by decide) phi963 (by decide +kernel)
theorem cell963 : Covered 963 964 := singleton (i := 963) (by rw [show 2*963 = 1926 by decide, phi1926]; decide +kernel)
theorem phi1928 : Nat.totient 1928 = 960 := step (p := 2) (m := 964) (by decide +kernel) (by decide) phi964 (by decide +kernel)
theorem cell964 : Covered 964 965 := singleton (i := 964) (by rw [show 2*964 = 1928 by decide, phi1928]; decide +kernel)
theorem grid963x965 : Covered 963 965 := pair cell963 cell964
theorem grid962x965 : Covered 962 965 := pair cell962 grid963x965
theorem grid960x965 : Covered 960 965 := pair grid960x962 grid962x965
theorem grid956x965 : Covered 956 965 := pair grid956x960 grid960x965
theorem grid947x965 : Covered 947 965 := pair grid947x956 grid956x965
theorem phi965 : Nat.totient 965 = 768 := step (p := 5) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem phi1930 : Nat.totient 1930 = 768 := step (p := 2) (m := 965) (by decide +kernel) (by decide) phi965 (by decide +kernel)
theorem cell965 : Covered 965 966 := singleton (i := 965) (by rw [show 2*965 = 1930 by decide, phi1930]; decide +kernel)
theorem phi1932 : Nat.totient 1932 = 528 := step (p := 2) (m := 966) (by decide +kernel) (by decide) phi966 (by decide +kernel)
theorem cell966 : Covered 966 967 := singleton (i := 966) (by rw [show 2*966 = 1932 by decide, phi1932]; decide +kernel)
theorem grid965x967 : Covered 965 967 := pair cell965 cell966
theorem phi967 : Nat.totient 967 = 966 := step (p := 967) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1934 : Nat.totient 1934 = 966 := step (p := 2) (m := 967) (by decide +kernel) (by decide) phi967 (by decide +kernel)
theorem cell967 : Covered 967 968 := singleton (i := 967) (by rw [show 2*967 = 1934 by decide, phi1934]; decide +kernel)
theorem phi1936 : Nat.totient 1936 = 880 := step (p := 2) (m := 968) (by decide +kernel) (by decide) phi968 (by decide +kernel)
theorem cell968 : Covered 968 969 := singleton (i := 968) (by rw [show 2*968 = 1936 by decide, phi1936]; decide +kernel)
theorem grid967x969 : Covered 967 969 := pair cell967 cell968
theorem grid965x969 : Covered 965 969 := pair grid965x967 grid967x969
theorem phi969 : Nat.totient 969 = 576 := step (p := 3) (m := 323) (by decide +kernel) (by decide) phi323 (by decide +kernel)
theorem phi1938 : Nat.totient 1938 = 576 := step (p := 2) (m := 969) (by decide +kernel) (by decide) phi969 (by decide +kernel)
theorem cell969 : Covered 969 970 := singleton (i := 969) (by rw [show 2*969 = 1938 by decide, phi1938]; decide +kernel)
theorem phi1940 : Nat.totient 1940 = 768 := step (p := 2) (m := 970) (by decide +kernel) (by decide) phi970 (by decide +kernel)
theorem cell970 : Covered 970 971 := singleton (i := 970) (by rw [show 2*970 = 1940 by decide, phi1940]; decide +kernel)
theorem grid969x971 : Covered 969 971 := pair cell969 cell970
theorem phi971 : Nat.totient 971 = 970 := step (p := 971) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1942 : Nat.totient 1942 = 970 := step (p := 2) (m := 971) (by decide +kernel) (by decide) phi971 (by decide +kernel)
theorem cell971 : Covered 971 972 := singleton (i := 971) (by rw [show 2*971 = 1942 by decide, phi1942]; decide +kernel)
theorem phi1944 : Nat.totient 1944 = 648 := step (p := 2) (m := 972) (by decide +kernel) (by decide) phi972 (by decide +kernel)
theorem cell972 : Covered 972 973 := singleton (i := 972) (by rw [show 2*972 = 1944 by decide, phi1944]; decide +kernel)
theorem phi973 : Nat.totient 973 = 828 := step (p := 7) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi1946 : Nat.totient 1946 = 828 := step (p := 2) (m := 973) (by decide +kernel) (by decide) phi973 (by decide +kernel)
theorem cell973 : Covered 973 974 := singleton (i := 973) (by rw [show 2*973 = 1946 by decide, phi1946]; decide +kernel)
theorem grid972x974 : Covered 972 974 := pair cell972 cell973
theorem grid971x974 : Covered 971 974 := pair cell971 grid972x974
theorem grid969x974 : Covered 969 974 := pair grid969x971 grid971x974
theorem grid965x974 : Covered 965 974 := pair grid965x969 grid969x974
theorem phi1948 : Nat.totient 1948 = 972 := step (p := 2) (m := 974) (by decide +kernel) (by decide) phi974 (by decide +kernel)
theorem cell974 : Covered 974 975 := singleton (i := 974) (by rw [show 2*974 = 1948 by decide, phi1948]; decide +kernel)
theorem phi975 : Nat.totient 975 = 480 := step (p := 3) (m := 325) (by decide +kernel) (by decide) phi325 (by decide +kernel)
theorem phi1950 : Nat.totient 1950 = 480 := step (p := 2) (m := 975) (by decide +kernel) (by decide) phi975 (by decide +kernel)
theorem cell975 : Covered 975 976 := singleton (i := 975) (by rw [show 2*975 = 1950 by decide, phi1950]; decide +kernel)
theorem grid974x976 : Covered 974 976 := pair cell974 cell975
theorem phi1952 : Nat.totient 1952 = 960 := step (p := 2) (m := 976) (by decide +kernel) (by decide) phi976 (by decide +kernel)
theorem cell976 : Covered 976 977 := singleton (i := 976) (by rw [show 2*976 = 1952 by decide, phi1952]; decide +kernel)
theorem phi977 : Nat.totient 977 = 976 := step (p := 977) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1954 : Nat.totient 1954 = 976 := step (p := 2) (m := 977) (by decide +kernel) (by decide) phi977 (by decide +kernel)
theorem cell977 : Covered 977 978 := singleton (i := 977) (by rw [show 2*977 = 1954 by decide, phi1954]; decide +kernel)
theorem grid976x978 : Covered 976 978 := pair cell976 cell977
theorem grid974x978 : Covered 974 978 := pair grid974x976 grid976x978
theorem phi1956 : Nat.totient 1956 = 648 := step (p := 2) (m := 978) (by decide +kernel) (by decide) phi978 (by decide +kernel)
theorem cell978 : Covered 978 979 := singleton (i := 978) (by rw [show 2*978 = 1956 by decide, phi1956]; decide +kernel)
theorem phi979 : Nat.totient 979 = 880 := step (p := 11) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi1958 : Nat.totient 1958 = 880 := step (p := 2) (m := 979) (by decide +kernel) (by decide) phi979 (by decide +kernel)
theorem cell979 : Covered 979 980 := singleton (i := 979) (by rw [show 2*979 = 1958 by decide, phi1958]; decide +kernel)
theorem grid978x980 : Covered 978 980 := pair cell978 cell979
theorem phi1960 : Nat.totient 1960 = 672 := step (p := 2) (m := 980) (by decide +kernel) (by decide) phi980 (by decide +kernel)
theorem cell980 : Covered 980 981 := singleton (i := 980) (by rw [show 2*980 = 1960 by decide, phi1960]; decide +kernel)
theorem phi981 : Nat.totient 981 = 648 := step (p := 3) (m := 327) (by decide +kernel) (by decide) phi327 (by decide +kernel)
theorem phi1962 : Nat.totient 1962 = 648 := step (p := 2) (m := 981) (by decide +kernel) (by decide) phi981 (by decide +kernel)
theorem cell981 : Covered 981 982 := singleton (i := 981) (by rw [show 2*981 = 1962 by decide, phi1962]; decide +kernel)
theorem phi1964 : Nat.totient 1964 = 980 := step (p := 2) (m := 982) (by decide +kernel) (by decide) phi982 (by decide +kernel)
theorem cell982 : Covered 982 983 := singleton (i := 982) (by rw [show 2*982 = 1964 by decide, phi1964]; decide +kernel)
theorem grid981x983 : Covered 981 983 := pair cell981 cell982
theorem grid980x983 : Covered 980 983 := pair cell980 grid981x983
theorem grid978x983 : Covered 978 983 := pair grid978x980 grid980x983
theorem grid974x983 : Covered 974 983 := pair grid974x978 grid978x983
theorem grid965x983 : Covered 965 983 := pair grid965x974 grid974x983
theorem grid947x983 : Covered 947 983 := pair grid947x965 grid965x983
theorem phi983 : Nat.totient 983 = 982 := step (p := 983) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1966 : Nat.totient 1966 = 982 := step (p := 2) (m := 983) (by decide +kernel) (by decide) phi983 (by decide +kernel)
theorem cell983 : Covered 983 984 := singleton (i := 983) (by rw [show 2*983 = 1966 by decide, phi1966]; decide +kernel)
theorem phi1968 : Nat.totient 1968 = 640 := step (p := 2) (m := 984) (by decide +kernel) (by decide) phi984 (by decide +kernel)
theorem cell984 : Covered 984 985 := singleton (i := 984) (by rw [show 2*984 = 1968 by decide, phi1968]; decide +kernel)
theorem grid983x985 : Covered 983 985 := pair cell983 cell984
theorem phi985 : Nat.totient 985 = 784 := step (p := 5) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
theorem phi1970 : Nat.totient 1970 = 784 := step (p := 2) (m := 985) (by decide +kernel) (by decide) phi985 (by decide +kernel)

end GoldbachEnergy.TailGrid
