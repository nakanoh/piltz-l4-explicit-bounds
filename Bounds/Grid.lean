module

public import Bounds.Cells
public import Bounds.Counts

/-!
# Finite interval certificates
Each application verifies power comparisons, both endpoint counts and
two rational inequalities. The intervals are half open and meet exactly.
-/

public section
namespace Explicit

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

private theorem cell3 : Band 2 3 4 :=
  band 2 3 4 202 257 1732 9 9 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt3 cnt3
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell4 : Band 2 4 6 :=
  band 2 4 6 256 331 2000 19 23 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt4 cnt5
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell6 : Band 2 6 12 :=
  band 2 6 12 330 459 2449 39 93 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt6 cnt11
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell12 : Band 2 12 13 :=
  band 2 12 13 458 474 3464 133 133 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt12 cnt12
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

theorem headCells : Band 2 3 13 :=
  (joinBands (joinBands cell3 cell4)
    (joinBands cell6 cell12))

private theorem cell13 : Band 0.05 13 14 :=
  band 0.05 13 14 473 488 3605 137 137 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt13 cnt13
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell14 : Band 0.05 14 15 :=
  band 0.05 14 15 487 501 3741 153 153 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt14 cnt14
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell15 : Band 0.05 15 16 :=
  band 0.05 15 16 500 513 3872 169 169 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt15 cnt15
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell16 : Band 0.05 16 18 :=
  band 0.05 16 18 512 534 4000 204 208 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt16 cnt17
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell18 : Band 0.05 18 20 :=
  band 0.05 18 20 533 554 4242 248 252 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt18 cnt19
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell20 : Band 0.05 20 23 :=
  band 0.05 20 23 553 580 4472 292 324 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt20 cnt22
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell23 : Band 0.05 23 25 :=
  band 0.05 23 25 579 595 4795 328 408 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt23 cnt24
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell25 : Band 0.05 25 28 :=
  band 0.05 25 28 594 616 5000 418 454 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt25 cnt27
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell28 : Band 0.05 28 32 :=
  band 0.05 28 32 615 641 5291 494 566 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt28 cnt31
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell32 : Band 0.05 32 36 :=
  band 0.05 32 36 640 662 5656 622 670 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt32 cnt35
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell36 : Band 0.05 36 41 :=
  band 0.05 36 41 661 686 6000 770 886 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt36 cnt40
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell41 : Band 0.05 41 47 :=
  band 0.05 41 47 685 711 6403 890 1054 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt41 cnt46
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell47 : Band 0.05 47 53 :=
  band 0.05 47 53 710 734 6855 1058 1304 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt47 cnt52
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell53 : Band 0.05 53 60 :=
  band 0.05 53 60 733 757 7280 1308 1520 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt53 cnt59
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell60 : Band 0.05 60 71 :=
  band 0.05 60 71 756 788 7745 1680 2028 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt60 cnt70
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell71 : Band 0.05 71 82 :=
  band 0.05 71 82 787 814 8426 2032 2591 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt71 cnt81
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell82 : Band 0.05 82 96 :=
  band 0.05 82 96 813 843 9055 2607 3167 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt82 cnt95
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell96 : Band 0.05 96 112 :=
  band 0.05 96 112 842 872 9797 3391 4095 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt96 cnt111
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell112 : Band 0.05 112 132 :=
  band 0.05 112 132 871 902 10583 4235 5221 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt112 cnt131
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell132 : Band 0.05 132 158 :=
  band 0.05 132 158 901 935 11489 5381 6847 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt132 cnt157
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell158 : Band 0.05 158 188 :=
  band 0.05 158 188 934 967 12569 6863 8805 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt158 cnt187
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell188 : Band 0.05 188 224 :=
  band 0.05 188 224 966 1000 13711 8845 11357 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt188 cnt223
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell224 : Band 0.05 224 270 :=
  band 0.05 224 270 999 1034 14966 11581 14802 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt224 cnt269
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell270 : Band 0.05 270 324 :=
  band 0.05 270 324 1033 1068 16431 15122 19312 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt270 cnt323
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell324 : Band 0.05 324 390 :=
  band 0.05 324 390 1067 1102 18000 19662 25116 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt324 cnt389
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell390 : Band 0.05 390 468 :=
  band 0.05 390 468 1101 1136 19748 25372 32442 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt390 cnt467
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell468 : Band 0.05 468 560 :=
  band 0.05 468 560 1135 1169 21633 32842 41668 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt468 cnt559
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell560 : Band 0.05 560 671 :=
  band 0.05 560 671 1168 1202 23664 42228 53531 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt560 cnt670
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell671 : Band 0.05 671 797 :=
  band 0.05 671 797 1201 1234 25903 53547 68257 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt671 cnt796
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell797 : Band 0.05 797 948 :=
  band 0.05 797 948 1233 1266 28231 68261 86443 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt797 cnt947
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell948 : Band 0.05 948 1125 :=
  band 0.05 948 1125 1265 1298 30789 86603 109447 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt948 cnt1124
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell1125 : Band 0.05 1125 1332 :=
  band 0.05 1125 1332 1297 1329 33541 109647 137424 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1125 cnt1331
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell1332 : Band 0.05 1332 1573 :=
  band 0.05 1332 1573 1328 1360 36496 137824 172118 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1332 cnt1572
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell1573 : Band 0.05 1573 1850 :=
  band 0.05 1573 1850 1359 1390 39661 172158 214326 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1573 cnt1849
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell1850 : Band 0.05 1850 2170 :=
  band 0.05 1850 2170 1389 1419 43011 214486 264994 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1850 cnt2169
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell2170 : Band 0.05 2170 2535 :=
  band 0.05 2170 2535 1418 1448 46583 265250 325799 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt2170 cnt2534
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell2535 : Band 0.05 2535 2956 :=
  band 0.05 2535 2956 1447 1476 50348 325959 398855 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt2535 cnt2955
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

private theorem cell2956 : Band 0.05 2956 3000 :=
  band 0.05 2956 3000 1475 1479 54369 398895 405767 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt2956 cnt2999
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])

theorem tailCells : Band 0.05 13 3000 :=
  (joinBands (joinBands (joinBands (joinBands (joinBands cell13 cell14)
    (joinBands cell15 cell16))
    (joinBands (joinBands cell18 cell20)
    (joinBands cell23 (joinBands cell25 cell28))))
    (joinBands (joinBands (joinBands cell32 cell36)
    (joinBands cell41 (joinBands cell47 cell53)))
    (joinBands (joinBands cell60 cell71)
    (joinBands cell82 (joinBands cell96 cell112)))))
    (joinBands (joinBands (joinBands (joinBands cell132 cell158)
    (joinBands cell188 cell224))
    (joinBands (joinBands cell270 cell324)
    (joinBands cell390 (joinBands cell468 cell560))))
    (joinBands (joinBands (joinBands cell671 cell797)
    (joinBands cell948 (joinBands cell1125 cell1332)))
    (joinBands (joinBands cell1573 cell1850)
    (joinBands cell2170 (joinBands cell2535 cell2956))))))

end Explicit
