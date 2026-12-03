import research.PrimitiveThreeSquares.Census

/-! Sixty-four checked intervals give the exact number of A223734 terms up to 4075. -/

namespace ThreeSquareRanges.Initial

set_option Elab.async false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1_64 : census 1 64=0 :=
  certify 1 64 8 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_65_128 : census 65 128=6 :=
  certify 65 128 11 6 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_129_192 : census 129 192=12 :=
  certify 129 192 13 12 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_193_256 : census 193 256=11 :=
  certify 193 256 16 11 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_257_320 : census 257 320=11 :=
  certify 257 320 17 11 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_321_384 : census 321 384=10 :=
  certify 321 384 19 10 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_385_448 : census 385 448=9 :=
  certify 385 448 21 9 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_449_512 : census 449 512=6 :=
  certify 449 512 22 6 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_513_576 : census 513 576=7 :=
  certify 513 576 24 7 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_577_640 : census 577 640=9 :=
  certify 577 640 25 9 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_641_704 : census 641 704=10 :=
  certify 641 704 26 10 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_705_768 : census 705 768=7 :=
  certify 705 768 27 7 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_769_832 : census 769 832=7 :=
  certify 769 832 28 7 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_833_896 : census 833 896=5 :=
  certify 833 896 29 5 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_897_960 : census 897 960=4 :=
  certify 897 960 30 4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_961_1024 : census 961 1024=4 :=
  certify 961 1024 32 4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1025_1088 : census 1025 1088=6 :=
  certify 1025 1088 32 6 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1089_1152 : census 1089 1152=5 :=
  certify 1089 1152 33 5 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1153_1216 : census 1153 1216=2 :=
  certify 1153 1216 34 2 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1217_1280 : census 1217 1280=6 :=
  certify 1217 1280 35 6 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1281_1344 : census 1281 1344=5 :=
  certify 1281 1344 36 5 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1345_1408 : census 1345 1408=4 :=
  certify 1345 1408 37 4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1409_1472 : census 1409 1472=5 :=
  certify 1409 1472 38 5 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1473_1536 : census 1473 1536=1 :=
  certify 1473 1536 39 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1537_1600 : census 1537 1600=2 :=
  certify 1537 1600 40 2 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1601_1664 : census 1601 1664=3 :=
  certify 1601 1664 40 3 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1665_1728 : census 1665 1728=3 :=
  certify 1665 1728 41 3 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1729_1792 : census 1729 1792=1 :=
  certify 1729 1792 42 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1793_1856 : census 1793 1856=0 :=
  certify 1793 1856 43 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1857_1920 : census 1857 1920=3 :=
  certify 1857 1920 43 3 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1921_1984 : census 1921 1984=3 :=
  certify 1921 1984 44 3 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_1985_2048 : census 1985 2048=1 :=
  certify 1985 2048 45 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2049_2112 : census 2049 2112=1 :=
  certify 2049 2112 45 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2113_2176 : census 2113 2176=0 :=
  certify 2113 2176 46 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2177_2240 : census 2177 2240=1 :=
  certify 2177 2240 47 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2241_2304 : census 2241 2304=1 :=
  certify 2241 2304 48 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2305_2368 : census 2305 2368=2 :=
  certify 2305 2368 48 2 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2369_2432 : census 2369 2432=1 :=
  certify 2369 2432 49 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2433_2496 : census 2433 2496=1 :=
  certify 2433 2496 49 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2497_2560 : census 2497 2560=2 :=
  certify 2497 2560 50 2 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2561_2624 : census 2561 2624=1 :=
  certify 2561 2624 51 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2625_2688 : census 2625 2688=1 :=
  certify 2625 2688 51 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2689_2752 : census 2689 2752=0 :=
  certify 2689 2752 52 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2753_2816 : census 2753 2816=0 :=
  certify 2753 2816 53 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2817_2880 : census 2817 2880=0 :=
  certify 2817 2880 53 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2881_2944 : census 2881 2944=1 :=
  certify 2881 2944 54 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_2945_3008 : census 2945 3008=0 :=
  certify 2945 3008 54 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3009_3072 : census 3009 3072=0 :=
  certify 3009 3072 55 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3073_3136 : census 3073 3136=0 :=
  certify 3073 3136 56 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3137_3200 : census 3137 3200=0 :=
  certify 3137 3200 56 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3201_3264 : census 3201 3264=1 :=
  certify 3201 3264 57 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3265_3328 : census 3265 3328=0 :=
  certify 3265 3328 57 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3329_3392 : census 3329 3392=0 :=
  certify 3329 3392 58 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3393_3456 : census 3393 3456=1 :=
  certify 3393 3456 58 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3457_3520 : census 3457 3520=0 :=
  certify 3457 3520 59 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3521_3584 : census 3521 3584=1 :=
  certify 3521 3584 59 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3585_3648 : census 3585 3648=0 :=
  certify 3585 3648 60 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3649_3712 : census 3649 3712=0 :=
  certify 3649 3712 60 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3713_3776 : census 3713 3776=1 :=
  certify 3713 3776 61 1 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3777_3840 : census 3777 3840=0 :=
  certify 3777 3840 61 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3841_3904 : census 3841 3904=0 :=
  certify 3841 3904 62 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3905_3968 : census 3905 3968=0 :=
  certify 3905 3968 62 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_3969_4032 : census 3969 4032=0 :=
  certify 3969 4032 63 0 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem block_4033_4075 : census 4033 4075=1 :=
  certify 4033 4075 63 1 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem joined_1_128 : census 1 128=6 :=
  combine 1 64 128 0 6 (by decide) (by decide) block_1_64 block_65_128

private theorem joined_129_256 : census 129 256=23 :=
  combine 129 192 256 12 11 (by decide) (by decide) block_129_192 block_193_256

private theorem joined_257_384 : census 257 384=21 :=
  combine 257 320 384 11 10 (by decide) (by decide) block_257_320 block_321_384

private theorem joined_385_512 : census 385 512=15 :=
  combine 385 448 512 9 6 (by decide) (by decide) block_385_448 block_449_512

private theorem joined_513_640 : census 513 640=16 :=
  combine 513 576 640 7 9 (by decide) (by decide) block_513_576 block_577_640

private theorem joined_641_768 : census 641 768=17 :=
  combine 641 704 768 10 7 (by decide) (by decide) block_641_704 block_705_768

private theorem joined_769_896 : census 769 896=12 :=
  combine 769 832 896 7 5 (by decide) (by decide) block_769_832 block_833_896

private theorem joined_897_1024 : census 897 1024=8 :=
  combine 897 960 1024 4 4 (by decide) (by decide) block_897_960 block_961_1024

private theorem joined_1025_1152 : census 1025 1152=11 :=
  combine 1025 1088 1152 6 5 (by decide) (by decide) block_1025_1088 block_1089_1152

private theorem joined_1153_1280 : census 1153 1280=8 :=
  combine 1153 1216 1280 2 6 (by decide) (by decide) block_1153_1216 block_1217_1280

private theorem joined_1281_1408 : census 1281 1408=9 :=
  combine 1281 1344 1408 5 4 (by decide) (by decide) block_1281_1344 block_1345_1408

private theorem joined_1409_1536 : census 1409 1536=6 :=
  combine 1409 1472 1536 5 1 (by decide) (by decide) block_1409_1472 block_1473_1536

private theorem joined_1537_1664 : census 1537 1664=5 :=
  combine 1537 1600 1664 2 3 (by decide) (by decide) block_1537_1600 block_1601_1664

private theorem joined_1665_1792 : census 1665 1792=4 :=
  combine 1665 1728 1792 3 1 (by decide) (by decide) block_1665_1728 block_1729_1792

private theorem joined_1793_1920 : census 1793 1920=3 :=
  combine 1793 1856 1920 0 3 (by decide) (by decide) block_1793_1856 block_1857_1920

private theorem joined_1921_2048 : census 1921 2048=4 :=
  combine 1921 1984 2048 3 1 (by decide) (by decide) block_1921_1984 block_1985_2048

private theorem joined_2049_2176 : census 2049 2176=1 :=
  combine 2049 2112 2176 1 0 (by decide) (by decide) block_2049_2112 block_2113_2176

private theorem joined_2177_2304 : census 2177 2304=2 :=
  combine 2177 2240 2304 1 1 (by decide) (by decide) block_2177_2240 block_2241_2304

private theorem joined_2305_2432 : census 2305 2432=3 :=
  combine 2305 2368 2432 2 1 (by decide) (by decide) block_2305_2368 block_2369_2432

private theorem joined_2433_2560 : census 2433 2560=3 :=
  combine 2433 2496 2560 1 2 (by decide) (by decide) block_2433_2496 block_2497_2560

private theorem joined_2561_2688 : census 2561 2688=2 :=
  combine 2561 2624 2688 1 1 (by decide) (by decide) block_2561_2624 block_2625_2688

private theorem joined_2689_2816 : census 2689 2816=0 :=
  combine 2689 2752 2816 0 0 (by decide) (by decide) block_2689_2752 block_2753_2816

private theorem joined_2817_2944 : census 2817 2944=1 :=
  combine 2817 2880 2944 0 1 (by decide) (by decide) block_2817_2880 block_2881_2944

private theorem joined_2945_3072 : census 2945 3072=0 :=
  combine 2945 3008 3072 0 0 (by decide) (by decide) block_2945_3008 block_3009_3072

private theorem joined_3073_3200 : census 3073 3200=0 :=
  combine 3073 3136 3200 0 0 (by decide) (by decide) block_3073_3136 block_3137_3200

private theorem joined_3201_3328 : census 3201 3328=1 :=
  combine 3201 3264 3328 1 0 (by decide) (by decide) block_3201_3264 block_3265_3328

private theorem joined_3329_3456 : census 3329 3456=1 :=
  combine 3329 3392 3456 0 1 (by decide) (by decide) block_3329_3392 block_3393_3456

private theorem joined_3457_3584 : census 3457 3584=1 :=
  combine 3457 3520 3584 0 1 (by decide) (by decide) block_3457_3520 block_3521_3584

private theorem joined_3585_3712 : census 3585 3712=0 :=
  combine 3585 3648 3712 0 0 (by decide) (by decide) block_3585_3648 block_3649_3712

private theorem joined_3713_3840 : census 3713 3840=1 :=
  combine 3713 3776 3840 1 0 (by decide) (by decide) block_3713_3776 block_3777_3840

private theorem joined_3841_3968 : census 3841 3968=0 :=
  combine 3841 3904 3968 0 0 (by decide) (by decide) block_3841_3904 block_3905_3968

private theorem joined_3969_4075 : census 3969 4075=1 :=
  combine 3969 4032 4075 0 1 (by decide) (by decide) block_3969_4032 block_4033_4075

private theorem joined_1_256 : census 1 256=29 :=
  combine 1 128 256 6 23 (by decide) (by decide) joined_1_128 joined_129_256

private theorem joined_257_512 : census 257 512=36 :=
  combine 257 384 512 21 15 (by decide) (by decide) joined_257_384 joined_385_512

private theorem joined_513_768 : census 513 768=33 :=
  combine 513 640 768 16 17 (by decide) (by decide) joined_513_640 joined_641_768

private theorem joined_769_1024 : census 769 1024=20 :=
  combine 769 896 1024 12 8 (by decide) (by decide) joined_769_896 joined_897_1024

private theorem joined_1025_1280 : census 1025 1280=19 :=
  combine 1025 1152 1280 11 8 (by decide) (by decide) joined_1025_1152 joined_1153_1280

private theorem joined_1281_1536 : census 1281 1536=15 :=
  combine 1281 1408 1536 9 6 (by decide) (by decide) joined_1281_1408 joined_1409_1536

private theorem joined_1537_1792 : census 1537 1792=9 :=
  combine 1537 1664 1792 5 4 (by decide) (by decide) joined_1537_1664 joined_1665_1792

private theorem joined_1793_2048 : census 1793 2048=7 :=
  combine 1793 1920 2048 3 4 (by decide) (by decide) joined_1793_1920 joined_1921_2048

private theorem joined_2049_2304 : census 2049 2304=3 :=
  combine 2049 2176 2304 1 2 (by decide) (by decide) joined_2049_2176 joined_2177_2304

private theorem joined_2305_2560 : census 2305 2560=6 :=
  combine 2305 2432 2560 3 3 (by decide) (by decide) joined_2305_2432 joined_2433_2560

private theorem joined_2561_2816 : census 2561 2816=2 :=
  combine 2561 2688 2816 2 0 (by decide) (by decide) joined_2561_2688 joined_2689_2816

private theorem joined_2817_3072 : census 2817 3072=1 :=
  combine 2817 2944 3072 1 0 (by decide) (by decide) joined_2817_2944 joined_2945_3072

private theorem joined_3073_3328 : census 3073 3328=1 :=
  combine 3073 3200 3328 0 1 (by decide) (by decide) joined_3073_3200 joined_3201_3328

private theorem joined_3329_3584 : census 3329 3584=2 :=
  combine 3329 3456 3584 1 1 (by decide) (by decide) joined_3329_3456 joined_3457_3584

private theorem joined_3585_3840 : census 3585 3840=1 :=
  combine 3585 3712 3840 0 1 (by decide) (by decide) joined_3585_3712 joined_3713_3840

private theorem joined_3841_4075 : census 3841 4075=1 :=
  combine 3841 3968 4075 0 1 (by decide) (by decide) joined_3841_3968 joined_3969_4075

private theorem joined_1_512 : census 1 512=65 :=
  combine 1 256 512 29 36 (by decide) (by decide) joined_1_256 joined_257_512

private theorem joined_513_1024 : census 513 1024=53 :=
  combine 513 768 1024 33 20 (by decide) (by decide) joined_513_768 joined_769_1024

private theorem joined_1025_1536 : census 1025 1536=34 :=
  combine 1025 1280 1536 19 15 (by decide) (by decide) joined_1025_1280 joined_1281_1536

private theorem joined_1537_2048 : census 1537 2048=16 :=
  combine 1537 1792 2048 9 7 (by decide) (by decide) joined_1537_1792 joined_1793_2048

private theorem joined_2049_2560 : census 2049 2560=9 :=
  combine 2049 2304 2560 3 6 (by decide) (by decide) joined_2049_2304 joined_2305_2560

private theorem joined_2561_3072 : census 2561 3072=3 :=
  combine 2561 2816 3072 2 1 (by decide) (by decide) joined_2561_2816 joined_2817_3072

private theorem joined_3073_3584 : census 3073 3584=3 :=
  combine 3073 3328 3584 1 2 (by decide) (by decide) joined_3073_3328 joined_3329_3584

private theorem joined_3585_4075 : census 3585 4075=2 :=
  combine 3585 3840 4075 1 1 (by decide) (by decide) joined_3585_3840 joined_3841_4075

private theorem joined_1_1024 : census 1 1024=118 :=
  combine 1 512 1024 65 53 (by decide) (by decide) joined_1_512 joined_513_1024

private theorem joined_1025_2048 : census 1025 2048=50 :=
  combine 1025 1536 2048 34 16 (by decide) (by decide) joined_1025_1536 joined_1537_2048

private theorem joined_2049_3072 : census 2049 3072=12 :=
  combine 2049 2560 3072 9 3 (by decide) (by decide) joined_2049_2560 joined_2561_3072

private theorem joined_3073_4075 : census 3073 4075=5 :=
  combine 3073 3584 4075 3 2 (by decide) (by decide) joined_3073_3584 joined_3585_4075

private theorem joined_1_2048 : census 1 2048=168 :=
  combine 1 1024 2048 118 50 (by decide) (by decide) joined_1_1024 joined_1025_2048

private theorem joined_2049_4075 : census 2049 4075=17 :=
  combine 2049 3072 4075 12 5 (by decide) (by decide) joined_2049_3072 joined_3073_4075

theorem certified_count : census 1 4075=185 :=
  combine 1 2048 4075 168 17 (by decide) (by decide) joined_1_2048 joined_2049_4075

end ThreeSquareRanges.Initial

theorem ThreeSquareRanges.exactly_185_through_4075 :
    {n : ℕ | n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n}.ncard=185 := by
  have e : {n : ℕ | n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n} =
      {n : ℕ | 1 ≤ n ∧ n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n} := by
    ext n
    constructor
    · rintro ⟨hn,h⟩
      exact ⟨h.1,hn,h⟩
    · rintro ⟨_,hn,h⟩
      exact ⟨hn,h⟩
  change {n : ℕ | n ≤ 4075 ∧ OMA.S_oeis_a223734.IsTerm n}.ncard = 185
  rw [e]
  exact ThreeSquareRanges.Initial.certified_count
