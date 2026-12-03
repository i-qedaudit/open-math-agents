import research.PrimitiveThreeSquares.Endpoint
import research.PrimitiveThreeSquares.Block00
import research.PrimitiveThreeSquares.Block01
import research.PrimitiveThreeSquares.Block02
import research.PrimitiveThreeSquares.Block03
import research.PrimitiveThreeSquares.Block04
import research.PrimitiveThreeSquares.Block05
import research.PrimitiveThreeSquares.Block06
import research.PrimitiveThreeSquares.Block07
import research.PrimitiveThreeSquares.Block08
import research.PrimitiveThreeSquares.Block09
import research.PrimitiveThreeSquares.Block10
import research.PrimitiveThreeSquares.Block11
import research.PrimitiveThreeSquares.Block12
import research.PrimitiveThreeSquares.Block13
import research.PrimitiveThreeSquares.Block14
import research.PrimitiveThreeSquares.Block15
import research.PrimitiveThreeSquares.Block16
import research.PrimitiveThreeSquares.Block17
import research.PrimitiveThreeSquares.Block18
import research.PrimitiveThreeSquares.Block19
import research.PrimitiveThreeSquares.Block20
import research.PrimitiveThreeSquares.Block21
import research.PrimitiveThreeSquares.Block22
import research.PrimitiveThreeSquares.Block23
import research.PrimitiveThreeSquares.Block24
import research.PrimitiveThreeSquares.Block25
import research.PrimitiveThreeSquares.Block26
import research.PrimitiveThreeSquares.Block27
import research.PrimitiveThreeSquares.Block28
import research.PrimitiveThreeSquares.Block29
import research.PrimitiveThreeSquares.Block30
import research.PrimitiveThreeSquares.Block31
import research.PrimitiveThreeSquares.Block32
import research.PrimitiveThreeSquares.Block33
import research.PrimitiveThreeSquares.Block34
import research.PrimitiveThreeSquares.Block35
import research.PrimitiveThreeSquares.Block36
import research.PrimitiveThreeSquares.Block37
import research.PrimitiveThreeSquares.Block38
import research.PrimitiveThreeSquares.Block39
import research.PrimitiveThreeSquares.Block40
import research.PrimitiveThreeSquares.Block41
import research.PrimitiveThreeSquares.Block42
import research.PrimitiveThreeSquares.Block43
import research.PrimitiveThreeSquares.Block44
import research.PrimitiveThreeSquares.Block45
import research.PrimitiveThreeSquares.Block46
import research.PrimitiveThreeSquares.Block47
import research.PrimitiveThreeSquares.Block48
import research.PrimitiveThreeSquares.Block49
import research.PrimitiveThreeSquares.Block50
import research.PrimitiveThreeSquares.Block51
import research.PrimitiveThreeSquares.Block52
import research.PrimitiveThreeSquares.Block53
import research.PrimitiveThreeSquares.Block54
import research.PrimitiveThreeSquares.Block55
import research.PrimitiveThreeSquares.Block56
import research.PrimitiveThreeSquares.Block57
import research.PrimitiveThreeSquares.Block58
import research.PrimitiveThreeSquares.Block59
import research.PrimitiveThreeSquares.Block60
import research.PrimitiveThreeSquares.Block61
import research.PrimitiveThreeSquares.Block62
import research.PrimitiveThreeSquares.Block63
import research.PrimitiveThreeSquares.Block64
import research.PrimitiveThreeSquares.Block65
import research.PrimitiveThreeSquares.Block66
import research.PrimitiveThreeSquares.Block67
import research.PrimitiveThreeSquares.Block68
import research.PrimitiveThreeSquares.Block69
import research.PrimitiveThreeSquares.Block70
import research.PrimitiveThreeSquares.Block71
import research.PrimitiveThreeSquares.Block72
import research.PrimitiveThreeSquares.Block73

/-! The greatest A223734 term among the integers through 16384. -/

namespace ThreeSquareRanges

private theorem join_4076_4203_to_16384 : census 4076 4203=0 :=
  combine 4076 4139 4203 0 0 (by decide) (by decide) zero_4076_4139 zero_4140_4203

private theorem join_4204_4331_to_16384 : census 4204 4331=0 :=
  combine 4204 4267 4331 0 0 (by decide) (by decide) zero_4204_4267 zero_4268_4331

private theorem join_4076_4331_to_16384 : census 4076 4331=0 :=
  combine 4076 4203 4331 0 0 (by decide) (by decide) join_4076_4203_to_16384 join_4204_4331_to_16384

private theorem join_4332_4459_to_16384 : census 4332 4459=0 :=
  combine 4332 4395 4459 0 0 (by decide) (by decide) zero_4332_4395 zero_4396_4459

private theorem join_4524_4651_to_16384 : census 4524 4651=0 :=
  combine 4524 4587 4651 0 0 (by decide) (by decide) zero_4524_4587 zero_4588_4651

private theorem join_4460_4651_to_16384 : census 4460 4651=0 :=
  combine 4460 4523 4651 0 0 (by decide) (by decide) zero_4460_4523 join_4524_4651_to_16384

private theorem join_4332_4651_to_16384 : census 4332 4651=0 :=
  combine 4332 4459 4651 0 0 (by decide) (by decide) join_4332_4459_to_16384 join_4460_4651_to_16384

private theorem join_4076_4651_to_16384 : census 4076 4651=0 :=
  combine 4076 4331 4651 0 0 (by decide) (by decide) join_4076_4331_to_16384 join_4332_4651_to_16384

private theorem join_4652_4779_to_16384 : census 4652 4779=0 :=
  combine 4652 4715 4779 0 0 (by decide) (by decide) zero_4652_4715 zero_4716_4779

private theorem join_4780_4907_to_16384 : census 4780 4907=0 :=
  combine 4780 4843 4907 0 0 (by decide) (by decide) zero_4780_4843 zero_4844_4907

private theorem join_4652_4907_to_16384 : census 4652 4907=0 :=
  combine 4652 4779 4907 0 0 (by decide) (by decide) join_4652_4779_to_16384 join_4780_4907_to_16384

private theorem join_4908_5035_to_16384 : census 4908 5035=0 :=
  combine 4908 4971 5035 0 0 (by decide) (by decide) zero_4908_4971 zero_4972_5035

private theorem join_5100_5227_to_16384 : census 5100 5227=0 :=
  combine 5100 5163 5227 0 0 (by decide) (by decide) zero_5100_5163 zero_5164_5227

private theorem join_5036_5227_to_16384 : census 5036 5227=0 :=
  combine 5036 5099 5227 0 0 (by decide) (by decide) zero_5036_5099 join_5100_5227_to_16384

private theorem join_4908_5227_to_16384 : census 4908 5227=0 :=
  combine 4908 5035 5227 0 0 (by decide) (by decide) join_4908_5035_to_16384 join_5036_5227_to_16384

private theorem join_4652_5227_to_16384 : census 4652 5227=0 :=
  combine 4652 4907 5227 0 0 (by decide) (by decide) join_4652_4907_to_16384 join_4908_5227_to_16384

private theorem join_4076_5227_to_16384 : census 4076 5227=0 :=
  combine 4076 4651 5227 0 0 (by decide) (by decide) join_4076_4651_to_16384 join_4652_5227_to_16384

private theorem join_5228_5355_to_16384 : census 5228 5355=0 :=
  combine 5228 5291 5355 0 0 (by decide) (by decide) zero_5228_5291 zero_5292_5355

private theorem join_5356_5483_to_16384 : census 5356 5483=0 :=
  combine 5356 5419 5483 0 0 (by decide) (by decide) zero_5356_5419 zero_5420_5483

private theorem join_5228_5483_to_16384 : census 5228 5483=0 :=
  combine 5228 5355 5483 0 0 (by decide) (by decide) join_5228_5355_to_16384 join_5356_5483_to_16384

private theorem join_5484_5611_to_16384 : census 5484 5611=0 :=
  combine 5484 5547 5611 0 0 (by decide) (by decide) zero_5484_5547 zero_5548_5611

private theorem join_5676_5803_to_16384 : census 5676 5803=0 :=
  combine 5676 5739 5803 0 0 (by decide) (by decide) zero_5676_5739 zero_5740_5803

private theorem join_5612_5803_to_16384 : census 5612 5803=0 :=
  combine 5612 5675 5803 0 0 (by decide) (by decide) zero_5612_5675 join_5676_5803_to_16384

private theorem join_5484_5803_to_16384 : census 5484 5803=0 :=
  combine 5484 5611 5803 0 0 (by decide) (by decide) join_5484_5611_to_16384 join_5612_5803_to_16384

private theorem join_5228_5803_to_16384 : census 5228 5803=0 :=
  combine 5228 5483 5803 0 0 (by decide) (by decide) join_5228_5483_to_16384 join_5484_5803_to_16384

private theorem join_5804_5931_to_16384 : census 5804 5931=0 :=
  combine 5804 5867 5931 0 0 (by decide) (by decide) zero_5804_5867 zero_5868_5931

private theorem join_5932_5999_to_16384 : census 5932 5999=0 :=
  combine 5932 5995 5999 0 0 (by decide) (by decide) zero_5932_5995 zero_5996_5999

private theorem join_5804_5999_to_16384 : census 5804 5999=0 :=
  combine 5804 5931 5999 0 0 (by decide) (by decide) join_5804_5931_to_16384 join_5932_5999_to_16384

private theorem join_6000_6127_to_16384 : census 6000 6127=0 :=
  combine 6000 6063 6127 0 0 (by decide) (by decide) zero_6000_6063 zero_6064_6127

private theorem join_6192_6319_to_16384 : census 6192 6319=0 :=
  combine 6192 6255 6319 0 0 (by decide) (by decide) zero_6192_6255 zero_6256_6319

private theorem join_6128_6319_to_16384 : census 6128 6319=0 :=
  combine 6128 6191 6319 0 0 (by decide) (by decide) zero_6128_6191 join_6192_6319_to_16384

private theorem join_6000_6319_to_16384 : census 6000 6319=0 :=
  combine 6000 6127 6319 0 0 (by decide) (by decide) join_6000_6127_to_16384 join_6128_6319_to_16384

private theorem join_5804_6319_to_16384 : census 5804 6319=0 :=
  combine 5804 5999 6319 0 0 (by decide) (by decide) join_5804_5999_to_16384 join_6000_6319_to_16384

private theorem join_5228_6319_to_16384 : census 5228 6319=0 :=
  combine 5228 5803 6319 0 0 (by decide) (by decide) join_5228_5803_to_16384 join_5804_6319_to_16384

private theorem join_4076_6319_to_16384 : census 4076 6319=0 :=
  combine 4076 5227 6319 0 0 (by decide) (by decide) join_4076_5227_to_16384 join_5228_6319_to_16384

private theorem join_6320_6447_to_16384 : census 6320 6447=0 :=
  combine 6320 6383 6447 0 0 (by decide) (by decide) zero_6320_6383 zero_6384_6447

private theorem join_6448_6575_to_16384 : census 6448 6575=0 :=
  combine 6448 6511 6575 0 0 (by decide) (by decide) zero_6448_6511 zero_6512_6575

private theorem join_6320_6575_to_16384 : census 6320 6575=0 :=
  combine 6320 6447 6575 0 0 (by decide) (by decide) join_6320_6447_to_16384 join_6448_6575_to_16384

private theorem join_6576_6703_to_16384 : census 6576 6703=0 :=
  combine 6576 6639 6703 0 0 (by decide) (by decide) zero_6576_6639 zero_6640_6703

private theorem join_6768_6895_to_16384 : census 6768 6895=0 :=
  combine 6768 6831 6895 0 0 (by decide) (by decide) zero_6768_6831 zero_6832_6895

private theorem join_6704_6895_to_16384 : census 6704 6895=0 :=
  combine 6704 6767 6895 0 0 (by decide) (by decide) zero_6704_6767 join_6768_6895_to_16384

private theorem join_6576_6895_to_16384 : census 6576 6895=0 :=
  combine 6576 6703 6895 0 0 (by decide) (by decide) join_6576_6703_to_16384 join_6704_6895_to_16384

private theorem join_6320_6895_to_16384 : census 6320 6895=0 :=
  combine 6320 6575 6895 0 0 (by decide) (by decide) join_6320_6575_to_16384 join_6576_6895_to_16384

private theorem join_6896_7023_to_16384 : census 6896 7023=0 :=
  combine 6896 6959 7023 0 0 (by decide) (by decide) zero_6896_6959 zero_6960_7023

private theorem join_7024_7151_to_16384 : census 7024 7151=0 :=
  combine 7024 7087 7151 0 0 (by decide) (by decide) zero_7024_7087 zero_7088_7151

private theorem join_6896_7151_to_16384 : census 6896 7151=0 :=
  combine 6896 7023 7151 0 0 (by decide) (by decide) join_6896_7023_to_16384 join_7024_7151_to_16384

private theorem join_7152_7279_to_16384 : census 7152 7279=0 :=
  combine 7152 7215 7279 0 0 (by decide) (by decide) zero_7152_7215 zero_7216_7279

private theorem join_7344_7471_to_16384 : census 7344 7471=0 :=
  combine 7344 7407 7471 0 0 (by decide) (by decide) zero_7344_7407 zero_7408_7471

private theorem join_7280_7471_to_16384 : census 7280 7471=0 :=
  combine 7280 7343 7471 0 0 (by decide) (by decide) zero_7280_7343 join_7344_7471_to_16384

private theorem join_7152_7471_to_16384 : census 7152 7471=0 :=
  combine 7152 7279 7471 0 0 (by decide) (by decide) join_7152_7279_to_16384 join_7280_7471_to_16384

private theorem join_6896_7471_to_16384 : census 6896 7471=0 :=
  combine 6896 7151 7471 0 0 (by decide) (by decide) join_6896_7151_to_16384 join_7152_7471_to_16384

private theorem join_6320_7471_to_16384 : census 6320 7471=0 :=
  combine 6320 6895 7471 0 0 (by decide) (by decide) join_6320_6895_to_16384 join_6896_7471_to_16384

private theorem join_7472_7599_to_16384 : census 7472 7599=0 :=
  combine 7472 7535 7599 0 0 (by decide) (by decide) zero_7472_7535 zero_7536_7599

private theorem join_7600_7727_to_16384 : census 7600 7727=0 :=
  combine 7600 7663 7727 0 0 (by decide) (by decide) zero_7600_7663 zero_7664_7727

private theorem join_7472_7727_to_16384 : census 7472 7727=0 :=
  combine 7472 7599 7727 0 0 (by decide) (by decide) join_7472_7599_to_16384 join_7600_7727_to_16384

private theorem join_7728_7855_to_16384 : census 7728 7855=0 :=
  combine 7728 7791 7855 0 0 (by decide) (by decide) zero_7728_7791 zero_7792_7855

private theorem join_7920_8047_to_16384 : census 7920 8047=0 :=
  combine 7920 7983 8047 0 0 (by decide) (by decide) zero_7920_7983 zero_7984_8047

private theorem join_7856_8047_to_16384 : census 7856 8047=0 :=
  combine 7856 7919 8047 0 0 (by decide) (by decide) zero_7856_7919 join_7920_8047_to_16384

private theorem join_7728_8047_to_16384 : census 7728 8047=0 :=
  combine 7728 7855 8047 0 0 (by decide) (by decide) join_7728_7855_to_16384 join_7856_8047_to_16384

private theorem join_7472_8047_to_16384 : census 7472 8047=0 :=
  combine 7472 7727 8047 0 0 (by decide) (by decide) join_7472_7727_to_16384 join_7728_8047_to_16384

private theorem join_8048_8175_to_16384 : census 8048 8175=0 :=
  combine 8048 8111 8175 0 0 (by decide) (by decide) zero_8048_8111 zero_8112_8175

private theorem join_8192_8319_to_16384 : census 8192 8319=0 :=
  combine 8192 8255 8319 0 0 (by decide) (by decide) zero_8192_8255 zero_8256_8319

private theorem join_8176_8319_to_16384 : census 8176 8319=0 :=
  combine 8176 8191 8319 0 0 (by decide) (by decide) zero_8176_8191 join_8192_8319_to_16384

private theorem join_8048_8319_to_16384 : census 8048 8319=0 :=
  combine 8048 8175 8319 0 0 (by decide) (by decide) join_8048_8175_to_16384 join_8176_8319_to_16384

private theorem join_8320_8447_to_16384 : census 8320 8447=0 :=
  combine 8320 8383 8447 0 0 (by decide) (by decide) zero_8320_8383 zero_8384_8447

private theorem join_8512_8639_to_16384 : census 8512 8639=0 :=
  combine 8512 8575 8639 0 0 (by decide) (by decide) zero_8512_8575 zero_8576_8639

private theorem join_8448_8639_to_16384 : census 8448 8639=0 :=
  combine 8448 8511 8639 0 0 (by decide) (by decide) zero_8448_8511 join_8512_8639_to_16384

private theorem join_8320_8639_to_16384 : census 8320 8639=0 :=
  combine 8320 8447 8639 0 0 (by decide) (by decide) join_8320_8447_to_16384 join_8448_8639_to_16384

private theorem join_8048_8639_to_16384 : census 8048 8639=0 :=
  combine 8048 8319 8639 0 0 (by decide) (by decide) join_8048_8319_to_16384 join_8320_8639_to_16384

private theorem join_7472_8639_to_16384 : census 7472 8639=0 :=
  combine 7472 8047 8639 0 0 (by decide) (by decide) join_7472_8047_to_16384 join_8048_8639_to_16384

private theorem join_6320_8639_to_16384 : census 6320 8639=0 :=
  combine 6320 7471 8639 0 0 (by decide) (by decide) join_6320_7471_to_16384 join_7472_8639_to_16384

private theorem join_4076_8639_to_16384 : census 4076 8639=0 :=
  combine 4076 6319 8639 0 0 (by decide) (by decide) join_4076_6319_to_16384 join_6320_8639_to_16384

private theorem join_8640_8767_to_16384 : census 8640 8767=0 :=
  combine 8640 8703 8767 0 0 (by decide) (by decide) zero_8640_8703 zero_8704_8767

private theorem join_8768_8895_to_16384 : census 8768 8895=0 :=
  combine 8768 8831 8895 0 0 (by decide) (by decide) zero_8768_8831 zero_8832_8895

private theorem join_8640_8895_to_16384 : census 8640 8895=0 :=
  combine 8640 8767 8895 0 0 (by decide) (by decide) join_8640_8767_to_16384 join_8768_8895_to_16384

private theorem join_8896_9023_to_16384 : census 8896 9023=0 :=
  combine 8896 8959 9023 0 0 (by decide) (by decide) zero_8896_8959 zero_8960_9023

private theorem join_9088_9215_to_16384 : census 9088 9215=0 :=
  combine 9088 9151 9215 0 0 (by decide) (by decide) zero_9088_9151 zero_9152_9215

private theorem join_9024_9215_to_16384 : census 9024 9215=0 :=
  combine 9024 9087 9215 0 0 (by decide) (by decide) zero_9024_9087 join_9088_9215_to_16384

private theorem join_8896_9215_to_16384 : census 8896 9215=0 :=
  combine 8896 9023 9215 0 0 (by decide) (by decide) join_8896_9023_to_16384 join_9024_9215_to_16384

private theorem join_8640_9215_to_16384 : census 8640 9215=0 :=
  combine 8640 8895 9215 0 0 (by decide) (by decide) join_8640_8895_to_16384 join_8896_9215_to_16384

private theorem join_9216_9343_to_16384 : census 9216 9343=0 :=
  combine 9216 9279 9343 0 0 (by decide) (by decide) zero_9216_9279 zero_9280_9343

private theorem join_9344_9471_to_16384 : census 9344 9471=0 :=
  combine 9344 9407 9471 0 0 (by decide) (by decide) zero_9344_9407 zero_9408_9471

private theorem join_9216_9471_to_16384 : census 9216 9471=0 :=
  combine 9216 9343 9471 0 0 (by decide) (by decide) join_9216_9343_to_16384 join_9344_9471_to_16384

private theorem join_9472_9599_to_16384 : census 9472 9599=0 :=
  combine 9472 9535 9599 0 0 (by decide) (by decide) zero_9472_9535 zero_9536_9599

private theorem join_9664_9791_to_16384 : census 9664 9791=0 :=
  combine 9664 9727 9791 0 0 (by decide) (by decide) zero_9664_9727 zero_9728_9791

private theorem join_9600_9791_to_16384 : census 9600 9791=0 :=
  combine 9600 9663 9791 0 0 (by decide) (by decide) zero_9600_9663 join_9664_9791_to_16384

private theorem join_9472_9791_to_16384 : census 9472 9791=0 :=
  combine 9472 9599 9791 0 0 (by decide) (by decide) join_9472_9599_to_16384 join_9600_9791_to_16384

private theorem join_9216_9791_to_16384 : census 9216 9791=0 :=
  combine 9216 9471 9791 0 0 (by decide) (by decide) join_9216_9471_to_16384 join_9472_9791_to_16384

private theorem join_8640_9791_to_16384 : census 8640 9791=0 :=
  combine 8640 9215 9791 0 0 (by decide) (by decide) join_8640_9215_to_16384 join_9216_9791_to_16384

private theorem join_9792_9919_to_16384 : census 9792 9919=0 :=
  combine 9792 9855 9919 0 0 (by decide) (by decide) zero_9792_9855 zero_9856_9919

private theorem join_9920_9999_to_16384 : census 9920 9999=0 :=
  combine 9920 9983 9999 0 0 (by decide) (by decide) zero_9920_9983 zero_9984_9999

private theorem join_9792_9999_to_16384 : census 9792 9999=0 :=
  combine 9792 9919 9999 0 0 (by decide) (by decide) join_9792_9919_to_16384 join_9920_9999_to_16384

private theorem join_10000_10063_to_16384 : census 10000 10063=0 :=
  combine 10000 10031 10063 0 0 (by decide) (by decide) zero_10000_10031 zero_10032_10063

private theorem join_10096_10159_to_16384 : census 10096 10159=0 :=
  combine 10096 10127 10159 0 0 (by decide) (by decide) zero_10096_10127 zero_10128_10159

private theorem join_10064_10159_to_16384 : census 10064 10159=0 :=
  combine 10064 10095 10159 0 0 (by decide) (by decide) zero_10064_10095 join_10096_10159_to_16384

private theorem join_10000_10159_to_16384 : census 10000 10159=0 :=
  combine 10000 10063 10159 0 0 (by decide) (by decide) join_10000_10063_to_16384 join_10064_10159_to_16384

private theorem join_9792_10159_to_16384 : census 9792 10159=0 :=
  combine 9792 9999 10159 0 0 (by decide) (by decide) join_9792_9999_to_16384 join_10000_10159_to_16384

private theorem join_10160_10223_to_16384 : census 10160 10223=0 :=
  combine 10160 10191 10223 0 0 (by decide) (by decide) zero_10160_10191 zero_10192_10223

private theorem join_10256_10319_to_16384 : census 10256 10319=0 :=
  combine 10256 10287 10319 0 0 (by decide) (by decide) zero_10256_10287 zero_10288_10319

private theorem join_10224_10319_to_16384 : census 10224 10319=0 :=
  combine 10224 10255 10319 0 0 (by decide) (by decide) zero_10224_10255 join_10256_10319_to_16384

private theorem join_10160_10319_to_16384 : census 10160 10319=0 :=
  combine 10160 10223 10319 0 0 (by decide) (by decide) join_10160_10223_to_16384 join_10224_10319_to_16384

private theorem join_10320_10383_to_16384 : census 10320 10383=0 :=
  combine 10320 10351 10383 0 0 (by decide) (by decide) zero_10320_10351 zero_10352_10383

private theorem join_10416_10479_to_16384 : census 10416 10479=0 :=
  combine 10416 10447 10479 0 0 (by decide) (by decide) zero_10416_10447 zero_10448_10479

private theorem join_10384_10479_to_16384 : census 10384 10479=0 :=
  combine 10384 10415 10479 0 0 (by decide) (by decide) zero_10384_10415 join_10416_10479_to_16384

private theorem join_10320_10479_to_16384 : census 10320 10479=0 :=
  combine 10320 10383 10479 0 0 (by decide) (by decide) join_10320_10383_to_16384 join_10384_10479_to_16384

private theorem join_10160_10479_to_16384 : census 10160 10479=0 :=
  combine 10160 10319 10479 0 0 (by decide) (by decide) join_10160_10319_to_16384 join_10320_10479_to_16384

private theorem join_9792_10479_to_16384 : census 9792 10479=0 :=
  combine 9792 10159 10479 0 0 (by decide) (by decide) join_9792_10159_to_16384 join_10160_10479_to_16384

private theorem join_8640_10479_to_16384 : census 8640 10479=0 :=
  combine 8640 9791 10479 0 0 (by decide) (by decide) join_8640_9791_to_16384 join_9792_10479_to_16384

private theorem join_10480_10543_to_16384 : census 10480 10543=0 :=
  combine 10480 10511 10543 0 0 (by decide) (by decide) zero_10480_10511 zero_10512_10543

private theorem join_10544_10607_to_16384 : census 10544 10607=0 :=
  combine 10544 10575 10607 0 0 (by decide) (by decide) zero_10544_10575 zero_10576_10607

private theorem join_10480_10607_to_16384 : census 10480 10607=0 :=
  combine 10480 10543 10607 0 0 (by decide) (by decide) join_10480_10543_to_16384 join_10544_10607_to_16384

private theorem join_10608_10671_to_16384 : census 10608 10671=0 :=
  combine 10608 10639 10671 0 0 (by decide) (by decide) zero_10608_10639 zero_10640_10671

private theorem join_10704_10767_to_16384 : census 10704 10767=0 :=
  combine 10704 10735 10767 0 0 (by decide) (by decide) zero_10704_10735 zero_10736_10767

private theorem join_10672_10767_to_16384 : census 10672 10767=0 :=
  combine 10672 10703 10767 0 0 (by decide) (by decide) zero_10672_10703 join_10704_10767_to_16384

private theorem join_10608_10767_to_16384 : census 10608 10767=0 :=
  combine 10608 10671 10767 0 0 (by decide) (by decide) join_10608_10671_to_16384 join_10672_10767_to_16384

private theorem join_10480_10767_to_16384 : census 10480 10767=0 :=
  combine 10480 10607 10767 0 0 (by decide) (by decide) join_10480_10607_to_16384 join_10608_10767_to_16384

private theorem join_10768_10831_to_16384 : census 10768 10831=0 :=
  combine 10768 10799 10831 0 0 (by decide) (by decide) zero_10768_10799 zero_10800_10831

private theorem join_10832_10895_to_16384 : census 10832 10895=0 :=
  combine 10832 10863 10895 0 0 (by decide) (by decide) zero_10832_10863 zero_10864_10895

private theorem join_10768_10895_to_16384 : census 10768 10895=0 :=
  combine 10768 10831 10895 0 0 (by decide) (by decide) join_10768_10831_to_16384 join_10832_10895_to_16384

private theorem join_10896_10959_to_16384 : census 10896 10959=0 :=
  combine 10896 10927 10959 0 0 (by decide) (by decide) zero_10896_10927 zero_10928_10959

private theorem join_10992_11055_to_16384 : census 10992 11055=0 :=
  combine 10992 11023 11055 0 0 (by decide) (by decide) zero_10992_11023 zero_11024_11055

private theorem join_10960_11055_to_16384 : census 10960 11055=0 :=
  combine 10960 10991 11055 0 0 (by decide) (by decide) zero_10960_10991 join_10992_11055_to_16384

private theorem join_10896_11055_to_16384 : census 10896 11055=0 :=
  combine 10896 10959 11055 0 0 (by decide) (by decide) join_10896_10959_to_16384 join_10960_11055_to_16384

private theorem join_10768_11055_to_16384 : census 10768 11055=0 :=
  combine 10768 10895 11055 0 0 (by decide) (by decide) join_10768_10895_to_16384 join_10896_11055_to_16384

private theorem join_10480_11055_to_16384 : census 10480 11055=0 :=
  combine 10480 10767 11055 0 0 (by decide) (by decide) join_10480_10767_to_16384 join_10768_11055_to_16384

private theorem join_11056_11119_to_16384 : census 11056 11119=0 :=
  combine 11056 11087 11119 0 0 (by decide) (by decide) zero_11056_11087 zero_11088_11119

private theorem join_11120_11183_to_16384 : census 11120 11183=0 :=
  combine 11120 11151 11183 0 0 (by decide) (by decide) zero_11120_11151 zero_11152_11183

private theorem join_11056_11183_to_16384 : census 11056 11183=0 :=
  combine 11056 11119 11183 0 0 (by decide) (by decide) join_11056_11119_to_16384 join_11120_11183_to_16384

private theorem join_11184_11247_to_16384 : census 11184 11247=0 :=
  combine 11184 11215 11247 0 0 (by decide) (by decide) zero_11184_11215 zero_11216_11247

private theorem join_11280_11343_to_16384 : census 11280 11343=0 :=
  combine 11280 11311 11343 0 0 (by decide) (by decide) zero_11280_11311 zero_11312_11343

private theorem join_11248_11343_to_16384 : census 11248 11343=0 :=
  combine 11248 11279 11343 0 0 (by decide) (by decide) zero_11248_11279 join_11280_11343_to_16384

private theorem join_11184_11343_to_16384 : census 11184 11343=0 :=
  combine 11184 11247 11343 0 0 (by decide) (by decide) join_11184_11247_to_16384 join_11248_11343_to_16384

private theorem join_11056_11343_to_16384 : census 11056 11343=0 :=
  combine 11056 11183 11343 0 0 (by decide) (by decide) join_11056_11183_to_16384 join_11184_11343_to_16384

private theorem join_11344_11407_to_16384 : census 11344 11407=0 :=
  combine 11344 11375 11407 0 0 (by decide) (by decide) zero_11344_11375 zero_11376_11407

private theorem join_11440_11503_to_16384 : census 11440 11503=0 :=
  combine 11440 11471 11503 0 0 (by decide) (by decide) zero_11440_11471 zero_11472_11503

private theorem join_11408_11503_to_16384 : census 11408 11503=0 :=
  combine 11408 11439 11503 0 0 (by decide) (by decide) zero_11408_11439 join_11440_11503_to_16384

private theorem join_11344_11503_to_16384 : census 11344 11503=0 :=
  combine 11344 11407 11503 0 0 (by decide) (by decide) join_11344_11407_to_16384 join_11408_11503_to_16384

private theorem join_11504_11567_to_16384 : census 11504 11567=0 :=
  combine 11504 11535 11567 0 0 (by decide) (by decide) zero_11504_11535 zero_11536_11567

private theorem join_11600_11663_to_16384 : census 11600 11663=0 :=
  combine 11600 11631 11663 0 0 (by decide) (by decide) zero_11600_11631 zero_11632_11663

private theorem join_11568_11663_to_16384 : census 11568 11663=0 :=
  combine 11568 11599 11663 0 0 (by decide) (by decide) zero_11568_11599 join_11600_11663_to_16384

private theorem join_11504_11663_to_16384 : census 11504 11663=0 :=
  combine 11504 11567 11663 0 0 (by decide) (by decide) join_11504_11567_to_16384 join_11568_11663_to_16384

private theorem join_11344_11663_to_16384 : census 11344 11663=0 :=
  combine 11344 11503 11663 0 0 (by decide) (by decide) join_11344_11503_to_16384 join_11504_11663_to_16384

private theorem join_11056_11663_to_16384 : census 11056 11663=0 :=
  combine 11056 11343 11663 0 0 (by decide) (by decide) join_11056_11343_to_16384 join_11344_11663_to_16384

private theorem join_10480_11663_to_16384 : census 10480 11663=0 :=
  combine 10480 11055 11663 0 0 (by decide) (by decide) join_10480_11055_to_16384 join_11056_11663_to_16384

private theorem join_8640_11663_to_16384 : census 8640 11663=0 :=
  combine 8640 10479 11663 0 0 (by decide) (by decide) join_8640_10479_to_16384 join_10480_11663_to_16384

private theorem join_4076_11663_to_16384 : census 4076 11663=0 :=
  combine 4076 8639 11663 0 0 (by decide) (by decide) join_4076_8639_to_16384 join_8640_11663_to_16384

private theorem join_11664_11727_to_16384 : census 11664 11727=0 :=
  combine 11664 11695 11727 0 0 (by decide) (by decide) zero_11664_11695 zero_11696_11727

private theorem join_11728_11791_to_16384 : census 11728 11791=0 :=
  combine 11728 11759 11791 0 0 (by decide) (by decide) zero_11728_11759 zero_11760_11791

private theorem join_11664_11791_to_16384 : census 11664 11791=0 :=
  combine 11664 11727 11791 0 0 (by decide) (by decide) join_11664_11727_to_16384 join_11728_11791_to_16384

private theorem join_11792_11855_to_16384 : census 11792 11855=0 :=
  combine 11792 11823 11855 0 0 (by decide) (by decide) zero_11792_11823 zero_11824_11855

private theorem join_11888_11951_to_16384 : census 11888 11951=0 :=
  combine 11888 11919 11951 0 0 (by decide) (by decide) zero_11888_11919 zero_11920_11951

private theorem join_11856_11951_to_16384 : census 11856 11951=0 :=
  combine 11856 11887 11951 0 0 (by decide) (by decide) zero_11856_11887 join_11888_11951_to_16384

private theorem join_11792_11951_to_16384 : census 11792 11951=0 :=
  combine 11792 11855 11951 0 0 (by decide) (by decide) join_11792_11855_to_16384 join_11856_11951_to_16384

private theorem join_11664_11951_to_16384 : census 11664 11951=0 :=
  combine 11664 11791 11951 0 0 (by decide) (by decide) join_11664_11791_to_16384 join_11792_11951_to_16384

private theorem join_11952_12015_to_16384 : census 11952 12015=0 :=
  combine 11952 11983 12015 0 0 (by decide) (by decide) zero_11952_11983 zero_11984_12015

private theorem join_12016_12079_to_16384 : census 12016 12079=0 :=
  combine 12016 12047 12079 0 0 (by decide) (by decide) zero_12016_12047 zero_12048_12079

private theorem join_11952_12079_to_16384 : census 11952 12079=0 :=
  combine 11952 12015 12079 0 0 (by decide) (by decide) join_11952_12015_to_16384 join_12016_12079_to_16384

private theorem join_12080_12143_to_16384 : census 12080 12143=0 :=
  combine 12080 12111 12143 0 0 (by decide) (by decide) zero_12080_12111 zero_12112_12143

private theorem join_12176_12239_to_16384 : census 12176 12239=0 :=
  combine 12176 12207 12239 0 0 (by decide) (by decide) zero_12176_12207 zero_12208_12239

private theorem join_12144_12239_to_16384 : census 12144 12239=0 :=
  combine 12144 12175 12239 0 0 (by decide) (by decide) zero_12144_12175 join_12176_12239_to_16384

private theorem join_12080_12239_to_16384 : census 12080 12239=0 :=
  combine 12080 12143 12239 0 0 (by decide) (by decide) join_12080_12143_to_16384 join_12144_12239_to_16384

private theorem join_11952_12239_to_16384 : census 11952 12239=0 :=
  combine 11952 12079 12239 0 0 (by decide) (by decide) join_11952_12079_to_16384 join_12080_12239_to_16384

private theorem join_11664_12239_to_16384 : census 11664 12239=0 :=
  combine 11664 11951 12239 0 0 (by decide) (by decide) join_11664_11951_to_16384 join_11952_12239_to_16384

private theorem join_12240_12303_to_16384 : census 12240 12303=0 :=
  combine 12240 12271 12303 0 0 (by decide) (by decide) zero_12240_12271 zero_12272_12303

private theorem join_12304_12367_to_16384 : census 12304 12367=0 :=
  combine 12304 12335 12367 0 0 (by decide) (by decide) zero_12304_12335 zero_12336_12367

private theorem join_12240_12367_to_16384 : census 12240 12367=0 :=
  combine 12240 12303 12367 0 0 (by decide) (by decide) join_12240_12303_to_16384 join_12304_12367_to_16384

private theorem join_12368_12431_to_16384 : census 12368 12431=0 :=
  combine 12368 12399 12431 0 0 (by decide) (by decide) zero_12368_12399 zero_12400_12431

private theorem join_12464_12527_to_16384 : census 12464 12527=0 :=
  combine 12464 12495 12527 0 0 (by decide) (by decide) zero_12464_12495 zero_12496_12527

private theorem join_12432_12527_to_16384 : census 12432 12527=0 :=
  combine 12432 12463 12527 0 0 (by decide) (by decide) zero_12432_12463 join_12464_12527_to_16384

private theorem join_12368_12527_to_16384 : census 12368 12527=0 :=
  combine 12368 12431 12527 0 0 (by decide) (by decide) join_12368_12431_to_16384 join_12432_12527_to_16384

private theorem join_12240_12527_to_16384 : census 12240 12527=0 :=
  combine 12240 12367 12527 0 0 (by decide) (by decide) join_12240_12367_to_16384 join_12368_12527_to_16384

private theorem join_12528_12591_to_16384 : census 12528 12591=0 :=
  combine 12528 12559 12591 0 0 (by decide) (by decide) zero_12528_12559 zero_12560_12591

private theorem join_12624_12687_to_16384 : census 12624 12687=0 :=
  combine 12624 12655 12687 0 0 (by decide) (by decide) zero_12624_12655 zero_12656_12687

private theorem join_12592_12687_to_16384 : census 12592 12687=0 :=
  combine 12592 12623 12687 0 0 (by decide) (by decide) zero_12592_12623 join_12624_12687_to_16384

private theorem join_12528_12687_to_16384 : census 12528 12687=0 :=
  combine 12528 12591 12687 0 0 (by decide) (by decide) join_12528_12591_to_16384 join_12592_12687_to_16384

private theorem join_12688_12751_to_16384 : census 12688 12751=0 :=
  combine 12688 12719 12751 0 0 (by decide) (by decide) zero_12688_12719 zero_12720_12751

private theorem join_12784_12847_to_16384 : census 12784 12847=0 :=
  combine 12784 12815 12847 0 0 (by decide) (by decide) zero_12784_12815 zero_12816_12847

private theorem join_12752_12847_to_16384 : census 12752 12847=0 :=
  combine 12752 12783 12847 0 0 (by decide) (by decide) zero_12752_12783 join_12784_12847_to_16384

private theorem join_12688_12847_to_16384 : census 12688 12847=0 :=
  combine 12688 12751 12847 0 0 (by decide) (by decide) join_12688_12751_to_16384 join_12752_12847_to_16384

private theorem join_12528_12847_to_16384 : census 12528 12847=0 :=
  combine 12528 12687 12847 0 0 (by decide) (by decide) join_12528_12687_to_16384 join_12688_12847_to_16384

private theorem join_12240_12847_to_16384 : census 12240 12847=0 :=
  combine 12240 12527 12847 0 0 (by decide) (by decide) join_12240_12527_to_16384 join_12528_12847_to_16384

private theorem join_11664_12847_to_16384 : census 11664 12847=0 :=
  combine 11664 12239 12847 0 0 (by decide) (by decide) join_11664_12239_to_16384 join_12240_12847_to_16384

private theorem join_12848_12911_to_16384 : census 12848 12911=0 :=
  combine 12848 12879 12911 0 0 (by decide) (by decide) zero_12848_12879 zero_12880_12911

private theorem join_12912_12975_to_16384 : census 12912 12975=0 :=
  combine 12912 12943 12975 0 0 (by decide) (by decide) zero_12912_12943 zero_12944_12975

private theorem join_12848_12975_to_16384 : census 12848 12975=0 :=
  combine 12848 12911 12975 0 0 (by decide) (by decide) join_12848_12911_to_16384 join_12912_12975_to_16384

private theorem join_12976_13039_to_16384 : census 12976 13039=0 :=
  combine 12976 13007 13039 0 0 (by decide) (by decide) zero_12976_13007 zero_13008_13039

private theorem join_13072_13135_to_16384 : census 13072 13135=0 :=
  combine 13072 13103 13135 0 0 (by decide) (by decide) zero_13072_13103 zero_13104_13135

private theorem join_13040_13135_to_16384 : census 13040 13135=0 :=
  combine 13040 13071 13135 0 0 (by decide) (by decide) zero_13040_13071 join_13072_13135_to_16384

private theorem join_12976_13135_to_16384 : census 12976 13135=0 :=
  combine 12976 13039 13135 0 0 (by decide) (by decide) join_12976_13039_to_16384 join_13040_13135_to_16384

private theorem join_12848_13135_to_16384 : census 12848 13135=0 :=
  combine 12848 12975 13135 0 0 (by decide) (by decide) join_12848_12975_to_16384 join_12976_13135_to_16384

private theorem join_13136_13199_to_16384 : census 13136 13199=0 :=
  combine 13136 13167 13199 0 0 (by decide) (by decide) zero_13136_13167 zero_13168_13199

private theorem join_13200_13263_to_16384 : census 13200 13263=0 :=
  combine 13200 13231 13263 0 0 (by decide) (by decide) zero_13200_13231 zero_13232_13263

private theorem join_13136_13263_to_16384 : census 13136 13263=0 :=
  combine 13136 13199 13263 0 0 (by decide) (by decide) join_13136_13199_to_16384 join_13200_13263_to_16384

private theorem join_13264_13327_to_16384 : census 13264 13327=0 :=
  combine 13264 13295 13327 0 0 (by decide) (by decide) zero_13264_13295 zero_13296_13327

private theorem join_13360_13423_to_16384 : census 13360 13423=0 :=
  combine 13360 13391 13423 0 0 (by decide) (by decide) zero_13360_13391 zero_13392_13423

private theorem join_13328_13423_to_16384 : census 13328 13423=0 :=
  combine 13328 13359 13423 0 0 (by decide) (by decide) zero_13328_13359 join_13360_13423_to_16384

private theorem join_13264_13423_to_16384 : census 13264 13423=0 :=
  combine 13264 13327 13423 0 0 (by decide) (by decide) join_13264_13327_to_16384 join_13328_13423_to_16384

private theorem join_13136_13423_to_16384 : census 13136 13423=0 :=
  combine 13136 13263 13423 0 0 (by decide) (by decide) join_13136_13263_to_16384 join_13264_13423_to_16384

private theorem join_12848_13423_to_16384 : census 12848 13423=0 :=
  combine 12848 13135 13423 0 0 (by decide) (by decide) join_12848_13135_to_16384 join_13136_13423_to_16384

private theorem join_13424_13487_to_16384 : census 13424 13487=0 :=
  combine 13424 13455 13487 0 0 (by decide) (by decide) zero_13424_13455 zero_13456_13487

private theorem join_13488_13551_to_16384 : census 13488 13551=0 :=
  combine 13488 13519 13551 0 0 (by decide) (by decide) zero_13488_13519 zero_13520_13551

private theorem join_13424_13551_to_16384 : census 13424 13551=0 :=
  combine 13424 13487 13551 0 0 (by decide) (by decide) join_13424_13487_to_16384 join_13488_13551_to_16384

private theorem join_13552_13615_to_16384 : census 13552 13615=0 :=
  combine 13552 13583 13615 0 0 (by decide) (by decide) zero_13552_13583 zero_13584_13615

private theorem join_13648_13711_to_16384 : census 13648 13711=0 :=
  combine 13648 13679 13711 0 0 (by decide) (by decide) zero_13648_13679 zero_13680_13711

private theorem join_13616_13711_to_16384 : census 13616 13711=0 :=
  combine 13616 13647 13711 0 0 (by decide) (by decide) zero_13616_13647 join_13648_13711_to_16384

private theorem join_13552_13711_to_16384 : census 13552 13711=0 :=
  combine 13552 13615 13711 0 0 (by decide) (by decide) join_13552_13615_to_16384 join_13616_13711_to_16384

private theorem join_13424_13711_to_16384 : census 13424 13711=0 :=
  combine 13424 13551 13711 0 0 (by decide) (by decide) join_13424_13551_to_16384 join_13552_13711_to_16384

private theorem join_13712_13775_to_16384 : census 13712 13775=0 :=
  combine 13712 13743 13775 0 0 (by decide) (by decide) zero_13712_13743 zero_13744_13775

private theorem join_13808_13871_to_16384 : census 13808 13871=0 :=
  combine 13808 13839 13871 0 0 (by decide) (by decide) zero_13808_13839 zero_13840_13871

private theorem join_13776_13871_to_16384 : census 13776 13871=0 :=
  combine 13776 13807 13871 0 0 (by decide) (by decide) zero_13776_13807 join_13808_13871_to_16384

private theorem join_13712_13871_to_16384 : census 13712 13871=0 :=
  combine 13712 13775 13871 0 0 (by decide) (by decide) join_13712_13775_to_16384 join_13776_13871_to_16384

private theorem join_13872_13935_to_16384 : census 13872 13935=0 :=
  combine 13872 13903 13935 0 0 (by decide) (by decide) zero_13872_13903 zero_13904_13935

private theorem join_13968_14031_to_16384 : census 13968 14031=0 :=
  combine 13968 13999 14031 0 0 (by decide) (by decide) zero_13968_13999 zero_14000_14031

private theorem join_13936_14031_to_16384 : census 13936 14031=0 :=
  combine 13936 13967 14031 0 0 (by decide) (by decide) zero_13936_13967 join_13968_14031_to_16384

private theorem join_13872_14031_to_16384 : census 13872 14031=0 :=
  combine 13872 13935 14031 0 0 (by decide) (by decide) join_13872_13935_to_16384 join_13936_14031_to_16384

private theorem join_13712_14031_to_16384 : census 13712 14031=0 :=
  combine 13712 13871 14031 0 0 (by decide) (by decide) join_13712_13871_to_16384 join_13872_14031_to_16384

private theorem join_13424_14031_to_16384 : census 13424 14031=0 :=
  combine 13424 13711 14031 0 0 (by decide) (by decide) join_13424_13711_to_16384 join_13712_14031_to_16384

private theorem join_12848_14031_to_16384 : census 12848 14031=0 :=
  combine 12848 13423 14031 0 0 (by decide) (by decide) join_12848_13423_to_16384 join_13424_14031_to_16384

private theorem join_11664_14031_to_16384 : census 11664 14031=0 :=
  combine 11664 12847 14031 0 0 (by decide) (by decide) join_11664_12847_to_16384 join_12848_14031_to_16384

private theorem join_14032_14095_to_16384 : census 14032 14095=0 :=
  combine 14032 14063 14095 0 0 (by decide) (by decide) zero_14032_14063 zero_14064_14095

private theorem join_14096_14159_to_16384 : census 14096 14159=0 :=
  combine 14096 14127 14159 0 0 (by decide) (by decide) zero_14096_14127 zero_14128_14159

private theorem join_14032_14159_to_16384 : census 14032 14159=0 :=
  combine 14032 14095 14159 0 0 (by decide) (by decide) join_14032_14095_to_16384 join_14096_14159_to_16384

private theorem join_14160_14223_to_16384 : census 14160 14223=0 :=
  combine 14160 14191 14223 0 0 (by decide) (by decide) zero_14160_14191 zero_14192_14223

private theorem join_14256_14319_to_16384 : census 14256 14319=0 :=
  combine 14256 14287 14319 0 0 (by decide) (by decide) zero_14256_14287 zero_14288_14319

private theorem join_14224_14319_to_16384 : census 14224 14319=0 :=
  combine 14224 14255 14319 0 0 (by decide) (by decide) zero_14224_14255 join_14256_14319_to_16384

private theorem join_14160_14319_to_16384 : census 14160 14319=0 :=
  combine 14160 14223 14319 0 0 (by decide) (by decide) join_14160_14223_to_16384 join_14224_14319_to_16384

private theorem join_14032_14319_to_16384 : census 14032 14319=0 :=
  combine 14032 14159 14319 0 0 (by decide) (by decide) join_14032_14159_to_16384 join_14160_14319_to_16384

private theorem join_14320_14383_to_16384 : census 14320 14383=0 :=
  combine 14320 14351 14383 0 0 (by decide) (by decide) zero_14320_14351 zero_14352_14383

private theorem join_14384_14447_to_16384 : census 14384 14447=0 :=
  combine 14384 14415 14447 0 0 (by decide) (by decide) zero_14384_14415 zero_14416_14447

private theorem join_14320_14447_to_16384 : census 14320 14447=0 :=
  combine 14320 14383 14447 0 0 (by decide) (by decide) join_14320_14383_to_16384 join_14384_14447_to_16384

private theorem join_14448_14511_to_16384 : census 14448 14511=0 :=
  combine 14448 14479 14511 0 0 (by decide) (by decide) zero_14448_14479 zero_14480_14511

private theorem join_14544_14607_to_16384 : census 14544 14607=0 :=
  combine 14544 14575 14607 0 0 (by decide) (by decide) zero_14544_14575 zero_14576_14607

private theorem join_14512_14607_to_16384 : census 14512 14607=0 :=
  combine 14512 14543 14607 0 0 (by decide) (by decide) zero_14512_14543 join_14544_14607_to_16384

private theorem join_14448_14607_to_16384 : census 14448 14607=0 :=
  combine 14448 14511 14607 0 0 (by decide) (by decide) join_14448_14511_to_16384 join_14512_14607_to_16384

private theorem join_14320_14607_to_16384 : census 14320 14607=0 :=
  combine 14320 14447 14607 0 0 (by decide) (by decide) join_14320_14447_to_16384 join_14448_14607_to_16384

private theorem join_14032_14607_to_16384 : census 14032 14607=0 :=
  combine 14032 14319 14607 0 0 (by decide) (by decide) join_14032_14319_to_16384 join_14320_14607_to_16384

private theorem join_14608_14671_to_16384 : census 14608 14671=0 :=
  combine 14608 14639 14671 0 0 (by decide) (by decide) zero_14608_14639 zero_14640_14671

private theorem join_14672_14735_to_16384 : census 14672 14735=0 :=
  combine 14672 14703 14735 0 0 (by decide) (by decide) zero_14672_14703 zero_14704_14735

private theorem join_14608_14735_to_16384 : census 14608 14735=0 :=
  combine 14608 14671 14735 0 0 (by decide) (by decide) join_14608_14671_to_16384 join_14672_14735_to_16384

private theorem join_14736_14799_to_16384 : census 14736 14799=0 :=
  combine 14736 14767 14799 0 0 (by decide) (by decide) zero_14736_14767 zero_14768_14799

private theorem join_14832_14895_to_16384 : census 14832 14895=0 :=
  combine 14832 14863 14895 0 0 (by decide) (by decide) zero_14832_14863 zero_14864_14895

private theorem join_14800_14895_to_16384 : census 14800 14895=0 :=
  combine 14800 14831 14895 0 0 (by decide) (by decide) zero_14800_14831 join_14832_14895_to_16384

private theorem join_14736_14895_to_16384 : census 14736 14895=0 :=
  combine 14736 14799 14895 0 0 (by decide) (by decide) join_14736_14799_to_16384 join_14800_14895_to_16384

private theorem join_14608_14895_to_16384 : census 14608 14895=0 :=
  combine 14608 14735 14895 0 0 (by decide) (by decide) join_14608_14735_to_16384 join_14736_14895_to_16384

private theorem join_14896_14959_to_16384 : census 14896 14959=0 :=
  combine 14896 14927 14959 0 0 (by decide) (by decide) zero_14896_14927 zero_14928_14959

private theorem join_14992_15055_to_16384 : census 14992 15055=0 :=
  combine 14992 15023 15055 0 0 (by decide) (by decide) zero_14992_15023 zero_15024_15055

private theorem join_14960_15055_to_16384 : census 14960 15055=0 :=
  combine 14960 14991 15055 0 0 (by decide) (by decide) zero_14960_14991 join_14992_15055_to_16384

private theorem join_14896_15055_to_16384 : census 14896 15055=0 :=
  combine 14896 14959 15055 0 0 (by decide) (by decide) join_14896_14959_to_16384 join_14960_15055_to_16384

private theorem join_15056_15119_to_16384 : census 15056 15119=0 :=
  combine 15056 15087 15119 0 0 (by decide) (by decide) zero_15056_15087 zero_15088_15119

private theorem join_15152_15215_to_16384 : census 15152 15215=0 :=
  combine 15152 15183 15215 0 0 (by decide) (by decide) zero_15152_15183 zero_15184_15215

private theorem join_15120_15215_to_16384 : census 15120 15215=0 :=
  combine 15120 15151 15215 0 0 (by decide) (by decide) zero_15120_15151 join_15152_15215_to_16384

private theorem join_15056_15215_to_16384 : census 15056 15215=0 :=
  combine 15056 15119 15215 0 0 (by decide) (by decide) join_15056_15119_to_16384 join_15120_15215_to_16384

private theorem join_14896_15215_to_16384 : census 14896 15215=0 :=
  combine 14896 15055 15215 0 0 (by decide) (by decide) join_14896_15055_to_16384 join_15056_15215_to_16384

private theorem join_14608_15215_to_16384 : census 14608 15215=0 :=
  combine 14608 14895 15215 0 0 (by decide) (by decide) join_14608_14895_to_16384 join_14896_15215_to_16384

private theorem join_14032_15215_to_16384 : census 14032 15215=0 :=
  combine 14032 14607 15215 0 0 (by decide) (by decide) join_14032_14607_to_16384 join_14608_15215_to_16384

private theorem join_15216_15279_to_16384 : census 15216 15279=0 :=
  combine 15216 15247 15279 0 0 (by decide) (by decide) zero_15216_15247 zero_15248_15279

private theorem join_15280_15343_to_16384 : census 15280 15343=0 :=
  combine 15280 15311 15343 0 0 (by decide) (by decide) zero_15280_15311 zero_15312_15343

private theorem join_15216_15343_to_16384 : census 15216 15343=0 :=
  combine 15216 15279 15343 0 0 (by decide) (by decide) join_15216_15279_to_16384 join_15280_15343_to_16384

private theorem join_15344_15407_to_16384 : census 15344 15407=0 :=
  combine 15344 15375 15407 0 0 (by decide) (by decide) zero_15344_15375 zero_15376_15407

private theorem join_15440_15503_to_16384 : census 15440 15503=0 :=
  combine 15440 15471 15503 0 0 (by decide) (by decide) zero_15440_15471 zero_15472_15503

private theorem join_15408_15503_to_16384 : census 15408 15503=0 :=
  combine 15408 15439 15503 0 0 (by decide) (by decide) zero_15408_15439 join_15440_15503_to_16384

private theorem join_15344_15503_to_16384 : census 15344 15503=0 :=
  combine 15344 15407 15503 0 0 (by decide) (by decide) join_15344_15407_to_16384 join_15408_15503_to_16384

private theorem join_15216_15503_to_16384 : census 15216 15503=0 :=
  combine 15216 15343 15503 0 0 (by decide) (by decide) join_15216_15343_to_16384 join_15344_15503_to_16384

private theorem join_15504_15567_to_16384 : census 15504 15567=0 :=
  combine 15504 15535 15567 0 0 (by decide) (by decide) zero_15504_15535 zero_15536_15567

private theorem join_15568_15631_to_16384 : census 15568 15631=0 :=
  combine 15568 15599 15631 0 0 (by decide) (by decide) zero_15568_15599 zero_15600_15631

private theorem join_15504_15631_to_16384 : census 15504 15631=0 :=
  combine 15504 15567 15631 0 0 (by decide) (by decide) join_15504_15567_to_16384 join_15568_15631_to_16384

private theorem join_15632_15695_to_16384 : census 15632 15695=0 :=
  combine 15632 15663 15695 0 0 (by decide) (by decide) zero_15632_15663 zero_15664_15695

private theorem join_15728_15791_to_16384 : census 15728 15791=0 :=
  combine 15728 15759 15791 0 0 (by decide) (by decide) zero_15728_15759 zero_15760_15791

private theorem join_15696_15791_to_16384 : census 15696 15791=0 :=
  combine 15696 15727 15791 0 0 (by decide) (by decide) zero_15696_15727 join_15728_15791_to_16384

private theorem join_15632_15791_to_16384 : census 15632 15791=0 :=
  combine 15632 15695 15791 0 0 (by decide) (by decide) join_15632_15695_to_16384 join_15696_15791_to_16384

private theorem join_15504_15791_to_16384 : census 15504 15791=0 :=
  combine 15504 15631 15791 0 0 (by decide) (by decide) join_15504_15631_to_16384 join_15632_15791_to_16384

private theorem join_15216_15791_to_16384 : census 15216 15791=0 :=
  combine 15216 15503 15791 0 0 (by decide) (by decide) join_15216_15503_to_16384 join_15504_15791_to_16384

private theorem join_15792_15855_to_16384 : census 15792 15855=0 :=
  combine 15792 15823 15855 0 0 (by decide) (by decide) zero_15792_15823 zero_15824_15855

private theorem join_15856_15919_to_16384 : census 15856 15919=0 :=
  combine 15856 15887 15919 0 0 (by decide) (by decide) zero_15856_15887 zero_15888_15919

private theorem join_15792_15919_to_16384 : census 15792 15919=0 :=
  combine 15792 15855 15919 0 0 (by decide) (by decide) join_15792_15855_to_16384 join_15856_15919_to_16384

private theorem join_15920_15983_to_16384 : census 15920 15983=0 :=
  combine 15920 15951 15983 0 0 (by decide) (by decide) zero_15920_15951 zero_15952_15983

private theorem join_16016_16079_to_16384 : census 16016 16079=0 :=
  combine 16016 16047 16079 0 0 (by decide) (by decide) zero_16016_16047 zero_16048_16079

private theorem join_15984_16079_to_16384 : census 15984 16079=0 :=
  combine 15984 16015 16079 0 0 (by decide) (by decide) zero_15984_16015 join_16016_16079_to_16384

private theorem join_15920_16079_to_16384 : census 15920 16079=0 :=
  combine 15920 15983 16079 0 0 (by decide) (by decide) join_15920_15983_to_16384 join_15984_16079_to_16384

private theorem join_15792_16079_to_16384 : census 15792 16079=0 :=
  combine 15792 15919 16079 0 0 (by decide) (by decide) join_15792_15919_to_16384 join_15920_16079_to_16384

private theorem join_16080_16143_to_16384 : census 16080 16143=0 :=
  combine 16080 16111 16143 0 0 (by decide) (by decide) zero_16080_16111 zero_16112_16143

private theorem join_16176_16239_to_16384 : census 16176 16239=0 :=
  combine 16176 16207 16239 0 0 (by decide) (by decide) zero_16176_16207 zero_16208_16239

private theorem join_16144_16239_to_16384 : census 16144 16239=0 :=
  combine 16144 16175 16239 0 0 (by decide) (by decide) zero_16144_16175 join_16176_16239_to_16384

private theorem join_16080_16239_to_16384 : census 16080 16239=0 :=
  combine 16080 16143 16239 0 0 (by decide) (by decide) join_16080_16143_to_16384 join_16144_16239_to_16384

private theorem join_16240_16303_to_16384 : census 16240 16303=0 :=
  combine 16240 16271 16303 0 0 (by decide) (by decide) zero_16240_16271 zero_16272_16303

private theorem join_16336_16384_to_16384 : census 16336 16384=0 :=
  combine 16336 16367 16384 0 0 (by decide) (by decide) zero_16336_16367 zero_16368_16384

private theorem join_16304_16384_to_16384 : census 16304 16384=0 :=
  combine 16304 16335 16384 0 0 (by decide) (by decide) zero_16304_16335 join_16336_16384_to_16384

private theorem join_16240_16384_to_16384 : census 16240 16384=0 :=
  combine 16240 16303 16384 0 0 (by decide) (by decide) join_16240_16303_to_16384 join_16304_16384_to_16384

private theorem join_16080_16384_to_16384 : census 16080 16384=0 :=
  combine 16080 16239 16384 0 0 (by decide) (by decide) join_16080_16239_to_16384 join_16240_16384_to_16384

private theorem join_15792_16384_to_16384 : census 15792 16384=0 :=
  combine 15792 16079 16384 0 0 (by decide) (by decide) join_15792_16079_to_16384 join_16080_16384_to_16384

private theorem join_15216_16384_to_16384 : census 15216 16384=0 :=
  combine 15216 15791 16384 0 0 (by decide) (by decide) join_15216_15791_to_16384 join_15792_16384_to_16384

private theorem join_14032_16384_to_16384 : census 14032 16384=0 :=
  combine 14032 15215 16384 0 0 (by decide) (by decide) join_14032_15215_to_16384 join_15216_16384_to_16384

private theorem join_11664_16384_to_16384 : census 11664 16384=0 :=
  combine 11664 14031 16384 0 0 (by decide) (by decide) join_11664_14031_to_16384 join_14032_16384_to_16384

private theorem join_4076_16384_to_16384 : census 4076 16384=0 :=
  combine 4076 11663 16384 0 0 (by decide) (by decide) join_4076_11663_to_16384 join_11664_16384_to_16384

theorem no_terms_through_16384 (n : ℕ) (lo : 4075<n) (hi : n≤16384) :
    ¬OMA.S_oeis_a223734.IsTerm n :=
  empty_interval 4076 16384 join_4076_16384_to_16384 n lo hi

theorem greatest_through_16384 :
    IsGreatest {n : ℕ | n≤16384 ∧ OMA.S_oeis_a223734.IsTerm n} 4075 := by
  refine ⟨⟨by decide,endpoint_term⟩,?_⟩
  intro n hn
  obtain ⟨hi,term⟩ := hn
  by_contra! above
  exact no_terms_through_16384 n above hi term

end ThreeSquareRanges
