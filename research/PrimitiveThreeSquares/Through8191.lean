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

/-! The greatest A223734 term among the integers through 8191. -/

namespace ThreeSquareRanges

private theorem join_4076_4203_to_8191 : census 4076 4203=0 :=
  combine 4076 4139 4203 0 0 (by decide) (by decide) zero_4076_4139 zero_4140_4203

private theorem join_4204_4331_to_8191 : census 4204 4331=0 :=
  combine 4204 4267 4331 0 0 (by decide) (by decide) zero_4204_4267 zero_4268_4331

private theorem join_4076_4331_to_8191 : census 4076 4331=0 :=
  combine 4076 4203 4331 0 0 (by decide) (by decide) join_4076_4203_to_8191 join_4204_4331_to_8191

private theorem join_4332_4459_to_8191 : census 4332 4459=0 :=
  combine 4332 4395 4459 0 0 (by decide) (by decide) zero_4332_4395 zero_4396_4459

private theorem join_4460_4587_to_8191 : census 4460 4587=0 :=
  combine 4460 4523 4587 0 0 (by decide) (by decide) zero_4460_4523 zero_4524_4587

private theorem join_4332_4587_to_8191 : census 4332 4587=0 :=
  combine 4332 4459 4587 0 0 (by decide) (by decide) join_4332_4459_to_8191 join_4460_4587_to_8191

private theorem join_4076_4587_to_8191 : census 4076 4587=0 :=
  combine 4076 4331 4587 0 0 (by decide) (by decide) join_4076_4331_to_8191 join_4332_4587_to_8191

private theorem join_4588_4715_to_8191 : census 4588 4715=0 :=
  combine 4588 4651 4715 0 0 (by decide) (by decide) zero_4588_4651 zero_4652_4715

private theorem join_4716_4843_to_8191 : census 4716 4843=0 :=
  combine 4716 4779 4843 0 0 (by decide) (by decide) zero_4716_4779 zero_4780_4843

private theorem join_4588_4843_to_8191 : census 4588 4843=0 :=
  combine 4588 4715 4843 0 0 (by decide) (by decide) join_4588_4715_to_8191 join_4716_4843_to_8191

private theorem join_4844_4971_to_8191 : census 4844 4971=0 :=
  combine 4844 4907 4971 0 0 (by decide) (by decide) zero_4844_4907 zero_4908_4971

private theorem join_4972_5099_to_8191 : census 4972 5099=0 :=
  combine 4972 5035 5099 0 0 (by decide) (by decide) zero_4972_5035 zero_5036_5099

private theorem join_4844_5099_to_8191 : census 4844 5099=0 :=
  combine 4844 4971 5099 0 0 (by decide) (by decide) join_4844_4971_to_8191 join_4972_5099_to_8191

private theorem join_4588_5099_to_8191 : census 4588 5099=0 :=
  combine 4588 4843 5099 0 0 (by decide) (by decide) join_4588_4843_to_8191 join_4844_5099_to_8191

private theorem join_4076_5099_to_8191 : census 4076 5099=0 :=
  combine 4076 4587 5099 0 0 (by decide) (by decide) join_4076_4587_to_8191 join_4588_5099_to_8191

private theorem join_5100_5227_to_8191 : census 5100 5227=0 :=
  combine 5100 5163 5227 0 0 (by decide) (by decide) zero_5100_5163 zero_5164_5227

private theorem join_5228_5355_to_8191 : census 5228 5355=0 :=
  combine 5228 5291 5355 0 0 (by decide) (by decide) zero_5228_5291 zero_5292_5355

private theorem join_5100_5355_to_8191 : census 5100 5355=0 :=
  combine 5100 5227 5355 0 0 (by decide) (by decide) join_5100_5227_to_8191 join_5228_5355_to_8191

private theorem join_5356_5483_to_8191 : census 5356 5483=0 :=
  combine 5356 5419 5483 0 0 (by decide) (by decide) zero_5356_5419 zero_5420_5483

private theorem join_5484_5611_to_8191 : census 5484 5611=0 :=
  combine 5484 5547 5611 0 0 (by decide) (by decide) zero_5484_5547 zero_5548_5611

private theorem join_5356_5611_to_8191 : census 5356 5611=0 :=
  combine 5356 5483 5611 0 0 (by decide) (by decide) join_5356_5483_to_8191 join_5484_5611_to_8191

private theorem join_5100_5611_to_8191 : census 5100 5611=0 :=
  combine 5100 5355 5611 0 0 (by decide) (by decide) join_5100_5355_to_8191 join_5356_5611_to_8191

private theorem join_5612_5739_to_8191 : census 5612 5739=0 :=
  combine 5612 5675 5739 0 0 (by decide) (by decide) zero_5612_5675 zero_5676_5739

private theorem join_5740_5867_to_8191 : census 5740 5867=0 :=
  combine 5740 5803 5867 0 0 (by decide) (by decide) zero_5740_5803 zero_5804_5867

private theorem join_5612_5867_to_8191 : census 5612 5867=0 :=
  combine 5612 5739 5867 0 0 (by decide) (by decide) join_5612_5739_to_8191 join_5740_5867_to_8191

private theorem join_5868_5995_to_8191 : census 5868 5995=0 :=
  combine 5868 5931 5995 0 0 (by decide) (by decide) zero_5868_5931 zero_5932_5995

private theorem join_6000_6127_to_8191 : census 6000 6127=0 :=
  combine 6000 6063 6127 0 0 (by decide) (by decide) zero_6000_6063 zero_6064_6127

private theorem join_5996_6127_to_8191 : census 5996 6127=0 :=
  combine 5996 5999 6127 0 0 (by decide) (by decide) zero_5996_5999 join_6000_6127_to_8191

private theorem join_5868_6127_to_8191 : census 5868 6127=0 :=
  combine 5868 5995 6127 0 0 (by decide) (by decide) join_5868_5995_to_8191 join_5996_6127_to_8191

private theorem join_5612_6127_to_8191 : census 5612 6127=0 :=
  combine 5612 5867 6127 0 0 (by decide) (by decide) join_5612_5867_to_8191 join_5868_6127_to_8191

private theorem join_5100_6127_to_8191 : census 5100 6127=0 :=
  combine 5100 5611 6127 0 0 (by decide) (by decide) join_5100_5611_to_8191 join_5612_6127_to_8191

private theorem join_4076_6127_to_8191 : census 4076 6127=0 :=
  combine 4076 5099 6127 0 0 (by decide) (by decide) join_4076_5099_to_8191 join_5100_6127_to_8191

private theorem join_6128_6255_to_8191 : census 6128 6255=0 :=
  combine 6128 6191 6255 0 0 (by decide) (by decide) zero_6128_6191 zero_6192_6255

private theorem join_6256_6383_to_8191 : census 6256 6383=0 :=
  combine 6256 6319 6383 0 0 (by decide) (by decide) zero_6256_6319 zero_6320_6383

private theorem join_6128_6383_to_8191 : census 6128 6383=0 :=
  combine 6128 6255 6383 0 0 (by decide) (by decide) join_6128_6255_to_8191 join_6256_6383_to_8191

private theorem join_6384_6511_to_8191 : census 6384 6511=0 :=
  combine 6384 6447 6511 0 0 (by decide) (by decide) zero_6384_6447 zero_6448_6511

private theorem join_6512_6639_to_8191 : census 6512 6639=0 :=
  combine 6512 6575 6639 0 0 (by decide) (by decide) zero_6512_6575 zero_6576_6639

private theorem join_6384_6639_to_8191 : census 6384 6639=0 :=
  combine 6384 6511 6639 0 0 (by decide) (by decide) join_6384_6511_to_8191 join_6512_6639_to_8191

private theorem join_6128_6639_to_8191 : census 6128 6639=0 :=
  combine 6128 6383 6639 0 0 (by decide) (by decide) join_6128_6383_to_8191 join_6384_6639_to_8191

private theorem join_6640_6767_to_8191 : census 6640 6767=0 :=
  combine 6640 6703 6767 0 0 (by decide) (by decide) zero_6640_6703 zero_6704_6767

private theorem join_6768_6895_to_8191 : census 6768 6895=0 :=
  combine 6768 6831 6895 0 0 (by decide) (by decide) zero_6768_6831 zero_6832_6895

private theorem join_6640_6895_to_8191 : census 6640 6895=0 :=
  combine 6640 6767 6895 0 0 (by decide) (by decide) join_6640_6767_to_8191 join_6768_6895_to_8191

private theorem join_6896_7023_to_8191 : census 6896 7023=0 :=
  combine 6896 6959 7023 0 0 (by decide) (by decide) zero_6896_6959 zero_6960_7023

private theorem join_7024_7151_to_8191 : census 7024 7151=0 :=
  combine 7024 7087 7151 0 0 (by decide) (by decide) zero_7024_7087 zero_7088_7151

private theorem join_6896_7151_to_8191 : census 6896 7151=0 :=
  combine 6896 7023 7151 0 0 (by decide) (by decide) join_6896_7023_to_8191 join_7024_7151_to_8191

private theorem join_6640_7151_to_8191 : census 6640 7151=0 :=
  combine 6640 6895 7151 0 0 (by decide) (by decide) join_6640_6895_to_8191 join_6896_7151_to_8191

private theorem join_6128_7151_to_8191 : census 6128 7151=0 :=
  combine 6128 6639 7151 0 0 (by decide) (by decide) join_6128_6639_to_8191 join_6640_7151_to_8191

private theorem join_7152_7279_to_8191 : census 7152 7279=0 :=
  combine 7152 7215 7279 0 0 (by decide) (by decide) zero_7152_7215 zero_7216_7279

private theorem join_7280_7407_to_8191 : census 7280 7407=0 :=
  combine 7280 7343 7407 0 0 (by decide) (by decide) zero_7280_7343 zero_7344_7407

private theorem join_7152_7407_to_8191 : census 7152 7407=0 :=
  combine 7152 7279 7407 0 0 (by decide) (by decide) join_7152_7279_to_8191 join_7280_7407_to_8191

private theorem join_7408_7535_to_8191 : census 7408 7535=0 :=
  combine 7408 7471 7535 0 0 (by decide) (by decide) zero_7408_7471 zero_7472_7535

private theorem join_7536_7663_to_8191 : census 7536 7663=0 :=
  combine 7536 7599 7663 0 0 (by decide) (by decide) zero_7536_7599 zero_7600_7663

private theorem join_7408_7663_to_8191 : census 7408 7663=0 :=
  combine 7408 7535 7663 0 0 (by decide) (by decide) join_7408_7535_to_8191 join_7536_7663_to_8191

private theorem join_7152_7663_to_8191 : census 7152 7663=0 :=
  combine 7152 7407 7663 0 0 (by decide) (by decide) join_7152_7407_to_8191 join_7408_7663_to_8191

private theorem join_7664_7791_to_8191 : census 7664 7791=0 :=
  combine 7664 7727 7791 0 0 (by decide) (by decide) zero_7664_7727 zero_7728_7791

private theorem join_7792_7919_to_8191 : census 7792 7919=0 :=
  combine 7792 7855 7919 0 0 (by decide) (by decide) zero_7792_7855 zero_7856_7919

private theorem join_7664_7919_to_8191 : census 7664 7919=0 :=
  combine 7664 7791 7919 0 0 (by decide) (by decide) join_7664_7791_to_8191 join_7792_7919_to_8191

private theorem join_7920_8047_to_8191 : census 7920 8047=0 :=
  combine 7920 7983 8047 0 0 (by decide) (by decide) zero_7920_7983 zero_7984_8047

private theorem join_8112_8191_to_8191 : census 8112 8191=0 :=
  combine 8112 8175 8191 0 0 (by decide) (by decide) zero_8112_8175 zero_8176_8191

private theorem join_8048_8191_to_8191 : census 8048 8191=0 :=
  combine 8048 8111 8191 0 0 (by decide) (by decide) zero_8048_8111 join_8112_8191_to_8191

private theorem join_7920_8191_to_8191 : census 7920 8191=0 :=
  combine 7920 8047 8191 0 0 (by decide) (by decide) join_7920_8047_to_8191 join_8048_8191_to_8191

private theorem join_7664_8191_to_8191 : census 7664 8191=0 :=
  combine 7664 7919 8191 0 0 (by decide) (by decide) join_7664_7919_to_8191 join_7920_8191_to_8191

private theorem join_7152_8191_to_8191 : census 7152 8191=0 :=
  combine 7152 7663 8191 0 0 (by decide) (by decide) join_7152_7663_to_8191 join_7664_8191_to_8191

private theorem join_6128_8191_to_8191 : census 6128 8191=0 :=
  combine 6128 7151 8191 0 0 (by decide) (by decide) join_6128_7151_to_8191 join_7152_8191_to_8191

private theorem join_4076_8191_to_8191 : census 4076 8191=0 :=
  combine 4076 6127 8191 0 0 (by decide) (by decide) join_4076_6127_to_8191 join_6128_8191_to_8191

theorem no_terms_through_8191 (n : ℕ) (lo : 4075<n) (hi : n≤8191) :
    ¬OMA.S_oeis_a223734.IsTerm n :=
  empty_interval 4076 8191 join_4076_8191_to_8191 n lo hi

theorem greatest_through_8191 :
    IsGreatest {n : ℕ | n≤8191 ∧ OMA.S_oeis_a223734.IsTerm n} 4075 := by
  refine ⟨⟨by decide,endpoint_term⟩,?_⟩
  intro n hn
  obtain ⟨hi,term⟩ := hn
  by_contra! above
  exact no_terms_through_8191 n above hi term

end ThreeSquareRanges
