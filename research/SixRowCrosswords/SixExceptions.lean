import SixFinite

/-! Explicit grids attaining each of the seven exceptional maxima. -/
namespace SixExceptions
open FerlandBounds SixFinite

theorem width_3 : 9 ∈ scores 6 3 := by
  let g := diagram ["...",
    "...",
    "...",
    "...",
    "...",
    "..."]
  apply certify 3 9 g <;> decide

theorem width_4 : 10 ∈ scores 6 4 := by
  let g := diagram ["....",
    "....",
    "....",
    "....",
    "....",
    "...."]
  apply certify 4 10 g <;> decide

theorem width_7 : 15 ∈ scores 6 7 := by
  let g := diagram ["...#...",
    ".......",
    ".......",
    ".......",
    ".......",
    "...#..."]
  apply certify 7 15 g <;> decide

theorem width_8 : 18 ∈ scores 6 8 := by
  let g := diagram ["...#...#",
    "...#...#",
    ".......#",
    "#.......",
    "#...#...",
    "#...#..."]
  apply certify 8 18 g <;> decide

theorem width_12 : 28 ∈ scores 6 12 := by
  let g := diagram ["...#...#...#",
    "...#...#...#",
    "...#.......#",
    "#.......#...",
    "#...#...#...",
    "#...#...#..."]
  apply certify 12 28 g <;> decide

theorem width_16 : 36 ∈ scores 6 16 := by
  let g := diagram ["...#...#...##...",
    "...#...#...#....",
    "...........#....",
    "....#...........",
    "....#...#...#...",
    "...##...#...#..."]
  apply certify 16 36 g <;> decide

theorem width_20 : 46 ∈ scores 6 20 := by
  let g := diagram ["...#...#...#...#...#",
    "...#...#...#...#...#",
    "...#...#...........#",
    "#...........#...#...",
    "#...#...#...#...#...",
    "#...#...#...#...#..."]
  apply certify 20 46 g <;> decide

end SixExceptions
