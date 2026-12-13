import GapChecks

theorem checkSeventeenRow16 : checkSeventeenRow 16 = true := by decide +kernel

theorem witnessFirst : ratGap 37 17 (11/25) (749/25) = 221/25 := by decide +kernel
theorem witnessSecond : ratGap 37 17 (111/250) (3071/250) = 222/25 := by decide +kernel
theorem witnessThird : ratGap 37 17 (67/150) (1837/150) = 134/15 := by decide +kernel
