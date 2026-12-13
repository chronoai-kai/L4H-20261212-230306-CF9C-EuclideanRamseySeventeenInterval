import RatCompute

def seventeenCases : List (ℚ × ℚ) :=
  [(11/25,221/25), (111/250,222/25), (67/150,134/15)]

def sampledGapSeventeen (u : ℚ) (i j h : ℕ) : ℚ :=
  ratGap 37 17 u ((37 : ℚ)*h/(j-i : ℕ)-u*(i+j : ℕ))

def checkSeventeenRow (i : ℕ) : Bool :=
  seventeenCases.all fun (u,bound) =>
    (List.range 17).all fun j =>
      (List.range (j-i)).all fun h => decide (sampledGapSeventeen u i j h ≤ bound)
