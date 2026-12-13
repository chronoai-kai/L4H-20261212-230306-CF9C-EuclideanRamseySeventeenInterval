import Mathlib
import GapRow00
import GapRow01
import GapRow02
import GapRow03
import GapRow04
import GapRow05
import GapRow06
import GapRow07
import GapRow08
import GapRow09
import GapRow10
import GapRow11
import GapRow12
import GapRow13
import GapRow14
import GapRow15
import GapRow16

private theorem allSeventeenRows (i : Fin 17) : checkSeventeenRow i.val = true := by
  fin_cases i
  · exact checkSeventeenRow00
  · exact checkSeventeenRow01
  · exact checkSeventeenRow02
  · exact checkSeventeenRow03
  · exact checkSeventeenRow04
  · exact checkSeventeenRow05
  · exact checkSeventeenRow06
  · exact checkSeventeenRow07
  · exact checkSeventeenRow08
  · exact checkSeventeenRow09
  · exact checkSeventeenRow10
  · exact checkSeventeenRow11
  · exact checkSeventeenRow12
  · exact checkSeventeenRow13
  · exact checkSeventeenRow14
  · exact checkSeventeenRow15
  · exact checkSeventeenRow16

theorem sampledGapSeventeen_le (u bound : ℚ) (i j h : ℕ)
    (hcase : (u,bound) ∈ seventeenCases) (hij : i < j) (hj : j < 17)
    (hh : h < j-i) : sampledGapSeventeen u i j h ≤ bound := by
  have hc := List.all_eq_true.mp (allSeventeenRows ⟨i,hij.trans hj⟩) (u,bound) hcase
  have hrow := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hrow h (List.mem_range.mpr hh))
