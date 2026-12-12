import Mathlib

noncomputable def ramseyResidue (p x : ℝ) : ℝ := x - (⌊x/p⌋ : ℝ) * p

noncomputable def ramseyCircleGap (p : ℝ) (m : ℕ) (u β : ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k =>
    ramseyResidue p (-u*(k : ℝ)^2-β*k)).sort (· ≤ ·)
  let adjacent := (xs.zip xs.tail).map (fun pair => pair.2-pair.1)
  exact (adjacent ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

noncomputable def ramseyMaxGap (p : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  sSup (Set.range fun β : ℝ => ramseyCircleGap p m u β)

def ramseySeventeenInterval : Prop :=
  (ramseyMaxGap 37 17 (11/25) = 221/25 ∧ ramseyMaxGap 37 17 (111/250) = 222/25 ∧
    ramseyMaxGap 37 17 (67/150) = 134/15) ∧
  ∀ u ∈ Set.Icc ((7 : ℝ)/16) (179/400), ramseyMaxGap 37 17 u ≤ 9

def wishpool_target_prop : Prop :=
  ramseySeventeenInterval
