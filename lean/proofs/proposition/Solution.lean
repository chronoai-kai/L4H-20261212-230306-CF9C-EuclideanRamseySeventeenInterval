import Target
import Attainment
import CollisionMaximum
import GapStability
import RatGap
import IntervalCertificate

private theorem center_value (u bound betaWitness : ℚ)
    (hcase : (u,bound) ∈ seventeenCases)
    (hwitness : ratGap 37 17 u betaWitness = bound) :
    ramseyMaxGap 37 17 u = (bound : ℝ) := by
  obtain ⟨i,j,h,hij,hj,hh,hmax⟩ :=
    ramsey_at_collision 37 17 (by decide) (by decide) u
  have hu : ramseyMaxGap 37 17 u ≤ (bound : ℝ) := by
    let beta : ℚ := (37 : ℚ)*h/(j-i : ℕ)-u*(i+j : ℕ)
    have hcast := ratGap_cast 37 (by norm_num) 17 (by decide) u beta
    have hrat := sampledGapSeventeen_le u bound i j h hcase hij hj hh
    change ratGap 37 17 u beta ≤ bound at hrat
    have hreal : (ratGap 37 17 u beta : ℝ) ≤ (bound : ℝ) := Rat.cast_le.mpr hrat
    simp only [beta, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast] at hcast
    norm_num only [Nat.cast_ofNat] at hmax
    rw [hmax, ← hcast]
    exact hreal
  have hbound : BddAbove (Set.range (ramseyCircleGap 37 17 (u : ℝ))) :=
    ⟨37, by rintro _ ⟨b,rfl⟩; exact ramseyCircleGap_le_period (by norm_num) (by decide) _ b⟩
  have hw := ratGap_cast 37 (by norm_num) 17 (by decide) u betaWitness
  rw [hwitness] at hw
  exact le_antisymm hu (hw.trans_le (le_csSup hbound (Set.mem_range_self _)))

theorem wishpool_solution : wishpool_target_prop := by
  have h1 : ramseyMaxGap 37 17 (11/25) = 221/25 := by
    have h := center_value (11/25) (221/25) (749/25) (by decide +kernel) witnessFirst
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have h2 : ramseyMaxGap 37 17 (111/250) = 222/25 := by
    have h := center_value (111/250) (222/25) (3071/250) (by decide +kernel) witnessSecond
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have h3 : ramseyMaxGap 37 17 (67/150) = 134/15 := by
    have h := center_value (67/150) (134/15) (1837/150) (by decide +kernel) witnessThird
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  refine ⟨⟨h1,h2,h3⟩,?_⟩
  intro u hu
  change u ∈ Set.Icc ((7 : ℝ)/16) (179/400) at hu
  by_cases hcut1 : u ≤ (177 : ℝ)/400
  · have h := ramseyMaxGap_le_shift (p:=37) (m:=17) (by norm_num) (by decide) u (11/25)
    rw [h1] at h
    have hr : |u-(11:ℝ)/25| ≤ 1/400 :=
      abs_le.mpr ⟨by linarith [hu.1],by linarith⟩
    norm_num at h
    linarith
  · by_cases hcut2 : u ≤ (713 : ℝ)/1600
    · have h := ramseyMaxGap_le_shift (p:=37) (m:=17) (by norm_num) (by decide) u (111/250)
      rw [h2] at h
      have hr : |u-(111:ℝ)/250| ≤ 3/1600 :=
        abs_le.mpr ⟨by linarith [lt_of_not_ge hcut1],by linarith⟩
      norm_num at h
      linarith
    · have h := ramseyMaxGap_le_shift (p:=37) (m:=17) (by norm_num) (by decide) u (67/150)
      rw [h3] at h
      have hr : |u-(67:ℝ)/150| ≤ 1/960 :=
        abs_le.mpr ⟨by linarith [lt_of_not_ge hcut2],by linarith [hu.2]⟩
      norm_num at h
      linarith
