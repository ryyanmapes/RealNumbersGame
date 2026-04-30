import Game.Levels.Sequences.L01_ConstZeroSteady

open Chapter5

theorem tmp_sequence_goal_pointwise (c : ℚ) :
    ∀ n m : ℕ, Rat.Close 0 c c := by
