import Game.Levels.Sequences.L01_ConstZeroSteady

open Chapter5

theorem tmp_sequence_goal (c : ℚ) :
    (0 : ℚ).Steady ((fun _ : ℕ ↦ c) : Sequence) := by

