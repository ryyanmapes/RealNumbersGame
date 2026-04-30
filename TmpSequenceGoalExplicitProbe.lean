import Game.Levels.Sequences.L01_ConstZeroSteady

open Chapter5

theorem tmp_sequence_goal_explicit (c : ℚ) :
    (0 : ℚ).Steady (Sequence.ofNatFun (fun _ : ℕ => c)) := by

