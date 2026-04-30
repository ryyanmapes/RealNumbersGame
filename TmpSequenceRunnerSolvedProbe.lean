import Game.Levels.Sequences.L01_ConstZeroSteady
import GameServer.Runner

Runner "MyGame" "Sequences" 1 (difficulty := 0) (inventory := []) := by
  rw [Rat.Steady.coe]
  intro n m
  simp [Rat.Close]

