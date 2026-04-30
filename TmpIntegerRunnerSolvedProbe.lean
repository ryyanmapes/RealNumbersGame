import Game.Levels.Integers.L01_IntEqRefl
import GameServer.Runner

Runner "MyGame" "Integers" 1 (difficulty := 0) (inventory := []) := by
  unfold MyInt.IntEq
  rfl
