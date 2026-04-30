import GameServer.Commands

import Game.Levels.Integers
import Game.Levels.Sequences
import Game.Levels.Continuity

Title "The Real Numbers Game"
Introduction
"
# Welcome to the Real Numbers Game

Following Terence Tao's *Analysis I*, we build the number systems
from the ground up — starting with the integers.

You have already mastered the natural numbers in the Natural Number Game.
Now we extend them: an integer is a formal difference `a —— b` of two
natural numbers, where `(a —— b)` and `(c —— d)` are considered equal
when `a + d = c + b`.

Click on **Integers World** to begin, or jump ahead to
**Sequences World** to meet Cauchy sequences of rationals.
"

Info "
*Game version: 0.1.0*

Based on Section 4.1 of Terence Tao's *Analysis I*.
"

Languages "en"
CaptionShort "Build the integers from the natural numbers."
CaptionLong "Following Tao's Analysis I, construct the integers as formal differences
of natural numbers and prove their fundamental properties."

MakeGame
