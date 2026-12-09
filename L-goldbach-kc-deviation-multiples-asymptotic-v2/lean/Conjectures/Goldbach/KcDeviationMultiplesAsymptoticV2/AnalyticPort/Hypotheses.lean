import Statements

set_option maxHeartbeats 4000000 in
/-- Two explicit hypotheses for independently testing the source without
building the whole GRH library. This declaration introduces no axioms. -/
class GoldbachWork.AnalyticInput : Prop where
  onLine : DirichletLZerosOnLine
  rightHalf : DirichletLNonvanishingRightOfHalf
