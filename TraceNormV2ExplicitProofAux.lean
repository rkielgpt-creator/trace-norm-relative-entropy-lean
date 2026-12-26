module
public import Mathlib.Data.Nat.Init
@[expose] public section
namespace TraceEntropy.ExplicitProofAux
instance (priority := 2000) natAtLeastTwoTwo : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
instance (priority := 2000) natNeZeroTwo : NeZero (1+1 : Nat) := @Nat.instNeZeroSucc 1
instance (priority := 2000) natNeZeroThree : NeZero (2+1 : Nat) := @Nat.instNeZeroSucc 2
end TraceEntropy.ExplicitProofAux
