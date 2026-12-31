import Rank2.Forest.TurnUpdate
import Rank2.OnlineFrame.Factors

/-! For an empty new pivot block, avoid even the generation of
the factor index set and of the update sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  [Numbered s.Next] [Listing s.Next] [Numbered J] [Listing J]
  {r : Input A s.Past J}

@[macro_inline] def vacant
    (he : size s.Next = 0) (L : Labels s.Past J)
    (u : Inputs r c b) (v : ∀ i j, EC (y i j) c b)
    (hc : 2*b+128 ≤ c) (hi : Listing.fee s.Next ≤ 32) (hj : Listing.fee J ≤ 32)
    (z : Bank A (I ⊕ T) J) :
    FF' (s.update L r y z) readNames (c+64) 102 := by
  have t : Fintype.card s.Next = 0 := size_card.symm.trans he
  unfold Turn.update
  rw [ite_eq_left t,← move_eq]
  let e := prepareEC (move s) (past s v (by omega)) u (by omega) hi hj
  exact (freeze e (names (move s) L)).mono (by omega) (by omega)

variable [Ranked s.Next] [Numbered s.Steps] [Listing s.Steps] [Ranked s.Steps] [Ranked J]

@[macro_inline] def busy
    (he : 0 < size s.Next) (L : Labels s.Past J)
    (u : Inputs r c b) (v : ∀ i j, EC (y i j) c b) (w : ∀ i j, EC (z i j) c b)
    (hc : 5*b+1600 ≤ c) (hi : Listing.fee s.Next ≤ 32) (hj : Listing.fee J ≤ 32)
    (ht : Listing.fee s.Steps ≤ 32) :
    FF' (s.update L r y z) readNames (c+64) (size s.Next+142) := by
  have t : Fintype.card s.Next ≠ 0 := by rw [← size_card];omega
  unfold Turn.update
  rw [ite_eq_right t,← move_eq]
  let a := materialize (leftData s v (by omega)) (by omega) hi ht
  let d := Code.fst (A:=A) (B:=Mat s.Next s.Steps)
  let k : EC d c 1 := EC.fst
  let x (i : s.Next) (j : s.Steps) :
      EC (Code.get (Code.snd (A:=A) (B:=Mat s.Next s.Steps)) i j) c (1+b+1) :=
    (EC.atIdx (EC.atIdx EC.snd i (by omega)) j (by omega)).mono le_rfl (by omega)

  let q := batchEC (M:=Bank.pull d (s.oldData y))
    (v:=Bank.pull d (s.rightData z)) (move s)
    (fun i j => k.seq (past s v (by omega) i j)) (u.pull k)
    x (fun i j => k.seq (rightData s w (by omega) i j)) (by omega) hi hj (by omega) L
  exact (FF'.keep (a.mono (Nat.le_add_right _ _) le_rfl) q).mono le_rfl (by omega)

end Rank2.OnlineFrame
