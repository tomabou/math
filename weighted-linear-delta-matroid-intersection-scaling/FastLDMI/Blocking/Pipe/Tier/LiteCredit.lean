import FastLDMI.Blocking.Pipe.Tier.LiteRegistry

/-! Explicit settlement of linear directory handles. Intermediate credits travel with the table, including through suspended or abandoned runs. The final unused balance can be discarded. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

namespace Credit

variable {x y z u v m n a b : ℕ}

def settled (prior next n : ℕ) := n + prior - next

def Covers (prior next n : ℕ) := next ≤ n + prior

theorem settles (h : Covers x y n) : settled x y n + y = n + x :=
  Nat.sub_add_cancel h

theorem chain (p : Covers x y n) (q : Covers y z m) : Covers x z (n+m) := by
  unfold Covers at *
  omega

theorem sum (p : Covers x y n) (q : Covers y z m) :
    settled x y n + settled y z m = settled x z (n+m) := by
  have a := settles p
  have b := settles q
  have c := settles (chain p q)
  omega

theorem mono (p : Covers x y n) (h : n ≤ m) : Covers x y m :=
  le_trans p (Nat.add_le_add_right h _)

theorem neutral (x n : ℕ) : Covers x x n := Nat.le_add_left ..

theorem exact_step (x n : ℕ) : settled x x n = n := Nat.add_sub_cancel ..

theorem initial : settled 0 x n ≤ n := by unfold settled;omega

theorem discard : Covers x 0 n := Nat.zero_le _

/-- Include the ordinary work n of a block and two charged subcalls
a and b. The endpoint difference in settled charges is exactly the
sum of the differences in the two subcalls. -/
theorem block (p : Covers x y a) (q : Covers y z b) :
    settled x z (n+a+b) = n + settled x y a + settled y z b := by
  rw [←sum (chain (neutral x n) p) q,←sum (neutral x n) p,exact_step]

theorem paid (h : a + y ≤ n + x) : a ≤ settled x y n :=
  Nat.le_sub_of_add_le h

variable [Fintype X] {q : Room d}

theorem prepaid (u : Registry q) (v : Result (Directory X)) (p : v.value.Funded q) :
    v.cost ≤ settled u.credit (u.budget v p).value.credit (u.budget v p).cost :=
  paid (u.consumed v p)

theorem covers (u : Registry q) (v : Result (Directory X)) (p : v.value.Funded q) :
    Covers u.credit (u.budget v p).value.credit (u.budget v p).cost :=
  (Nat.le_add_left ..).trans (u.consumed v p)

theorem combine (u : Registry q) (a b : X) :
    Covers u.credit (u.combine a b).value.credit (u.combine a b).cost :=
  covers u _ _

theorem insertOne (u : Registry q) (a : X) (mark : Bool) :
    Covers u.credit (u.insertOne a mark).value.credit (u.insertOne a mark).cost :=
  covers u _ _

theorem combine_paid (u : Registry q) (a b : X) :
    (Directory.combine q u.table a b).cost ≤
      settled u.credit (u.combine a b).value.credit (u.combine a b).cost :=
  prepaid u _ _

theorem insert_paid (u : Registry q) (a : X) (mark : Bool) :
    (Directory.introduce q u.table a mark).cost ≤
      settled u.credit (u.insertOne a mark).value.credit (u.insertOne a mark).cost :=
  prepaid u _ _

end Credit

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

