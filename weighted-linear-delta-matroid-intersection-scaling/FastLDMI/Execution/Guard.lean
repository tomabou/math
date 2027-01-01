import FastLDMI.Blocking.Pipe.Scalar.SplitRank

/-!
# Using only a list tag to decide whether to continue a rank update

There is no equality test on two variable lists. The tag and the
block-size guard suffice. The length in the termination proof is
a decreasing measure and is not inspected by the test.
-/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric
open MM (Result Mat)
open Control
noncomputable section

variable {U V W K : Type}

def again (h : ℕ) (l : List U) : Result Bool :=
  match l with
  | [] => ⟨false,test1+test1⟩
  | _::_ => ⟨decide (0 < h),test1+test1⟩

theorem again_cost (h : ℕ) (l : List U) : (again h l).cost = test1 + test1 := by
  cases l <;> rfl

theorem again_true (h : ℕ) (l : List U) :
    (again h l).value = true ↔ 0 < h ∧ l ≠ [] := by
  cases l <;> simp [again]

variable [Field K]

def taggedSplit (s : MM.Seed) (b h : ℕ) (rs : List V) (cs : List W)
    (u : Buffer V W K) : Result (Mat K rs.length cs.length) :=
  let a := front h u.pending
  let t := tile s b ⟨u.base,a.value.1⟩ rs cs
  let d := again h a.value.2
  let time := fields 2+callWith 2+a.cost+fields 2+produce 2+callWith 5+t.cost+d.cost
  if p : d.value then
    have p' := (again_true h a.value.2).mp p
    have : a.value.2.length < u.pending.length := by
      simp only [a,front_value] at p' ⊢
      rw [List.length_drop]
      have z := List.length_pos_of_ne_nil p'.2
      rw [List.length_drop] at z
      omega
    let r := taggedSplit s b h rs cs ⟨fun _ _ => 0,a.value.2⟩
    let e := addRows t.value r.value
    ⟨e.value,time+produce 2+callWith 6+r.cost+callWith 2+e.cost+produce 1⟩
  else ⟨t.value,time+produce 1⟩
termination_by u.pending.length

theorem taggedSplit_exact (s : MM.Seed) (b h : ℕ) (rs : List V) (cs : List W)
    (u : Buffer V W K) :
    taggedSplit s b h rs cs u = splitRank s b h rs cs u := by
  induction u using splitRank.induct (K:=K) s b h rs cs with
  | case1 u a p val ih =>
    rw [taggedSplit,splitRank]
    simp only [again_true,again_cost,Nat.add_assoc]
    simp only [a] at p ih
    simp only [dif_pos p,if_pos p]
    rw [ih]
  | case2 u a p =>
    rw [taggedSplit,splitRank]
    simp only [a] at p
    simp only [again_true,again_cost,dif_neg p,if_neg p,Nat.add_assoc]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric
