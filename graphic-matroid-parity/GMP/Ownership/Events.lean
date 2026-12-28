import GMP.Ownership.Balance

/-! # The executed record and its ownership annotation -/

namespace GMP.Execution.Ownership

open Bundle ScalarTrace

variable {F X Y W : Type}

/-- Every expression that can run on borrowed input has an explicitly
readable result format, including after branches and nested bindings. -/
def resultFormat {X Y : Type} : ScalarTerm F X Y → Format F false Y
  | .value d _ | .read d _ _ _ => d
  | .idx .lt _ _ | .idx .le _ _ | .idx .eq _ _ => .bit
  | .idx .add _ _ | .idx .sub _ _ | .idx .mul _ _
  | .idx .div _ _ | .idx .mod _ _ => .index
  | .field _ _ _ => .field
  | .zero _ | .neg _ | .conj _ _ | .disj _ _ => .bit
  | .size _ | .sparse => .index
  | .branch _ p _ => resultFormat p
  | .bind _ q | .input _ q => resultFormat q

structure Receipt (X : Type) where
  result : Log X
  bank : Bank

abbrev Action (X Y : Type) := X → Bank → Receipt Y

structure Good (s : Bank) (v : Log X) (r : Receipt X) : Prop where
  same : r.result = v
  balance : Balance s r.bank v.2.length

variable {s t : Bank} {v : Log X} {r : Receipt X}

def finish (r : Receipt X) (p : Transfer F X Y) : Receipt Y :=
  ⟨post r.result p.run,r.bank.as (route p r.bank.owners)⟩

def beside (x : W) (left : Bundle) (r : Receipt X) : Receipt (W × X) :=
  ⟨post r.result (Prod.mk x),r.bank.pair left⟩

def follow (r : Receipt X) (f : Action X Y) : Receipt Y :=
  let z := f r.result.1 r.bank
  ⟨(z.result.1,r.result.2 ++ .assign :: z.result.2),z.bank⟩

def decideBranch (b : Log Bool) (p q : Unit → Receipt X) : Receipt X :=
  let z := if b.1 then p () else q ()
  ⟨(z.result.1,b.2 ++ .guard :: z.result.2),z.bank⟩

namespace Good

theorem start (p : Transfer F W Y) (h : Good (s.as (route p s.owners)) v r) :
    Good s v r :=
  ⟨h.same,h.balance.reindex rfl (fun j => route_count p j _)⟩

theorem done (h : Good s v r) (p : Transfer F X Y) :
    Good s (post v p.run) (finish r p) :=
  ⟨congrArg (fun z => post z p.run) h.same,h.balance.project (fun j => route_count p j _)⟩

theorem invoke (d : Format F false Y) (x : W) (h : Good (s.as (clear d)) v r) :
    Good s (post v (Prod.mk x)) (beside x s.owners r) := by
  refine ⟨congrArg (fun z => post z (Prod.mk x)) h.same,?_⟩
  have a : Balance s.blank r.bank v.2.length := h.balance.reindex rfl
    (by intro i; simp [Bank.blank,Bank.as,clear_count,count])
  exact a.dispatch

theorem framed (x : W) (h : Good s.right v r) :
    Good s (post v (Prod.mk x)) (beside x s.owners.left r) :=
  ⟨congrArg (fun z => post z (Prod.mk x)) h.same,h.balance.second⟩

theorem thenRun (h : Good s v r) {g : X → Log Y} {f : Action X Y}
    (q : ∀ y b, Good b (g y) (f y b)) :
    Good s (join v g) (follow r f) := by
  have a := q r.result.1 r.bank
  constructor
  · dsimp only [follow,join]
    rw [a.same,h.same]
  have e := h.balance.trans a.balance
  refine e.mono ?_
  rw [h.same]
  simp only [join,List.length_append,List.length_cons]
  omega

theorem branch {z : Log X} {u : Receipt X} (b : Log Bool)
    (p : Good s v r) (q : Good s z u) :
    Good s (choose b (fun _ => v) (fun _ => z))
      (decideBranch b (fun _ => r) (fun _ => u)) := by
  unfold choose decideBranch
  cases b with | mk k e =>
    cases k
    · simp only [Bool.false_eq_true,ite_false,q.same]
      exact ⟨rfl,q.balance.mono (by simp only [List.length_append,List.length_cons]; omega)⟩
    · simp only [ite_true,p.same]
      exact ⟨rfl,p.balance.mono (by simp only [List.length_append,List.length_cons]; omega)⟩

theorem observed (s : Bank) (d : Format F false X) (z : Log X) :
    Good s z ⟨z,s.as (clear d)⟩ :=
  ⟨rfl,Balance.move s (by intro i; rw [clear_count]; exact Nat.zero_le _)⟩

end Good

end GMP.Execution.Ownership
