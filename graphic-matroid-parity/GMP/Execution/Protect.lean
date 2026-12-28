import GMP.Execution.GuardTerms
import GMP.Execution.Views

/-!
# Inserting explicit guards in a complete procedure

The compiler borrows an array for its length check, then consumes
exactly the same owner in both arms. It emits ordinary instructions
of the original language. Loop bounds do not change. Test values,
exit flags and the arguments to the sparse table library agree.
-/

namespace GMP.Execution.Code

open Domain ScalarTrace

variable {F W X Y : Type}

def guardStore (d : Format F false Y) (a : Transfer F X (Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) : Code F X (Array Y) :=
  .bind (.size a.view) <|
    .branch (.idx .lt (.comp (.fst .arg) i) (.snd .arg))
      (.input .fst (.store d a i v))
      (.input .fst (.value a))

def guardUpdate (d : Format F false Y) (a : Transfer F X (W × Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) : Code F X (W × Array Y) :=
  .bind (.size (.snd a.view)) <|
    .branch (.idx .lt (.comp (.fst .arg) i) (.snd .arg))
      (.input .fst (.update d a i v))
      (.input .fst (.value a))

def protect {X Y : Type} : Code F X Y → Code F X Y
  | .observe t => .observe t.protect
  | .input v p => .input v p.protect
  | .output p v => .output p.protect v
  | .frame p => .frame p.protect
  | .branch b p q => .branch b.protect p.protect q.protect
  | .bind t p => .bind t.protect p.protect
  | .invoke d v p q => .invoke d v p.protect q.protect
  | .pipe p q => .pipe p.protect q.protect
  | .store d a i v => guardStore d a i v
  | .update d a i v => guardUpdate d a i v
  | .loop n p => .loop n p.protect
  | .untilFlag n p => .untilFlag n p.protect
  | p => p

variable [Field F] [DecidableEq F]

theorem guardStore_spec (d : Format F false Y) (a : Transfer F X (Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) (x : X) :
    (guardStore d a i v).Defined x ∧
      Within ((store d a i v).eval x) ((guardStore d a i v).eval x) := by
  have ha := d.positive
  by_cases h : i.run x < (a.run x).size
  · simp [guardStore,Defined,ScalarTerm.Defined,eval,ScalarTerm.eval,Index.allowed,
      Index.run,ReadView.run,Transfer.run,Transfer.view_run,op,choose,join,Within,
      ScalarTrace.set,Format.access_eq,h]
    omega
  simp [guardStore,Defined,ScalarTerm.Defined,eval,ScalarTerm.eval,Index.allowed,
    Index.run,ReadView.run,Transfer.run,Transfer.view_run,op,choose,join,Within,
    pureVal,ScalarTrace.set,Format.access_eq,Array.setIfInBounds,h]
  omega

theorem guardUpdate_spec (d : Format F false Y) (a : Transfer F X (W × Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) (x : X) :
    (guardUpdate d a i v).Defined x ∧
      Within ((update d a i v).eval x) ((guardUpdate d a i v).eval x) := by
  have ha := d.positive
  by_cases h : i.run x < (a.run x).2.size
  · simp [guardUpdate,Defined,ScalarTerm.Defined,eval,ScalarTerm.eval,Index.allowed,
      Index.run,ReadView.run,Transfer.run,Transfer.view_run,op,choose,join,Within,
      post,ScalarTrace.set,Format.access_eq,h]
    omega
  simp [guardUpdate,Defined,ScalarTerm.Defined,eval,ScalarTerm.eval,Index.allowed,
    Index.run,ReadView.run,Transfer.run,Transfer.view_run,op,choose,join,Within,
    pureVal,post,ScalarTrace.set,Format.access_eq,Array.setIfInBounds,h]
  omega

/-- The transformed evaluation never needs an implicit default, returns
the same answer, and costs at most five times the original evaluation. -/
theorem protect_spec (p : Code F X Y) (x : X) :
    p.protect.Defined x ∧ (p.protect.eval x).1 = (p.eval x).1 ∧
      (p.protect.eval x).2.length ≤ 5 * (p.eval x).2.length := by
  change p.protect.Defined x ∧ Within (p.eval x) (p.protect.eval x)
  induction p with
  | value | alloc | extend | reserve | sparseWrite | fresh | append | exchange =>
    exact ⟨trivial,Within.refl _⟩
  | observe t => exact t.protect_spec x
  | input v _ ih => exact ih (v.run x)
  | output _ v ih => exact ⟨(ih x).1,Within.map (ih x).2 v.run⟩
  | frame _ ih => exact ⟨(ih x.2).1,Within.map (ih x.2).2 (Prod.mk x.1)⟩
  | branch b p q yes no =>
    refine ⟨⟨(b.protect_spec x).1,?_⟩,
      Within.choose (b.protect_spec x).2 (yes x).2 (no x).2⟩
    split
    · exact (yes x).1
    exact (no x).1
  | bind t _ ih =>
    exact ⟨⟨(t.protect_spec x).1,(ih _).1⟩,
      Within.join (t.protect_spec x).2 (fun _ => (ih _).2)⟩
  | invoke _ v _ _ ih ik =>
    exact ⟨⟨(ih (v.run x)).1,(ik _).1⟩,
      Within.join (ih (v.run x)).2 (fun _ => (ik _).2)⟩
  | pipe _ _ ih ik =>
    exact ⟨⟨(ih x).1,(ik _).1⟩,Within.join (ih x).2 (fun _ => (ik _).2)⟩
  | update d a i v => exact guardUpdate_spec d a i v x
  | store d a i v => exact guardStore_spec d a i v x
  | loop n p ih => exact repeat_spec ih (n.run x) 0 x
  | untilFlag n p ih => exact stop_spec ih (n.run x) 0 x

end GMP.Execution.Code

