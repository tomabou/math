import FastLDMI.Audit.FixedFrames.Search

/-! The recursive fixed-table driver. Each child receives actual
return values from earlier calls. Recursion is structural on the fuel. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 500000

namespace FastLDMI.FixedFrames
open LDMI Blocking MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]

def empty (c : Device T I) : Trace T I K (Fixed.Answer T I) :=
  let a := issue (K:=K) c .clearT
  let b := issue (K:=K) c .clearI
  ⟨(a.value,b.value,0),steps [.invoke .clearT] ++ a.events ++
    steps [.invoke .clearI] ++ b.events ++
    steps [.store .outTerm,.store .outPair,.write .gain 0]⟩

def advance (c : Device T I) (M : Table T I K) (live : Finset T) (a : Fixed.Move T I) :
    Trace T I K (Table T I K × Finset T) :=
  let p := issue (K:=K) c (.request a.terminals a.pairs)
  let b := issue c (.pivot M p.value)
  let y := issue (K:=K) c (.erase live a.terminals)
  ⟨(b.value.2,y.value),steps [.invoke .request] ++ p.events ++ steps [.invoke .pivot] ++
    b.events ++ steps [.invoke .erase] ++ y.events ++ steps [.store .outMatrix,.store .outLive]⟩

def append (c : Device T I) (a : Fixed.Move T I) (z : Fixed.Answer T I) :
    Trace T I K (Fixed.Answer T I) :=
  let p := issue (K:=K) c (.combine a.terminals z.1 a.pairs z.2.1)
  let k := a.p.gains + z.2.2
  ⟨(p.value.1,p.value.2,k),steps [.invoke .combine] ++ p.events ++
    steps [.plus a.p.gains z.2.2,.write .gain k]⟩

def loop (c : Device T I) :
    ℕ → Table T I K → Finset T → ℕ → Trace T I K (Fixed.Answer T I)
  | 0, _, _, _ =>
    let r := empty (K:=K) c
    ⟨r.value,steps [.testZero 0] ++ r.events⟩
  | n+1, M, live, cap =>
    let p := steps (T:=T) (I:=I) (K:=K) [.testZero (n+1), .testZero cap]
    if cap = 0 then
      let r := empty (K:=K) c
      ⟨r.value,p ++ r.events⟩
    else
      let x := search c M live cap
      match x.value with
      | none =>
        let r := empty (K:=K) c
        ⟨r.value,p ++ x.events ++ steps [.testTag false] ++ r.events⟩
      | some a =>
        let y := advance c M live a
        let z := loop c n y.value.1 y.value.2 (cap - a.p.gains)
        let r := append (K:=K) c a z.value
        ⟨r.value,p ++ x.events ++ steps [.testTag true,.invoke .advance] ++ y.events ++
          steps [.minus (n+1) 1,.minus cap a.p.gains,.invoke .recur] ++ z.events ++
          steps [.load .victory,.invoke .append] ++ r.events⟩

private theorem charge_empty (a b : ℕ) : 1+a+1+b+3 = a+b+5 := by omega
private theorem charge_advance (a b d : ℕ) : 1+a+1+b+1+d+2 = a+b+d+5 := by omega
private theorem charge_append (a : ℕ) : 1+a+2 = a+3 := by omega
private theorem charge_base (a : ℕ) : 1+a = a+1 := by omega
private theorem charge_cap (a : ℕ) : 2+a = a+2 := by omega
private theorem charge_none (a b : ℕ) : 2+a+1+b = b+a+3 := by omega
private theorem charge_some (a b z r : ℕ) : 2+a+2+b+3+z+2+r = a+b+z+r+9 := by omega

theorem empty_ok (c : Device T I) :
    (empty (K:=K) c).result c = Fixed.emptyAnswer c.tt c.ii := by
  simp only [Trace.result,empty,bill_append,bill_steps,bill_issue,issue_val,
    dispatch,Fixed.emptyAnswer,List.length_cons,List.length_nil]
  exact congrArg (Result.mk _) (charge_empty _ _)

theorem advance_ok (c : Device T I) (M : Table T I K) (live : Finset T) (a : Fixed.Move T I) :
    (advance c M live a).result c = Fixed.advanceState c.g c.tt c.ii M live a := by
  simp only [Trace.result,advance,bill_append,bill_steps,bill_issue,issue_val,
    dispatch,Fixed.advanceState,List.length_cons,List.length_nil]
  exact congrArg (Result.mk _) (charge_advance _ _ _)

theorem append_ok (c : Device T I) (a : Fixed.Move T I) (z : Fixed.Answer T I) :
    (append (K:=K) c a z).result c = Fixed.append c.tt c.ii a z := by
  simp only [Trace.result,append,bill_append,bill_steps,bill_issue,issue_val,
    dispatch,Fixed.append,List.length_cons,List.length_nil]
  exact congrArg (Result.mk _) (charge_append _)

theorem loop_ok (c : Device T I) (n : ℕ) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    (loop c n M live cap).result c = Fixed.loop c.g c.tt c.ii n M live cap := by
  have e := empty_ok (K:=K) c
  induction n generalizing M live cap with
  | zero =>
    simp only [loop,Fixed.loop,Trace.result,bill_append,bill_steps,val_eq e,bill_eq e,
      List.length_cons,List.length_nil]
    exact congrArg (Result.mk _) (charge_base _)
  | succ n ih =>
    rw [loop, Fixed.loop]
    by_cases h : cap = 0
    · simp only [if_pos h,Trace.result,bill_append,bill_steps,val_eq e,bill_eq e,
        List.length_cons,List.length_nil]
      exact congrArg (Result.mk _) (charge_cap _)
    · have s := search_ok c M live cap
      simp only [if_neg h,val_eq s]
      cases hs : (Fixed.search c.g c.tt c.ii M live cap).value with
      | none =>
        simp only [Trace.result,bill_append,bill_steps,val_eq e,bill_eq e,bill_eq s,
          List.length_cons,List.length_nil]
        exact congrArg (Result.mk _) (charge_none _ _)
      | some a =>
        have y := advance_ok c M live a
        have z := ih (Fixed.advanceState c.g c.tt c.ii M live a).value.1
          (Fixed.advanceState c.g c.tt c.ii M live a).value.2 (cap - a.p.gains)
        have r := append_ok (K:=K) c a (Fixed.loop c.g c.tt c.ii n
          (Fixed.advanceState c.g c.tt c.ii M live a).value.1
          (Fixed.advanceState c.g c.tt c.ii M live a).value.2 (cap - a.p.gains)).value
        simp only [Trace.result,bill_append,bill_steps,bill_eq s,val_eq y,bill_eq y,
          val_eq z,bill_eq z,val_eq r,bill_eq r,List.length_cons,List.length_nil]
        exact congrArg (Result.mk _) (charge_some _ _ _ _)

theorem firstTask_iff (c : Device T I) (M : Table T I K) (live : Finset T)
    (a : Option (Fixed.Move T I)) (t : ℕ) :
    Fixed.firstTask c.g c.tt c.ii (M,live) a t ↔
    (search c M live 1).value = a ∧ bill c (search c M live 1).events = t := by
  change Fixed.search c.g c.tt c.ii M live 1 = ⟨a,t⟩ ↔ _
  rw [← search_ok c M live 1, Trace.result, Result.mk.injEq]

theorem task_iff (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ)
    (a : Fixed.Answer T I) (t : ℕ) :
    Fixed.task c.g c.tt c.ii (M,live,cap) a t ↔
    (loop c cap M live cap).value = a ∧ bill c (loop c cap M live cap).events = t := by
  change Fixed.loop c.g c.tt c.ii cap M live cap = ⟨a,t⟩ ↔ _
  rw [← loop_ok c cap M live cap, Trace.result, Result.mk.injEq]

end
end FastLDMI.FixedFrames
