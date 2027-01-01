import WLMI.History.Journal

/-!
# The same execution with a record of executed atomic instructions

The observation is external. No extra instructions are inserted into
the program. Erasure is equality of interruptible computations.
-/
noncomputable section
namespace WLMI.History
open Model Twin Journal

def observe : Twin.Tree → V → Journal V
  | .atom a, x => pay (a.ticks-1) fun _ => Journal.tick (some (a,x)) fun _ => done (a.apply x)
  | .seq c d, x => bind ((observe c) x) (observe d)
  | .pair c d, x => bind ((observe c) x) fun y =>
    bind ((observe d) x) fun z => pay 1 fun _ => done (.prod y z)
  | .branch c a b, x => bind ((observe c) x) fun t => pay 1 fun _ =>
    if t.flag then (observe a) x else (observe b) x
  | .option c a b, x => bind ((observe c) x) fun t => pay 2 fun _ =>
    match t.maybe with
    | none => (observe a) x
    | some y => (observe b) (.prod x y)
  | .sum c a b, x => bind ((observe c) x) fun t => pay 2 fun _ =>
    match t.out with
    | .inl y => (observe a) (.prod x y)
    | .inr z => (observe b) (.prod x z)
  | .table n c, x =>
    bind (fill n (fun i => (observe c) (.prod x (.nat i.val)))) fun ys => done (.array ys)
  | .stream n init c, x => bind ((observe init) x) fun y => pay 1 fun _ =>
    bind (Journal.stream (fun v => bind ((observe c) (.prod x v)) fun p => done (p.fst,p.snd)) n y)
      fun ys => done (.array ys)
  | .fold n init c, x => pay 1 fun _ =>
    Journal.fold (n:=n) (fun i y => (observe c) (.prod x (.prod (.nat i.val) y)))
      ((observe init) x)
  | .unwind s init c, x => bind ((observe s) x) fun w =>
    bind ((observe init) x) fun y => pay 1 fun _ =>
    Journal.unwind (fun u us v => (observe c) (.prod x (.prod u (.prod (.stack us) v)))) w.items y
  | .repeatUntil n init c, x => bind ((observe init) x) fun y => pay 1 fun _ =>
    bind (repeatLog (fun v => bind ((observe c) (.prod x v)) fun p => done p.out) n y)
      fun z => done (Value.ofOption z)
  | .alarm fuel c, x => pay 2 fun _ =>
    bind (watch fuel ((observe c) x)) fun z => done (Value.ofOption z)

@[simp] theorem erase_observe (c : Twin.Tree) (x : V) :
    (observe c x).erase = c.schedule x := by
  induction c generalizing x with
  | atom a => cases a <;> rfl
  | option c a b ih iha ihb =>
    simp only [observe, Twin.Tree.schedule, erase_bind, erase_pay, ih]
    congr 1
    funext u
    congr 1
    funext v
    cases u.maybe <;> simp only [iha,ihb]
  | sum c a b ih iha ihb =>
    simp only [observe, Twin.Tree.schedule, erase_bind, erase_pay, ih]
    congr 1
    funext u
    congr 1
    funext v
    cases u.out <;> simp only [iha,ihb]
  | branch c a b ih iha ihb =>
    simp only [observe, Twin.Tree.schedule, erase_bind, erase_pay, ih, apply_ite erase, iha, ihb]
  | _ => simp only [observe, Twin.Tree.schedule, erase_bind, erase_pay, erase_fill, erase_stream,
            erase_fold, erase_unwind, erase_repeat, erase_watch, erase, *]

/-- A static precondition for counters introduced by the interpreter. -/
def Static {σ : Type} (P : Policy σ) : Twin.Tree → Prop
  | .atom _ => True
  | .seq c a | .pair c a => Static P c ∧ Static P a
  | .branch c a b | .option c a b | .sum c a b | .unwind c a b =>
    Static P c ∧ Static P a ∧ Static P b
  | .table n c | .alarm n c => P.Static n ∧ Static P c
  | .stream n c a | .fold n c a | .repeatUntil n c a =>
    P.Static n ∧ Static P c ∧ Static P a

end WLMI.History
