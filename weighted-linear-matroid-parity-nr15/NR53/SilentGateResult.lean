import NR53.SilentCostBoss
import NR53.WatchGateProgram
import NR53.WaitSpanStable

/-! Use the sparse physical state as the predicate environment for the pair of watch cursors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
open Head PriorityTree

abbrev Locator (F : Type) := (Data F × ℕ) × Tablet F
abbrev Switch (F : Type) := Probe (Locator F)

def asleep (v : Locator F) (i : ℕ) :=
  decide ((card (asOffice v.1.1 v.2) v.1.2 i).2.1 = 0)

def pathway (v : Locator F) := v.1.2 + access v.2.1.1.1

theorem route_budget (F : Type) [Field F] [DecidableEq F] :
    Budget (fun v : Locator F => (pathway v:ℝ)) := by
  intro v
  exact (access_budget (fun _ : Unit => v.2.1.1.1) ()).trans
    (Nat.cast_le.mpr (Nat.le_add_left ..))

theorem paid_asleep (F : Type) [Field F] [DecidableEq F] :
    Paid F id (fun j : Locator F × ℕ => asleep j.1 j.2) (fun j => (pathway j.1:ℝ)) := by
  have a := Paid.input (F:=F) (a:=@id (Locator F × ℕ)) (T:=fun j => (pathway j.1:ℝ))
  have m := paid_header a.fst.fst.fst a.fst.snd.fst a.fst.snd.snd.fst a.fst.snd.snd.snd.fst
    a.fst.fst.snd a.snd (fun _ => Nat.cast_le.mpr (Nat.le_add_left ..))
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))
  exact m.thenFixed (Fixed.var.snd.fst.eq (.num 0)) (fun j => route_budget F j.1)

theorem paid_switch (F : Type) [Field F] [DecidableEq F] :
    Paid F id (fun x : Switch F => choose asleep x)
      (fun x => (rate asleep pathway x:ℝ)) :=
  paid_choose (route_budget F) (paid_asleep F)

/-! Move the issuance frontier by the count between the previous and the newly detected boundary. -/
def travel (x : Switch F) :=
  let q := choose asleep x
  let p := x.2.1.1.2
  let m := OrderTree.Log.delta x.1.1.1 x.1.1.2 x.1.2.2 q.2
  (q,advanceTo p (p.1.2.1 + m))

theorem paid_travel (F : Type) [Field F] [DecidableEq F] :
    Paid F id (fun x : Switch F => travel x)
      (fun x => (rate asleep pathway x:ℝ)) := by
  let X := Switch F
  let t := fun x : X => (rate asleep pathway x:ℝ)
  have h (x : X) : (access x.1.1.1:ℝ) ≤ t x := Nat.cast_le.mpr (Nat.le_add_left ..)
  have b : Budget t := fun x => (access_budget (fun x : X => x.1.1.1) x).trans (h x)
  have r := (Paid.input (a:=@id X)).pair (paid_switch F)
  have a := Fixed.var (F:=F) (X:=X × Pointers × ℕ)
  have z := a.fst.fst
  let inp := fun x : X => (x,choose asleep x)
  have d := OrderTree.Log.paid_delta z.fst.fst z.fst.snd z.snd.snd a.snd.snd inp
  have v := Fixed.var (F:=F) (X:=(X × Pointers × ℕ) × ℕ)
  have w := v.fst.fst.snd.fst.fst.snd
  have y := w.fst.fst.pair ((w.fst.snd.fst.inc v.snd).pair w.fst.snd.snd)
  exact (r.pair (r.seq (d.mono h))).thenFixed (v.fst.snd.pair (y.pair w.snd)) b

theorem travel_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (Switch F) ((Pointers × ℕ) × Tablet F)) (c : ℕ), ∀ x,
      (prog.run x).1 = travel x ∧ (prog.run x).2 ≤ c * rate asleep pathway x := by
  obtain ⟨p,c,h⟩ := paid_travel F
  exact ⟨p,c,fun x => ⟨(h x).1,by
    exact_mod_cast (show ((p.run x).2:ℝ) ≤ (c:ℝ)*(rate asleep pathway x:ℝ) from (h x).2)⟩⟩

end NR53.Reserve.Splice
