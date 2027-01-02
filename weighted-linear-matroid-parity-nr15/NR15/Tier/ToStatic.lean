import NR15.Tier.TnSched
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000
open Vault
variable {S : Table F}
set_option maxRecDepth 4000

def active (z : Agenda F) (t : ℕ) :=
  tracked z && (!localPair z || decide ((tag z).1 < t))

theorem active_iff : active z t = true ↔ attached z t := by
  simp [active,attached]

theorem fixed_now :
    Fixed F (fun p : Agenda F × ℕ => currentState p.1 p.2) := by
  have g : Fixed F (fun p : Agenda F × ℕ => (diary p.1,p.2)) := by wireStep
  have f : Fixed F (fun z : Solo.Ticket F × ℕ => Solo.partialState z.1 z.2) := by
    unfold Solo.partialState Solo.step Solo.rolledBack Solo.opens Solo.expires
    wireStep
  exact ((g.seq Solo.fixed_client).pair Fixed.var.snd).seq f

abbrev Fields (F : Type) :=
  ((ℕ × ℕ) × ℕ × ℕ) × (Store F × Agenda F) × (ℕ × ℕ × ℕ) × Mem ℕ × ℕ

def project (a : Fields F) (g : Pile F) :=
  entryPile a.2.1.2 a.1.2.2 a.1.1.1 g

def writePhase (a : Fields F) (base : Pile F) :=
  let k := a.1.1.1
  let h := a.1.1.2
  let pin := a.1.2.1
  let i := a.1.2.2
  let c := a.2.1.1
  let z := a.2.1.2
  let t := a.2.2.1.1
  let m := a.2.2.1.2.1
  let off := a.2.2.1.2.2
  let date := a.2.2.2.1
  let q := a.2.2.2.2
  let r := Spine.init (entryPin z i pin) k h (tag z) (fun _ => off) base
  extend (if localPair z then Vault.reset F else c) base.2.1 (item base 0) q r date t m

theorem fixed_project :
    Fixed F (fun v : Fields F × Pile F => project v.1 v.2) := by wireStep

theorem fixed_phase :
    Fixed F (fun v : Fields F × Pile F => writePhase v.1 v.2) := by wireStep

def output (a : Fields F) (c : Store F) (s : Solo.State F) :=
  if decide (a.1.1.1 = a.1.1.2) || active a.2.1.2 a.2.2.1.1 then c
  else if localPair a.2.1.2 then Vault.single (unitShelf a.1.2.2 a.1.1.1 (Solo.coil s))
  else a.2.1.1

theorem fixed_output :
    Fixed F (fun v : Fields F × Store F × Solo.State F => output v.1 v.2.1 v.2.2) := by wireStep

def submit (s : Sheet) (a : Fields F) :=
  Vault.fly s a.2.1.1 a.2.2.2.2 a.2.1.2 a.1.2.2 a.1.1.1 a.1.1.2 a.1.2.1
    a.2.2.2.1 a.2.2.1.1 a.2.2.1.2.1 a.2.2.1.2.2

theorem submit_eq (s : Sheet) (a : Fields F) :
    submit s a = output a (writePhase a (project a (Vault.header s a.2.1.1)))
      (currentState a.2.1.2 a.2.2.1.1) := by
  simp only [submit,output,Vault.fly,Bool.or_eq_true,active_iff,decide_eq_true_eq]
  rfl

end NR15.Chamber.Desk

