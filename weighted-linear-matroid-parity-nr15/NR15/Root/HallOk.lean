import NR15.Root.HallMoved

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

structure Ok (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V : Finset ℕ) (e : ℕ → Role I F) (t : Bool → I) (P : Finset ℕ) : Prop
    extends Trial K h ρ S U R V e t where
  best : Best R (test K V e t (incoming e)) P

def mass (e : ℕ → Role I F) (t : Bool → I) (P : Finset ℕ) :=
  Bay.whole P (chosen e) t

variable (w : Ok K h ρ S U R V e t P)
include w

theorem Ok.apart_at : Separated e P := w.separated w.best.sub w.best.ok

theorem Ok.program : Bay.Plan K P V (domain e) (out e) (weight e) t :=
  w.plan w.best.sub w.best.ok.two w.apart_at

theorem Ok.picked : Proper h P V e (chosen e) := w.proper w.best

theorem Ok.selection : Bay.Chosen K P V (domain e) (chosen e) := w.chosen_at w.picked

theorem Ok.lifted (m : Moved K t R V P e v) : Best R (test K V e t v) P :=
  Tilt.Owned.exchange m.rights m.back w.best

theorem Ok.pivot : Nonsingular K (mass e t P) := by
  obtain ⟨v,r⟩ := w.move w.best
  exact w.program.regular w.selection r.rays (w.display w.best.sub w.apart_at v) (w.lifted r).ok

theorem Ok.screen (m : Moved K t R V P e v) (f : Flush K (mass e t P) B T) :
    Screen K (mass e t P) B T (Bay.inputs P V (chosen e) t) (Bay.sense P V (weight e))
      (Bay.stamp P (chosen e) (weight e)) (Bay.shaft P V v t)
      (table P V (logical K e v) (terminal K e (t true)) (terminal K e (t false))) :=
  w.program.screen w.selection m.rays (w.display w.best.sub w.apart_at v) (w.lifted m).ok f

end NR15.Root.Hall
