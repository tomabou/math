import NR15.Root.HallProject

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

variable {E J D H : Finset ℕ}

def Safe (e : ℕ → Role I F) (P V : Finset ℕ) (i : ℕ) :=
  ∀ j ∈ P ∩ V, (e i).area = (e j).area → (e j).tier ≠ true

def echo (K : Matrix I I F) (e : ℕ → Role I F) (t : Bool → I) (P : Finset ℕ)
    (i j : ℕ) :=
  -(trim (chosen e j) (weight e j) ⬝ᵥ shiftAt K (mass e t P) (out e i))

def motion (K : Matrix I I F) (R V : Finset ℕ) (e : ℕ → Role I F)
    (t : Bool → I) (P E : Finset ℕ) (C : Columns F) :=
  Pivot R V (logical K e (incoming e)) C (terminal K e (t true)) (terminal K e (t false))
    P E (fun _ => 0)

def arrived (K : Matrix I I F) (R V : Finset ℕ) (e : ℕ → Role I F)
    (t : Bool → I) (P : Finset ℕ) (C : Columns F) :=
  Reach R V C (terminal K e (t true)) (terminal K e (t false)) P

theorem echo_mark (P : Finset ℕ) (j : ↥P) :
    echo K e t P i j.val = -Hollow.mark (Bay.stamp P (chosen e) (weight e))
      (shiftAt K (mass e t P) (out e i)) j := rfl

theorem File.hit_second (w : File K h ρ S U R V e) (z : j ∈ V) (q : e j = .second T l m)
    (a : i ∈ R) (p : (e i).area = (e j).area) :
    K (out e i) l = 0 := by
  have b := w.valid _ z
  have u := w.atPin a
  rw [p,q] at u
  rw [q] at b
  have r := w.yard.pin (w.bounded _ z (p ▸ w.atPin a))
  rw [(b.1.2 _).mp u] at r
  rw [w.yard.form.entry,r,neg_zero]

end NR15.Root.Hall
