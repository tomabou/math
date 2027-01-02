import NR15.Root.HallLocal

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

/-- Logical positions before reachability pruning. Groups are identified
by their disjoint supports, independently of the numerical layout. -/
structure File (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V : Finset ℕ) (e : ℕ → Role I F) : Prop where
  yard : Yard K h S
  apart : Disjoint S U
  sub : V ⊆ R
  rank : Ranked h ρ
  order : DP.Ordered R V
  source : ∀ i ∈ R \ V, ∃ l ∈ U, e i = .source l
  units : ∀ l ∈ U, ∃ i ∈ R \ V, e i = .source l
  valid : ∀ i ∈ V, (e i).Valid K h ρ
  bounded : ∀ i ∈ V, (e i).area ⊆ S
  covered : ∀ l ∈ S, ∃ i ∈ V, l ∈ (e i).area
  split : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (e i).area (e j).area ∨
    i ∈ V ∧ j ∈ V ∧ (e i).region = (e j).region
  later : ∀ i ∈ V, ∀ j ∈ V, i < j → Disjoint (e i).area (e j).area →
    ∀ x, Unseen (e i).zone (e i).control x → ∀ l ∈ (e j).area, (K *ᵥ x) l = 0
  first : ∀ i ∈ V, ∀ T l g L u N, e i = .first T l g L u N →
    ∀ w ∈ L, ∃ j ∈ V, i < j ∧ ∃ L' N', e j = .first T l g L' w N'
  base : ∀ i ∈ V, ∀ T l g L u N, e i = .first T l g L u N →
    ∃ j ∈ V, ∃ L' w, e j = .first T l g L' w []
  second : ∀ i ∈ V, ∀ T l m, e i = .second T l m →
    ∀ j ∈ T, j ≠ l → ∃ k ∈ V, e k = .second T l j ∧
      (ρ m < ρ j → i < k) ∧ (i < k → ρ m ≤ ρ j)

def domain (e : ℕ → Role I F) (i : ℕ) := (e i).zone
def out (e : ℕ → Role I F) (i : ℕ) := (e i).pin
def weight (e : ℕ → Role I F) (i : ℕ) := (e i).control
def incoming (e : ℕ → Role I F) (i : ℕ) := (e i).input
def chosen (e : ℕ → Role I F) (i : ℕ) := (e i).patch

def patchRow (K : Matrix I I F) (e : ℕ → Role I F) (j i : ℕ) : I → F :=
  if (e i).area = (e j).area then 0 else K (out e i)

def logical (K : Matrix I I F) (e : ℕ → Role I F) (v : ℕ → I → F) :
    Columns F := fun j => Tilt.col (patchRow K e j) (v j)

def terminal (K : Matrix I I F) (e : ℕ → Role I F) (l : I) : Col F :=
  fun i => K (out e i) l

end NR15.Root.Hall
