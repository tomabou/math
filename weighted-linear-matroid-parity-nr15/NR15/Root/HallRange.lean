import NR15.Root.HallSocket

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

/-- Stability of the physical ordering under deletion and column redirection. -/
structure Range (V : Finset ℕ) (e : ℕ → Role I F) : Prop where
  interval : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, i < j → j < k → (e i).area = (e k).area →
    (e i).area = (e j).area
  unique : ∀ i ∈ V, ∀ j ∈ V, ∀ T l m, e i = .second T l m → e j = .second T l m → i = j
  localAt : ∀ i ∈ V, On (e i).area (weight e i)

structure Raw (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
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
  first : ∀ i ∈ V, ∀ T l g L u N, e i = .first T l g L u N →
    ∀ w ∈ L, ∃ j ∈ V, i < j ∧ ∃ L' N', e j = .first T l g L' w N'
  base : ∀ i ∈ V, ∀ T l g L u N, e i = .first T l g L u N →
    ∃ j ∈ V, ∃ L' w, e j = .first T l g L' w []
  second : ∀ i ∈ V, ∀ T l m, e i = .second T l m →
    ∀ j ∈ T, j ≠ l → ∃ k ∈ V, e k = .second T l j ∧
      (ρ m < ρ j → i < k) ∧ (i < k → ρ m ≤ ρ j)
  block : Range V e
  wall : ∀ i ∈ V, ∀ j ∈ V, Disjoint (e i).area (e j).area → ∀ x y,
    Unseen (domain e i) (weight e i) x → Unseen (domain e j) (weight e j) y →
    Hollow.link K x y = 0

theorem File.raw (w : File K h ρ S U R V e) (r : Range V e) :
    Raw K h ρ S U R V e :=
  ⟨w.yard,w.apart,w.sub,w.rank,w.order,w.source,w.units,w.valid,w.bounded,w.covered,
    w.split,w.first,w.base,w.second,r,fun i p j q z _ _ =>
      w.wall (w.sub p) (w.sub q)
        (fun g => w.distinct (w.sub p) (w.sub q) z (by rw [g])) z⟩

end NR15.Root.Hall
