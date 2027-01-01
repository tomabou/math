import FastLDMI.Execution.Console.Activity

/-! # Equivalence at storage, engine, and elementary operation boundaries -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {Γ Δ Θ A B C K : Type} {m i n x y : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}

open Wires (Aligned)

structure Covers (b : Book p) (f : Fragment) (r : ProgramList b → Prop) : Prop where
  forward : ∀ ⦃l⦄, f.proceeds l → ∃ q, r q ∧ Aligned b l q
  backward : ∀ ⦃q⦄, r q → ∃ l, f.proceeds l ∧ Aligned b l q

theorem Represents.covers {op : Action A} {f : Plan op} {d : Routine m i K Γ A}
    {x : Γ} (a : Represents b f d x) {y : A} {k : ℕ} (e : op y k) :
    Covers b (.effect f y k e) (d.Run b x y) :=
  ⟨fun _ h => a.forward h,fun _ h => a.backward h⟩

theorem simple_covers (b : Book p) {h : 0 < m} {u : Simple} {v : Piece}
    (e : simple v = some u) : Covers b (.unit v) ((Activity.one u).Run b h) := by
  constructor
  · intro l w
    change l = [v] at w
    subst l
    exact ⟨_,rfl,outer b e⟩
  · intro q a
    change q = [.outer u] at a
    subst q
    exact ⟨_,rfl,outer b e⟩

theorem interface_ok (b : Book p) {h : 0 < m}
    (a : Leaf (Raw.storage h p) (Raw.machine p)) :
    Covers b ((installed h p).content a) ((interface a).Run b h) := by
  cases a with
  | entry e =>
    cases e with
    | field e | build e => exact simple_covers b (v:=.step e) rfl
    | forest x u => exact (forest_ok b h x).covers u.run
    | mount z u => exact (start_ok b h z).covers u.run
  | engine e =>
    cases e with
    | instruction e => exact simple_covers b (v:=.step e) rfl
    | command c => exact (body_ok b c.source.tree c.source.raw c.request).covers c.run
  | retrieval x u => exact (bits_ok b h x).covers u.run
  | finalOp o => exact simple_covers b (v:=.digit o) rfl
  | field e => exact simple_covers b (v:=.step e) rfl

end
end FastLDMI.Console
