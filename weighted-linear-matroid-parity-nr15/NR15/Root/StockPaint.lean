import NR15.Root.StockFlag

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
def paint (v : View F) (j : ℕ) : Bool :=
  if j < total v then decide (j < black v) else !decide (label v j < black v)

def priceTag (v : View F) (j : ℕ) := if j < total v then height v j else 0

def chief (v : View F) (j : ℕ) := own v (label v j)

def currentTip (v : View F) (y : Answer) (j : ℕ) := y.2.1 (chief v j)

def leader (v : View F) (y : Answer) (j : ℕ) :=
  let t := currentTip v y j
  if t = 0 then chief v j else total v + (t-1)

def pigment (v : View F) := tab false (2*total v) (paint v)
def priorityAt (v : View F) := tab 0 (2*total v) (priceTag v)
def mapTo (v : View F) (y : Answer) := tab 0 (2*total v) (leader v y)

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.paint (u : x ∈ Board.stock rank o o W) :
    Board.paint v (slot v id x) = color γ x := by
  have p := w.foot u
  have z := w.color _ (plain_present w.first u)
  rw [Board.paint,w.label_eq u]
  rcases x with i|i
  · change id i < total v at p
    change id i < black v ↔ γ i = true at z
    simp [slot,p,z,Board.color]
  change id (.inr i) < black v ↔ γ (.inr i) = true at z
  simp [slot,plainOf,z,Board.color]

theorem Setup.pigment : Paint (slot v id) (color γ) (Board.stock rank o o W) (Board.pigment v) :=
  fun _ u => (tab_in _ _ (w.real u).1).trans (w.paint u)

theorem Setup.price (u : x ∈ Board.stock rank o o W) :
    priceTag v (slot v id x) = priority I rank x := by
  have p := w.foot u
  have z := w.height _ (plain_present w.first u)
  rcases x with i|i
  · change id i < total v at p
    change height v (id i) = Port.price rank i at z
    rw [priceTag,show slot v id (.inl i) = id i from rfl,ite_eq_left p,z]
    cases i <;> rfl
  simp [priceTag,slot,priority]

theorem Setup.priorityAt (u : x ∈ Board.stock rank o o W) :
    Board.priorityAt v (slot v id x) = priority I rank x :=
  (tab_in _ _ (w.real u).1).trans (w.price u)

theorem Setup.chief (u : x ∈ Board.stock rank o o W) :
    Board.chief v (slot v id x) = id (stem (plainOf x)) := by
  rw [Board.chief,w.label_eq u,w.own _ (plain_present w.first u)]

theorem Setup.current (a₀ : Returns id o a W (W \ U) l y₀)
    (u : x ∈ Board.stock rank o o W)
    (m : stem (plainOf x) = .inl (.inr i)) :
    currentTip v y₀ (slot v id x) = Port.chosen id o a i := by
  rw [currentTip,w.chief u,m,a₀.arm]

theorem Setup.lead (a₀ : Returns id o a W (W \ U) l y₀)
    (u : x ∈ Board.stock rank o o W)
    (m : stem (plainOf x) = .inl (.inr i)) :
    leader v y₀ (slot v id x) = slot v id (pivot I o a i) := by
  simp only [leader,w.current a₀ u m,w.chief u,m,Port.chosen,pivot]
  split <;> simp [slot,hub,plug]

theorem Setup.named (a₀ : Returns id o a W (W \ U) l y₀) (r : Realm rank o a S h) :
    Names (slot v id) h S (mapTo v y₀) := by
  intro x u
  have t := w.stock a U (world_sub (realm_world r u))
  obtain ⟨i,b,_,_,m,x⟩ := r.form x u
  rw [mapTo,tab_in _ _ (w.real t).1,m]
  apply w.lead a₀ t
  rcases x with k|k
  · rw [k,pivot]; split <;> rfl
  rw [k]; rfl

end NR15.Root.Board
