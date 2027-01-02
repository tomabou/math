import NR15.Root.CarrierValue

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
open Vault Carrier Port
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {z₀ z₁ : Notes F} {p₀ q₀ k₀ : ℕ}

def capacity (v : Port.View F) := 2*total v+1

def Away (x : Axis I Y) (S : Finset (Axis I Y)) :=
  ∀ b i, x = plug I b i → tip I b i ∉ S

def Permit (rank : ∀ i,Y i → ℕ) (o a : ∀ i,Y i) (W : Finset I)
    (e : Axis I Y → ℕ) (i : ℕ) (S : Finset (Axis I Y)) :=
  S ⊆ stock rank o a W ∧ ∃ x ∈ stock rank o a W, e x = i ∧ Away x S

theorem away (h : x ∈ world rank o a W) (q : S ⊆ world rank o a W) : Away x S := by
  rintro b i rfl t
  have y : b i = a i := (in_world.mp h).2
  have z := at_tip.mp (world_sub (q t))
  exact z.ne (congrArg _ y.symm)

theorem current_permit (h : x ∈ world rank o a W) (q : S ⊆ world rank o a W)
    (e : Axis I Y → ℕ) : Permit rank o a W e (e x) S :=
  ⟨q.trans world_sub,x,world_sub h,rfl,away h q⟩

theorem permit_mono (g : Slots.First rank o) (r : Slots.Weak rank a b) (m : Z ⊆ W)
    {e : Axis I Y → ℕ} (d : Permit rank o b Z e l S) : Permit rank o a W e l S := by
  obtain ⟨u,x,t,v,h⟩ := d
  exact ⟨u.trans (stock_mono g r m),x,stock_mono g r m t,v,h⟩

abbrev Admissible (rank : ∀ i,Y i → ℕ) (o a : ∀ i,Y i) (W : Finset I)
    (id : Plain I Y → ℕ) (γ : Plain I Y → Bool) (v : View F) (y : Answer) (D : Factors F) :=
  Base (slot v id) (color γ) (capacity v) (lot v y) (Port.base D)
    (Permit rank o a W (slot v id))

abbrev Filed (rank : ∀ i,Y i → ℕ) (o a : ∀ i,Y i) (W : Finset I)
    (id : Plain I Y → ℕ) (γ : Plain I Y → Bool) (v : View F) (z : Notes F) (D : Factors F)
    (n l p q : ℕ) :=
  Carrier.Ready (slot v id) (color γ) (capacity v) (TF.scale n)
    (Permit rank o a W (slot v id)) D z (capacity v+l) p q

theorem late_late (r : Slots.Weak rank a b) (d : Later rank b x) : Later rank a x := by
  obtain ⟨c,i,rfl,u⟩ := later_plug d
  exact lt_of_le_of_lt (rank_le r i) u

end NR15.Root.Board
