import NR15.Root.StockVia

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
variable {y₁ : Answer} {l₁ : ℕ}

theorem quick_markers {X : Type} {v : X → View F} {r : X → ℕ → Bool}
    (p : Fixed F v) (g : Fixed F (fun x : X × ℕ => r x.1 x.2)) :
    Quick F (fun x => 2*total (v x)) (fun x => markers (v x) (r x)) := by
  have q : Fixed F (fun x => 2*total (v x)) := p.seq
    (show Fixed F (fun v : View F => 2*total v) by circuit)
  have y := ((Quick.fixed _ Fixed.var).pair (quick_list q))
  let h := fun x : (X × Stack) × ℕ => genuine (v x.1.1) x.2 && r x.1.1 x.2
  have m : Fixed F h := by
    have c := ((Fixed.left.fst.seq p).pair (show Fixed F (fun x : (X × Stack) × ℕ => x.2) by circuit)).seq
      (show Fixed F (fun x : View F × ℕ => genuine x.1 x.2) by circuit)
    have b : Fixed F (fun x : (X × Stack) × ℕ => r x.1.1 x.2) :=
      (show Fixed F (fun x : (X × Stack) × ℕ => (x.1.1,x.2)) by circuit).seq g
    exact (c.pair b).seq (show Fixed F (fun z : Bool × Bool => z.1 && z.2) by circuit)
  exact y.seq (show Quick F (fun a : X × Stack => a.2.1)
      (fun a => Spine.picked a.2 (fun k => h (a,k))) from
    Stack.paid_take _ Fixed.right m (Quick.unit _)
      (fun _ => le_add_of_nonneg_right zero_le_one)) (fun _ => rfl)

theorem quick_roster : Quick F (fun x : View F × Answer => 2*total x.1)
    (fun x => roster x.1 x.2) := quick_markers (by circuit) (by circuit)

theorem quick_via : Quick F (fun x : View F × Answer × Answer => 2*total x.1)
    (fun x => via x.1 x.2.1 x.2.2) := quick_markers (by circuit) (by circuit)

theorem quick_pigment : Quick F (fun x : View F => 2*total x) pigment :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : View F × ℕ => paint x.1 x.2) by circuit)

theorem quick_priority : Quick F (fun x : View F => 2*total x) priorityAt :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : View F × ℕ => priceTag x.1 x.2) by circuit)

theorem quick_map : Quick F (fun x : View F × Answer => 2*total x.1)
    (fun x => mapTo x.1 x.2) :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : (View F × Answer) × ℕ => leader x.1.1 x.1.2 x.2) by circuit)

end NR15.Root.Board
