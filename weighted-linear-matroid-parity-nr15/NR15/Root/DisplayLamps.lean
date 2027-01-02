import NR15.Root.DisplayMoves
import NR15.Root.TurnRefill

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

open NR15.Root.Display
variable {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
  {B₀ : Gate.Board} {Y₀ : Cards F} {r : ℕ → ℕ} {τ : ℕ}

def lamps (v : View F) (y : Answer) : Lamps :=
  (tab false (2*total v) (aboard v y),mapTo v y,pigment v)

theorem quick_lamps : Quick F (fun x : View F × Answer => 2*total x.1)
    (fun x => lamps x.1 x.2) := by
  refine Quick.pair ?_ (quick_map.pair ?_)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : (View F × Answer) × ℕ => aboard x.1.1 x.1.2 x.2) by circuit)
  exact Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : (View F × Answer) × ℕ => paint x.1.1 x.2) by circuit)

variable (d : Record M W U o a rank γ id v y₀)
include d

theorem Record.test_lamp (u : x ∈ S) (r : Realm rank o b S h) (p : x ≠ h x) :
    (lamps v y₀).1 (slot v id x) = true ↔ x ∈ activeSet rank o a S := by
  have k := d.stock b U (world_sub (realm_world r u))
  obtain ⟨i,c,rfl⟩ := r.left u p
  dsimp only [lamps]
  rw [tab_in _ _ (d.real k).1,d.aboard d.current k,active_tip,and_iff_right u]
  exact in_world

theorem Record.owner_lamp (u : x ∈ S) (r : Realm rank o a S h) :
    (lamps v y₀).2.1 (slot v id x) = slot v id (h x) ∧
    (lamps v y₀).2.2 (slot v id (h x)) = color γ (h x) := by
  refine ⟨d.named d.current r x u,d.pigment _ (d.stock a U (world_sub (realm_world r ?_)))⟩
  exact r.all _ u _ (r.idem x)

theorem Record.printed (b₀ : Filed rank o a (W \ U) id γ v z₀ D₀ n l p₀ q₀)
    (u : Display M W U o a rank id v D₀) (sub : S ⊆ world rank o a (W \ U)) (m : ℕ) :
    Printed (remaining M o a U) S (slot v id) (color γ) (capacity v) m z₀
      (overlay (capacity v) m D₀ z₀) :=
  NR15.Root.Display.printed b₀ d.graded (Visible.sub u (sub.trans world_sub))
    (fun _ h => d.scope _ (d.stock a U (world_sub (sub h))))
    (fun _ h _ t => current_permit (sub h) (t.trans sub) _) m

end NR15.Root.Board
