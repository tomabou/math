import NR15.Root.MdChill
import NR15.Root.MdIdle
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}




open NR15.Root.Mid
variable {start : V → ℕ} {r₁ : Fin n → Fin n}
local notation "ops" => (fun g => Ticket.operator (cards g))
local notation "cores" => (fun g => Ticket.core (cards g))

variable {board : Flip.Board F} {old : Shelf F}
variable {η : Fin n → ℤ} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {k : ℕ} {δ : ℤ}
variable {R₀ p h : ℕ} {J : Selection p} {S : Selection R₀} {a : Layout p S n}
  {A : Mat F R₀ p} {w : Fin p → ℤ} {L : Prices R₀ h}

variable {start : V → ℕ}
open Spin.Fold NR15.Root.Weave NR53.Branched.Reduce NR53.Branched.Reduce.Peel

theorem Silent.mighty (s : Silent μ θ π χ Γ start time cards o a₂ S₀ Q A₀)
    (y : ∀ g ∈ S₀, Strong (Γ g) ∧ ¬Tiny (Γ g).zone) : Strong a₂ := by
  induction s with
  | void => rfl
  | chosen g => exact y _ (mem_singleton_self g)
  | merge _ _ _ _ i j =>
    exact ⟨i (fun g t => y g (mem_union_left _ t)),j (fun g t => y g (mem_union_right _ t))⟩

theorem Silent.sites' (s : Silent μ θ π χ Γ start time cards o a₂ S₀ Q A₀)
    {l : ℤ} {β : Spin.Structure (Fin n)} :
    a₂.Site l β ↔ ∃ g ∈ S₀, (Γ g).Site l β := by
  induction s with
  | void => simp [Upper.Site]
  | chosen => simp [Upper.Site]
  | merge _ _ _ _ i j => rw [Upper.Site,i,j];simp only [mem_union];aesop

namespace Cut
namespace Lens
variable {z : Lens F} {I : Finset ℕ} {r : Size} {tickets : vertices I → Ticket F n}
variable {t : ℕ} {order : List (vertices I)}

local notation "s₀" => (tone z n)


open NR53.Repair.Actual NR15.Root NR15.Root.Labels NR15.Root.Tidy
variable [NeZero n] {N₀ H₀ a₁' b M₀ : ℕ} {D₀ : Postorder.Split.Table} {p₀ : Mem ℕ}
  {r₁' : Fin n → Fin n}

variable (e : Ready z r c d I θ π τ Q A₀)
  (u : loaded z r c d I θ π τ Q A₀ tickets)
  (v : Pivot.Tray n N₀ H₀ a₁' b M₀ d θ π (z.tone n) z.tape D₀ p₀ z.bits)

open NR53.Branched.Refill NR15.Root.Carve NR15.Root.Slice NR15.Root.Pivot
open NR53.Phys NR53.Postorder.Split NR53.Postorder.Split.Pages.Compressed
variable {a' m : ℕ}
include e

theorem Ready.anchored (q : r = Slice.sort N₀ H₀ (a'+2)) :
    Anchored N₀ H₀ a' c ρ s₀ := by
  intro l U g i _
  subst r
  exact larger (e.freeze.space.2 g).1.1 _

theorem Ready.granted (p : Pivot.Stored n d π (z.tone n) z.tape D₀ p₀ z.bits)
    (a : Pivot.Space n N₀ H₀ a' b m)
    (t : z.tape.1 ≤ N₀) (s : 100*Fintype.card {i : Fin n // s₀ i = true}+10 ≤ H₀*H₀)
    (u : D₀.1 + 1 ≤ H₀*H₀ - Fintype.card {i : Fin n // s₀ i = true})
    (h : Mem Bool)
    (pow : Strong a₁) (par : Partners a₁.zone)
    (cut : Anchored N₀ H₀ a' a₁ ρ s₀)
    (y : Slice.Relaxed n (z.trim h) s₀ D₀ (Weave.marked N₀ H₀ b s₀ (z.trim h)) (m*m)) :
    let w := Tidy.shelf n z.tape D₀ p₀ h
    Starter n N₀ H₀ a' b m a₁ ρ s₀ (z.trim h) w.thin w.positions z.bits := by
  refine ⟨pow,par,filtered_compact p.cpt h,?_,?_,?_,a,cut,y.map id le_rfl (Or.inl (Nat.add_le_add_right (rank_le _ _) 1)),?_,s,?_⟩
  · rw [e.agrees h];exact copied_pad p.pad h
  · rw [e.agrees h];exact copied_short p.short h
  · rw [e.agrees h];exact trimmed (m:=h) p.bound.sound
  · rw [e.agrees h];exact copied_count (n:=n) t h
  exact le_trans (Nat.add_le_add_right (rank_le _ _) 1) u

include v

theorem Ready.asleep
    (w : Silent (orderTag n (z.coldTape r)) θ π (signs s₀) (tree d I)
      (z.coldStart r d I) (wait d I) tickets 0 a₁ univ Q' A₁)
    (p : Partners a₁.zone) :
    let u := Tidy.shelf n z.tape D₀ p₀ (z.rest r)
    Starter n N₀ H₀ a₁' b M₀ a₁ θ s₀ (z.coldTape r) u.thin u.positions z.bits := by
  have g := e.freeze.canonical.filling
  refine e.granted v.toStored v.room v.count v.rows v.run (z.rest r)
    (w.mighty fun i h => ⟨(Weave.expose g v.strong).2 i h,e.wide v.cpt i⟩) p ?_ ?_
  · exact fun _ _ k => v.leaves (g.sites.mpr (w.sites'.mp k))
  · rw [e.agrees (z.rest r)]
    exact v.tally.map (fun h => copied_depth h _) le_rfl (Or.inl le_rfl)

theorem Ready.awake (q : r = Slice.sort N₀ H₀ (a'+2))
    (a : Pivot.Space n N₀ H₀ a' b m)
    (y : Slice.Depth n (z.activeTape r) (Weave.marked N₀ H₀ b s₀ (z.activeTape r)) (m*m)) :
    let w := Tidy.shelf n z.tape D₀ p₀ (z.kept r)
    Starter n N₀ H₀ a' b m c ρ s₀ (z.activeTape r) w.thin w.positions z.bits := by
  refine e.granted v.toStored a v.count v.rows v.run (z.kept r)
    (Weave.expose e.freeze.canonical.filling v.strong).1 ?_ (e.anchored q) (Or.inl y)
  have z : c.zone = d.zone := congrArg Spin.Structure.zone e.freeze.canonical.same
  rw [z]
  exact v.pair

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
