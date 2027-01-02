import NR15.Root.MdLine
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
  (v : Tilt.Pack n N₀ H₀ a₁' b M₀ d θ π (z.tone n) z.tape D₀ p₀ z.bits)

open NR53.Branched.Refill NR15.Root.Carve NR15.Root.Slice NR15.Root.Pivot
open NR53.Phys NR53.Postorder.Split NR53.Postorder.Split.Pages.Compressed
variable {a' m : ℕ}

variable {a' m : ℕ} {D₁ : Postorder.Split.Table} {p₁ : Mem ℕ}
  {a₃ : Upper (Fin n)} {P' : FamilyOut F (Fin n)}
  {E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K₀ C₀ : Matrix (Fin n) (Fin n) F} {V₀ : Grid F}
local notation "desc" => tree d I
local notation "darkSlots" => coldTape z r

open NR15.Root.Tilt
open NR53.Repair NR53.Repair.Actual.Forest NR15.Filtered


local notation "dense" => Spin.physical (forestForm M A₀)
local notation "α₀" => activeTape z r
local notation "β₀" => coldTape z r
local notation "ρ₀" => cover z r
local notation "κ₀" => tape z
local notation "β₁" => Tidy.clip n (tape z) (rest z r)
local notation "α₁" => Tidy.clip n (tape z) (kept z r)

open NR53.Repair.Actual.Middle.Veil.Release
def fake (n : ℕ) (z : Lens F) : Flip.Board F := (n,z.bits,fun _ _ => 0)

def coldJob (n : ℕ) (z : Lens F) (r : Size) (old : Shelf F)
    (D : Postorder.Split.Table) (p : Mem ℕ) :=
  let x := Tidy.shelf n z.tape D p (z.rest r)
  primer (z.store r old (fake n z)) x.thin x.positions

def hotJob (n : ℕ) (z : Lens F) (r : Size) (old : Shelf F)
    (D : Postorder.Split.Table) (p : Mem ℕ) :=
  let x := Tidy.shelf n z.tape D p (z.kept r)
  primer (coating (z.dressAt r old) (fake n z)) x.thin x.positions

def archive (n : ℕ) (z : Lens F) (r : Size) (old : Shelf F)
    (D : Postorder.Split.Table) (p : Mem ℕ) (V : Grid F) :=
  let x := report (coldJob n z r old D p)
  wheel (z.store r old (fake n z)) (strips n z.depth z.bits (z.cover r) V) x.2.1 x.2.2

def exposure (n N H a b M : ℕ) (z : Lens F) (r : Size) (old : Shelf F)
    (D : Postorder.Split.Table) (p : Mem ℕ) (V : Grid F) :=
  let x := report (coldJob n z r old D p)
  Road.go n N H a (b+1) M (z.coldTape r) x.2.1 x.2.2 z.bits
    (residue n z.depth z.bits (z.cover r) V)

def showcase (n N H a b M : ℕ) (z : Lens F) (r : Size) (old : Shelf F)
    (D : Postorder.Split.Table) (p : Mem ℕ) (V : Grid F) :=
  let y := report (hotJob n z r old D p)
  wheel (refreshed (coating (z.dressAt r old) (fake n z)))
    (exposure n N H a b M z r old D p V) y.2.1 y.2.2

local notation "coldP" => coldJob n z r old D₀ p₀
local notation "hotP" => hotJob n z r old D₀ p₀
local notation "il" => Prod.fst (Prod.snd (report (coldP)))
local notation "pl" => Prod.snd (Prod.snd (report (coldP)))
local notation "ih" => Prod.fst (Prod.snd (report (hotP)))
local notation "ph" => Prod.snd (Prod.snd (report (hotP)))
local notation "shelf1" => Tidy.shelf n (κ₀) D₀ p₀ (rest z r)
local notation "shelf2" => Tidy.shelf n (κ₀) D₀ p₀ (kept z r)

theorem wheel_cold {b : Flip.Board F} (a : b.1 = n) (g : b.2.1 = z.bits) :
    wheel (z.store r old b) (strips n z.depth z.bits (ρ₀) V₀) (il) (pl) =
    archive n z r old D₀ p₀ V₀ := by
  rcases b with ⟨i,w,q⟩
  change i = n at a
  change w = _ at g
  subst i w
  rfl

theorem wheel_hot {b₁ : Flip.Board F} (a : b₁.1 = n) (g : b₁.2.1 = z.bits) :
    wheel (refreshed (coating (z.dressAt r old) b₁))
      (exposure n N₀ H₀ a₁' b M₀ z r old D₀ p₀ V₀) (ih) (ph) =
    showcase n N₀ H₀ a₁' b M₀ z r old D₀ p₀ V₀ := by
  rcases b₁ with ⟨i,w,q⟩
  change i = n at a
  change w = _ at g
  subst i w
  rfl

include e v

theorem Ready.across (q : Anchored N₀ H₀ a₁' c ρ s₀)
    (a : Tilt.Limit n N₀ H₀ a₁' b m)
    (y : Slice.Depth n (α₀) (Weave.marked N₀ H₀ b s₀ (α₀)) (m*m)) :
    let w := shelf2
    Tilt.First n N₀ H₀ a₁' b m c ρ s₀ (α₀) w.thin w.positions z.bits := by
  refine e.allotted v.toStored a v.count v.rows v.run (z.kept r)
    (Weave.expose e.freeze.canonical.filling v.strong).1 ?_ q (Or.inl y)
  have z : c.zone = d.zone := congrArg Spin.Structure.zone e.freeze.canonical.same
  rw [z]
  exact v.pair

include u

set_option maxHeartbeats 1700000 in
theorem Ready.prepare_lower
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ P' E')
    (w : Partners a₁.zone) (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (len : (darkSlots).1 = a₁.nodes) {b₁ : Flip.Board F}
    (v₁ : Shelf.Ok (z.store r old b₁) a₁ (locked c.hidden r₁)
      θ π π₁ s₀ P' E' (nilForm F n))
    (r₀ : b₁.2.1 = z.bits) :
    Tilt.Pack n N₀ H₀ a₁' b M₀ a₁ θ π s₀ (β₀) (il) (pl) z.bits ∧
    Tilt.Enabled (coldP) N₀ H₀ b M₀ := by
  let q := shelf1
  have h : Tilt.First n N₀ H₀ a₁' b M₀ a₁ θ s₀ (z.store r old b₁).old q.thin q.positions
      (z.store r old b₁).board.2.1 := by
    change Tilt.First _ _ _ _ _ _ _ _ _ _ _ _ b₁.2.1
    rw [r₀]
    exact e.sleep v s w
  have idle₁ := Tilt.wait_idle h v₁ (e.cold_vote u v fr s len)
  have idle₂ := Tilt.enabled h v₁
  have t : primer (z.store r old b₁) q.thin q.positions = (coldP) := by
    have a : b₁.1 = n := v₁.width
    rcases b₁ with ⟨i,w,q⟩
    change i = n at a
    change w = _ at r₀
    subst i w
    rfl
  rw [t] at idle₁ idle₂
  refine ⟨?_,idle₂⟩
  rw [← r₀]
  exact idle₁

set_option maxHeartbeats 1800000 in
theorem Ready.prepare_upper
    (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (q : Anchored N₀ H₀ a₁' c ρ s₀)
    (a : Tilt.Limit n N₀ H₀ a₁' b m)
    (y : Slice.Depth n (α₀) (Weave.marked N₀ H₀ b s₀ (α₀)) (m*m))
    {b₁ : Flip.Board F}
    (v₁ : Shelf.Ok (coating (z.dressAt r old) b₁) c (newName c r₁ ρ)
        ρ π₁ τ s₀ Q' A₁ M)
    (r₀ : b₁.2.1 = z.bits)
    (g : NR15.Root.Match.Lined s₀ (lowTable (α₀) z.bits N₀ H₀ a₁'
      (Spin.physical (forestForm M A₁))) V₀) :
    Tilt.Enabled (hotP) N₀ H₀ b m ∧
    ∃ τ' Q₂ G C, Tilt.StoredRoll n N₀ H₀ a₁' b m
      (refreshed (coating (z.dressAt r old) b₁)) V₀ (ih) (ph) c (newName c r₁ ρ) ρ π₁ τ' s₀ Q₂ G C ∧
      (∀ i ∉ c.zone, τ' i = τ i) ∧
      forestForm C G = forestForm M A₁ ∧
      Weave.Shadow s₀ (α₀) s₀ (refreshed (coating (z.dressAt r old) b₁)).old := by
  let q₀ := shelf2
  let t := coating (z.dressAt r old) b₁
  have h : Tilt.First n N₀ H₀ a₁' b m c ρ s₀ t.old q₀.thin q₀.positions t.board.2.1 := by
    change Tilt.First _ _ _ _ _ _ _ _ _ _ _ _ b₁.2.1
    rw [r₀]
    exact e.across v q a y
  have e₀ : primer t q₀.thin q₀.positions = (hotP) := by
    have a : b₁.1 = n := v₁.width
    unfold t
    rcases b₁ with ⟨i,w,q⟩
    change i = n at a
    change w = _ at r₀
    subst i w
    rfl
  have g₀ : NR15.Root.Match.Lined s₀ (lowTable t.old t.board.2.1 N₀ H₀ a₁'
      (Spin.physical (forestForm M A₁))) V₀ := by
    change NR15.Root.Match.Lined _ (lowTable _ b₁.2.1 _ _ _ _) _
    rw [r₀]
    exact g
  have idle₁ := Tilt.activate h v₁ (e.holds_up u v fr v₁.tape) g₀
  have idle₂ := Tilt.enabled h v₁
  rw [e₀] at idle₁ idle₂
  obtain ⟨τ',Q₂,G,C,h₀,h₁,h₂,h₃,_⟩ := idle₁
  exact ⟨idle₂,τ',Q₂,G,C,h₀,h₁,h₂,h₃⟩

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
