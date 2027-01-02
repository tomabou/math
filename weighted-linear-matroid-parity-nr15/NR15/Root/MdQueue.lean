import NR15.Root.MdSpring
import NR15.Root.MdCap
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
local notation "coldP" => coldJob n z r old D₀ p₀
local notation "hotP" => hotJob n z r old D₀ p₀
local notation "il" => Prod.fst (Prod.snd (report (coldP)))
local notation "pl" => Prod.snd (Prod.snd (report (coldP)))
local notation "ih" => Prod.fst (Prod.snd (report (hotP)))
local notation "ph" => Prod.snd (Prod.snd (report (hotP)))
local notation "shelf1" => Tidy.shelf n (κ₀) D₀ p₀ (rest z r)
local notation "shelf2" => Tidy.shelf n (κ₀) D₀ p₀ (kept z r)


local notation "ν₀" => strips n (depth z) (bits z) (ρ₀) V₀
local notation "ν₁" => exposure n N₀ H₀ a₁' b M₀ z r old D₀ p₀ V₀
local notation "liftedCold" => archive n z r old D₀ p₀ V₀
local notation "liftedHot" => showcase n N₀ H₀ a₁' b M₀ z r old D₀ p₀ V₀
open NR53.Repair.Actual.Middle

omit e u v in
theorem smaller_part (p : Partners d.zone) (w : (d.zoneᶜ).Nonempty)
    (s : a₁.zone ⊆ d.zone) : Partners a₁.zone := by
  obtain ⟨i,h⟩ := w
  intro j t
  by_cases f : i = j
  · subst j
    obtain ⟨k,r,u⟩ := p _ h
    exact ⟨k,mt (@s _) r,u⟩
  exact ⟨i,mt (@s _) h,f⟩

omit e u v in
theorem scene_idle
    (q : Scene A w L J a c ρ π₁ τ (signs s₀) Q' A₁ M E η)
    (t : Shelf.Ok old c r₁ ρ π₁ χ s₀ Q A₀ K)
    (g : ∀ i ∉ c.zone, χ i = τ i)
    (f : forestForm K A₀ = forestForm M A₁) :
    Scene A w L J a c ρ π₁ χ (signs s₀) Q A₀ K E η := by
  refine ⟨q.space,t.tape.clean.build,q.odd,q.uniform,t.direct,
    fun i h => (g i h).trans (q.outside i h),q.prices,?_⟩
  rw [f];exact q.real

include e u v

set_option maxHeartbeats 3000000 in
theorem Ready.divide
    (g : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (w : (d.zoneᶜ).Nonempty)
    (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (fees : ∀ i : Fin n, z.assign r old.fee i.val = π₁ i)
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ P' E')
    (len : (darkSlots).1 = a₁.nodes)
    (aa : Spine a₁ r₁ θ π (signs s₀))
    (t : Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ π₁ τ (signs s₀) Q' A₁)
    (x : A₀ = E'.trans A₁)
    (y : NR15.Root.Match.Lined s₀ (lowTable z.tape z.bits N₀ H₀ a₁' (dense)) V₀)
    (anch : Anchored N₀ H₀ a₁' c ρ s₀)
    (a₀ : Tilt.Limit n N₀ H₀ a₁' b m)
    (g₁ : Slice.Depth n (α₀) (Weave.marked N₀ H₀ b s₀ (α₀)) (m*m)) :
    Tilt.Enabled (coldP) N₀ H₀ b M₀ ∧
    Tilt.Enabled (hotP) N₀ H₀ b m ∧
    ∃ l₁ h₁ : Flip.Board F,
      Flip.Encodes h₁ (Spin.physical (forestForm M A₁)) s₀ ∧
      Tilt.StoredRoll n N₀ H₀ a₁' b M₀ (z.store r old l₁) (ν₀) (il) (pl)
        a₁ (locked c.hidden r₁) θ π π₁ s₀ P' E' (nilForm F n) ∧
      wheel (z.store r old l₁) (ν₀) (il) (pl) = (liftedCold) ∧
      wheel (refreshed (coating (z.dressAt r old) h₁)) (ν₁) (ih) (ph) = (liftedHot) ∧
      ∃ τ' Q₂ G C, Tilt.StoredRoll n N₀ H₀ a₁' b m
        (refreshed (coating (z.dressAt r old) h₁)) (ν₁) (ih) (ph)
        c (newName c r₁ ρ) ρ π₁ τ' s₀ Q₂ G C ∧
      (∀ i ∉ c.zone, τ' i = τ i) ∧
      forestForm C G = forestForm M A₁ ∧
      Weave.Shadow s₀ (α₀) s₀ (refreshed (coating (z.dressAt r old) h₁)).old := by
  have p : Partners a₁.zone := smaller_part v.pair w
    (by rw [s.area u.layout.filling,← u.layout.filling.zone];exact c.hidden_subset)
  have raw := e.parcel u v s p fr len
  obtain ⟨d₂,d₁,t₁,t₂⟩ := e.contents u v g fr s len raw t x
  obtain ⟨l,cl,bl⟩ := e.stow g fr s len aa t₂
  obtain ⟨pl₀,el⟩ := e.prepare_lower u v s p fr len cl bl
  obtain ⟨h,ch,bh⟩ := e.make_board t₁ ((forestForm M A₁).table_alt _)
  have w₁ : Shelf.Ok (coating (z.dressAt r old) h) c (newName c r₁ ρ)
      ρ π₁ τ s₀ Q' A₁ M := by
    have a : (fun i : Fin n => z.assign r old.fee i.val) = π₁ := funext fees
    subst π₁
    exact e.wardrobe u v.cpt g fr t ch
  have b₀ := anch.deep w₁.lasting t
  obtain ⟨f₀,f₁⟩ := e.scatter u v s len pl₀.permit t b₀ d₁ d₂ y
  have q : Tilt.StoredRoll n N₀ H₀ a₁' b M₀ (z.store r old l) (ν₀) (il) (pl)
        a₁ (locked c.hidden r₁) θ π π₁ s₀ P' E' (nilForm F n) := by
    refine ⟨cl,?_,?_⟩
    · change Tilt.Pack _ _ _ _ _ _ _ _ _ _ _ _ _ l.2.1
      rw [bl];exact pl₀
    · change NR15.Root.Match.Lined (Bands.colors n l.2.1) (lowTable _ l.2.1 _ _ _ _) _
      rw [bl];exact f₀
  obtain ⟨eh,vh⟩ := e.prepare_upper u v fr anch a₀ g₁ w₁ bh f₁
  exact ⟨el,eh,l,h,ch,q,wheel_cold cl.width bl,wheel_hot ch.size bh,vh⟩

variable {w₁ : FamilyOut F (Fin n)}
  {D₂ : Postorder.Split.Table} {p₂' : Mem ℕ}
local notation "actor" => (fun g => Ticket.operator (tickets g))
local notation "items" => (fun g => Ticket.core (tickets g))
local notation "writer" => Ledger.starter F (Locked.ledger u)
local notation "initial" => Binder.initial (Prod.snd (Prod.snd (dressAt z r old))) F

def layer (u : loaded z r c d I θ π τ Q A₀ tickets)
    (l : CutList order)
    (x : Scene A w L J a d θ π τ (signs s₀) Q A₀ M E η)
    (y : History (mates a) k d θ π (signs s₀) E η δ) :
    Parent F (vertices I) n k (mates a) :=
  ⟨u.ledger,θ,π,tree d I,actor,items,order,d,E,η,δ,u.saved x.uniform x.odd,
    fun i => u.layout.descendant_pairs x.space.pairs (mem_univ i),
    l.nodup,l.full,u.layout.filling.covers,y⟩

include e u v

theorem Ready.initialized
    (l : CutList order)
    (x : Scene A w L J a d θ π τ (signs s₀) Q A₀ M E η)
    (y : History (mates a) k d θ π (signs s₀) E η δ)
    (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (g : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (size : ((range n).filter (fun i => z.bits i)).card ≤ t)
    (f : Flip.Encodes board (Spin.physical (forestForm M A₁)) s₀) :
    let p := layer u l x y
    p.due (writer) = δ ∧
    p.charge c π₁ = η ∧
    p.now c ρ π₁ (signs s₀) (initial) (t+Fintype.card (vertices I)) (writer) := by
  intro p
  have g₀ : Ledger.Stamp.Recorded (z.dressAt r old).2.2 u.ledger t :=
    (e.note u (e.monitored v.cpt) old.fee g.fees t size).1
  have g₁ := g₀.archive f rfl
  refine ⟨?_,u.blend_old fr y,traced F u.ledger,u.fresh_sync fr,g₁.stored,g₁.owned,g₁.applies⟩
  exact (congrArg (δ + ·) (first_free (F:=F) u.ledger)).trans (add_zero δ)

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
