import NR15.Root.MdSplitKit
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
  (v : SplitKit n N₀ H₀ a₁' b M₀ c d I θ π τ Q A₀ z r D₀ p₀)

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

include e v

theorem Ready.split_across (q : Anchored N₀ H₀ a₁' c ρ s₀)
    (a : Tilt.Limit n N₀ H₀ a₁' b m)
    (y : Slice.Depth n (α₀) (Weave.marked N₀ H₀ b s₀ (α₀)) (m*m)) :
    let w := shelf2
    Tilt.First n N₀ H₀ a₁' b m c ρ s₀ (α₀) w.thin w.positions z.bits := by
  refine e.split_allotted v.toAtSplit a v.count v.rows v.run (z.kept r) v.hotShort v.compactHot
    (Weave.expose e.freeze.canonical.filling v.strong).1 ?_ q (Or.inl y)
  have z : c.zone = d.zone := congrArg Spin.Structure.zone e.freeze.canonical.same
  rw [z]
  exact v.pair

include u

set_option maxHeartbeats 1700000 in
theorem Ready.split_prepare_lower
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
    exact e.split_sleep v s w
  have idle₁ := Tilt.wait_idle h v₁ (e.split_cold_vote u v fr s len)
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
theorem Ready.split_prepare_upper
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
    exact e.split_across v q a y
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
  have idle₁ := Tilt.activate h v₁ (e.split_holds_up u v fr v₁.tape) g₀
  have idle₂ := Tilt.enabled h v₁
  rw [e₀] at idle₁ idle₂
  obtain ⟨τ',Q₂,G,C,h₀,h₁,h₂,h₃,_⟩ := idle₁
  exact ⟨idle₂,τ',Q₂,G,C,h₀,h₁,h₂,h₃⟩

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
end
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
  (v : SplitKit n N₀ H₀ a₁' b M₀ c d I θ π τ Q A₀ z r D₀ p₀)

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

include e u v

set_option maxHeartbeats 3000000 in
theorem Ready.split_divide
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
  have raw := e.split_parcel u v s p fr len
  obtain ⟨d₂,d₁,t₁,t₂⟩ := e.split_contents u v g fr s len raw t x
  obtain ⟨l,cl,bl⟩ := e.stow g fr s len aa t₂
  obtain ⟨pl₀,el⟩ := e.split_prepare_lower u v s p fr len cl bl
  obtain ⟨h,ch,bh⟩ := e.make_board t₁ ((forestForm M A₁).table_alt _)
  have w₁ : Shelf.Ok (coating (z.dressAt r old) h) c (newName c r₁ ρ)
      ρ π₁ τ s₀ Q' A₁ M := by
    have a : (fun i : Fin n => z.assign r old.fee i.val) = π₁ := funext fees
    subst π₁
    exact e.split_wardrobe u v g fr t ch
  have b₀ := anch.deep w₁.lasting t
  obtain ⟨f₀,f₁⟩ := e.split_scatter u v s len pl₀.permit t b₀ d₁ d₂ y
  have q : Tilt.StoredRoll n N₀ H₀ a₁' b M₀ (z.store r old l) (ν₀) (il) (pl)
        a₁ (locked c.hidden r₁) θ π π₁ s₀ P' E' (nilForm F n) := by
    refine ⟨cl,?_,?_⟩
    · change Tilt.Pack _ _ _ _ _ _ _ _ _ _ _ _ _ l.2.1
      rw [bl];exact pl₀
    · change NR15.Root.Match.Lined (Bands.colors n l.2.1) (lowTable _ l.2.1 _ _ _ _) _
      rw [bl];exact f₀
  obtain ⟨eh,vh⟩ := e.split_prepare_upper u v fr anch a₀ g₁ w₁ bh f₁
  exact ⟨el,eh,l,h,ch,q,wheel_cold cl.width bl,wheel_hot ch.size bh,vh⟩

variable {w₁ : FamilyOut F (Fin n)}
  {D₂ : Postorder.Split.Table} {p₂' : Mem ℕ}
local notation "actor" => (fun g => Ticket.operator (tickets g))
local notation "items" => (fun g => Ticket.core (tickets g))
local notation "writer" => Ledger.starter F (Locked.ledger u)
local notation "initial" => Binder.initial (Prod.snd (Prod.snd (dressAt z r old))) F

include e u v

theorem Ready.split_initialized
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
    (e.note u (e.organized v.black) old.fee g.fees t size).1
  have g₁ := g₀.archive f rfl
  refine ⟨?_,u.blend_old fr y,traced F u.ledger,u.fresh_sync fr,g₁.stored,g₁.owned,g₁.applies⟩
  exact (congrArg (δ + ·) (first_free (F:=F) u.ledger)).trans (add_zero δ)

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
end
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
  (v : SplitKit n N₀ H₀ a₁' b M₀ c d I θ π τ Q A₀ z r D₀ p₀)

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
variable {w₁ : FamilyOut F (Fin n)}
  {D₂ : Postorder.Split.Table} {p₂' : Mem ℕ}
local notation "actor" => (fun g => Ticket.operator (tickets g))
local notation "items" => (fun g => Ticket.core (tickets g))
local notation "writer" => Ledger.starter F (Locked.ledger u)
local notation "binder" => Binder.initial (Prod.snd (Prod.snd (dressAt z r old))) F


include e u v

set_option maxHeartbeats 3500000 in
theorem Ready.split_store_both
    (l : CutList order)
    (x : Scene A w L J a d θ π τ (signs s₀) Q A₀ M E η)
    (y : History (mates a) k d θ π (signs s₀) E η δ)
    (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (g : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (size : ((range n).filter (fun i => z.bits i)).card ≤ t)
    (ext : (d.zoneᶜ).Nonempty)
    (fees : ∀ i : Fin n, z.assign r old.fee i.val = π₁ i)
    (cells : NR15.Root.Match.Lined s₀ (lowTable z.tape z.bits N₀ H₀ a₁' (dense)) V₀)
    (anch : Anchored N₀ H₀ a₁' c ρ s₀)
    (a₀ : Tilt.Limit n N₀ H₀ a₁' b m)
    (g₁ : Slice.Depth n (α₀) (Weave.marked N₀ H₀ b s₀ (α₀)) (m*m)) :
    let p := layer u l x y
    let start := z.coldStart r d I
    let L₀ := orderTag n (β₀)
    p.due (writer) = δ ∧ p.charge c π₁ = η ∧
    p.now c ρ π₁ (signs s₀) (binder) (t+Fintype.card (vertices I)) (writer) ∧
    Tilt.Enabled (coldP) N₀ H₀ b M₀ ∧
    Tilt.Enabled (hotP) N₀ H₀ b m ∧
    Logged p.base θ π p.pieces p.ops p.offers L₀ start (forestForm M A₀) ∧
    ∃ a₁ P' E', Silent L₀ θ π (signs s₀) (desc) start (wait d I) tickets 0 a₁ univ P' E' ∧
      a₁.zone = c.hidden ∧
      E' = Ledger.chain p.base p.ops (writer) p.stream ∧
      Frozen p.base p.ops (dense) (mat E') ∧
      ∃ z₁ z₂ : Shelf F,
        z₁.board.2.1 = z.bits ∧ z₂.board.2.1 = z.bits ∧ z₁.old = (β₀) ∧
        z₁.fee = old.fee ∧
        Tilt.StoredRoll n N₀ H₀ a₁' b M₀ z₁ (ν₀) (il) (pl)
          a₁ (locked c.hidden r₁) θ π π₁ s₀ P' E' (nilForm F n) ∧
        wheel z₁ (ν₀) (il) (pl) = (liftedCold) ∧
        wheel z₂ (ν₁) (ih) (ph) = (liftedHot) ∧
        Weave.Shadow s₀ (α₀) s₀ z₂.old ∧
        ∃ τ' Q₂ G C, Tilt.StoredRoll n N₀ H₀ a₁' b m z₂ (ν₁) (ih) (ph)
          c (newName c r₁ ρ) ρ π₁ τ' s₀ Q₂ G C ∧
        Scene A w L J a c ρ π₁ τ' (signs s₀) Q₂ G C (p.op (writer)) (p.charge c π₁) ∧
        reads (forestForm C G) (p.op (writer)) = reads (forestForm M A₀) E := by
  intro p start L₀
  obtain ⟨a₁,P',E',s,area,len,chain,aa,_,entry,frozen⟩ := e.hibernation u g fr l
  obtain ⟨Q',A₁,k₁,eq,_,_,s₁,_⟩ := x.suspend y u fr e.walk rfl l
  have eq₁ : A₀ = E'.trans A₁ := by rw [chain];exact eq
  obtain ⟨cl,ch,b₁,b₂,f,g₀,j₀,j₁,τ',Q₂,G,C,resp,out,m₁,m₂⟩ :=
    e.split_divide u v g ext fr fees s len aa k₁ eq₁ cells anch a₀ g₁
  obtain ⟨du,fees₀,cert⟩ := e.split_initialized u v l x y fr g size f
  have c₁ : b₁.2.1 = z.bits := congrArg (fun t : Scroller F => t.1.board.2.1) j₀
  have c₂ : b₂.2.1 = z.bits := congrArg (fun t : Scroller F => t.1.board.2.1) j₁
  refine ⟨du,fees₀,cert,cl,ch,entry,a₁,P',E',s,area,chain,frozen,z.store r old b₁,
    refreshed (coating (z.dressAt r old) b₂),c₁,c₂,rfl,rfl,g₀,j₀,j₁,m₂,τ',Q₂,G,C,resp,?_,?_⟩
  · rw [show p.charge c π₁ = η from fees₀]
    exact scene_idle s₁ resp.ok out m₁
  rw [m₁]
  exact reads_bridge E k₁.clean.build x.build eq M

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
