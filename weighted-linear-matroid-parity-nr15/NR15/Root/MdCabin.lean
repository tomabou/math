import NR15.Root.MdLocker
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
include e

theorem Ready.allotted (p : Pivot.Stored n d π (z.tone n) z.tape D₀ p₀ z.bits)
    (a : Tilt.Limit n N₀ H₀ a' b m)
    (t : z.tape.1 ≤ N₀) (s : 100*Fintype.card {i : Fin n // s₀ i = true}+10 ≤ H₀*H₀)
    (u : D₀.1 + 1 ≤ H₀*H₀ - Fintype.card {i : Fin n // s₀ i = true})
    (h : Mem Bool)
    (pow : Strong a₁) (par : Partners a₁.zone)
    (cut : Anchored N₀ H₀ a' a₁ ρ s₀)
    (y : Slice.Relaxed n (z.trim h) s₀ D₀ (Weave.marked N₀ H₀ b s₀ (z.trim h)) (m*m)) :
    let w := Tidy.shelf n z.tape D₀ p₀ h
    Tilt.First n N₀ H₀ a' b m a₁ ρ s₀ (z.trim h) w.thin w.positions z.bits := by
  refine ⟨pow,par,filtered_compact p.cpt h,?_,?_,?_,a,cut,y.map id le_rfl (Or.inl (Nat.add_le_add_right (rank_le _ _) 1)),?_,s,?_⟩
  · rw [e.agrees h];exact copied_pad p.pad h
  · rw [e.agrees h];exact copied_short p.short h
  · rw [e.agrees h];exact trimmed (m:=h) p.bound.sound
  · rw [e.agrees h];exact copied_count (n:=n) t h
  exact le_trans (Nat.add_le_add_right (rank_le _ _) 1) u

include v

theorem Ready.sleep
    (w : Silent (orderTag n (z.coldTape r)) θ π (signs s₀) (tree d I)
      (z.coldStart r d I) (wait d I) tickets 0 a₁ univ Q' A₁)
    (p : Partners a₁.zone) :
    let u := Tidy.shelf n z.tape D₀ p₀ (z.rest r)
    Tilt.First n N₀ H₀ a₁' b M₀ a₁ θ s₀ (z.coldTape r) u.thin u.positions z.bits := by
  have g := e.freeze.canonical.filling
  refine e.allotted v.toStored v.room v.count v.rows v.run (z.rest r)
    (w.mighty fun i h => ⟨(Weave.expose g v.strong).2 i h,e.wide v.cpt i⟩) p ?_ ?_
  · exact fun _ _ k => v.leaves (g.sites.mpr (w.sites'.mp k))
  · rw [e.agrees (z.rest r)]
    exact v.tally.map (fun h => copied_depth h _) le_rfl (Or.inl le_rfl)

theorem Ready.wake (q : r = Slice.sort N₀ H₀ (a'+2))
    (a : Tilt.Limit n N₀ H₀ a' b m)
    (y : Slice.Depth n (z.activeTape r) (Weave.marked N₀ H₀ b s₀ (z.activeTape r)) (m*m)) :
    let w := Tidy.shelf n z.tape D₀ p₀ (z.kept r)
    Tilt.First n N₀ H₀ a' b m c ρ s₀ (z.activeTape r) w.thin w.positions z.bits := by
  refine e.allotted v.toStored a v.count v.rows v.run (z.kept r)
    (Weave.expose e.freeze.canonical.filling v.strong).1 ?_ (e.anchored q) (Or.inl y)
  have z : c.zone = d.zone := congrArg Spin.Structure.zone e.freeze.canonical.same
  rw [z]
  exact v.pair


include u

theorem Ready.holds_up (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (t : Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ π₁ τ (signs s₀) Q' A₁) :
    Solo.Fresh n (z.activeTape r) c π₁ := by
  intro y p h
  exact Labels.initial t e.length v.bound.tape.pivot (e.warms u fr)
    v.rated (e.agrees _) p h

theorem Ready.cold_vote (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ Q' A₁)
    (len : (darkSlots).1 = a₁.nodes) : Weave.Rated n (darkSlots) a₁.zone π :=
  Labels.inherited (s.kept fr e.odd) len v.bound.tape.pivot (e.retains u)
    v.rated (e.agrees _)

theorem Ready.contents (b : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ P' E')
    (len : (darkSlots).1 = a₁.nodes)
    (bound : Slice.Raw n s₀ (darkSlots) D₁ p₁)
    (t : Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ π₁ τ (signs s₀) Q' A₁)
    (x : A₀ = E'.trans A₁) :
    let L := fun g => ((desc) g).zone
    let K := Spin.physical (forestForm M A₀)
    let K₁ := Spin.physical (forestForm M A₁)
    let K₂ := Spin.physical (forestForm (nilForm F n) E')
    Carve.band L K = K₂ ∧
    Carve.between L K = transport
      (NR15.Filtered.chain (NR15.Reel.step n (darkSlots)) (fun _ => True) (Prod.fst (darkSlots))) K₁ ∧
    Graded K₁ s₀ Bool.not ∧ Graded K₂ s₀ Bool.not := by
  intro L K K₁ K₂
  have z₁ := zero_current (u.fresh_sync fr) t.clean (by rw [u.layout.same];exact b.openAt)
  have p := t.taped.built
  have q (g) : ((desc) g).zone = u.ledger.area g := rfl
  have d₁ := difference s fr e.odd len q bound p.operator p.confined.one z₁
  have d₂ := Carve.inner s fr e.odd len q bound p.operator p.confined.one z₁
  rw [← x] at d₁ d₂
  refine ⟨d₂,d₁,?_,?_⟩
  · have g : Graded (Carve.between L K) s₀ Bool.not := by
      intro i j t
      apply b.values.graded
      intro h
      apply t
      change (K - Carve.band L K) i j = 0
      rw [Matrix.sub_apply,Carve.band,Matrix.of_apply,show K i j = 0 from h]
      split <;> simp
    have y : Alt (Carve.between L K) := d₁.symm ▸ transport_alt _ ((forestForm M A₁).table_alt _)
    have h := Thin.through_graded bound y g (fun _ => True) le_rfl
    unfold Slice.through at h
    change Carve.between L K = transport _ K₁ at d₁
    rw [d₁,transport_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (bound.charge _)),transport_one] at h
    exact h
  · change Carve.band L K = K₂ at d₂
    rw [← d₂]
    exact band_grade b.values.graded


end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
