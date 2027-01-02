import NR15.Root.MdSnowy
import NR15.Root.MdPrepare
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

structure SplitKit (n N H a b M : ℕ) [NeZero n] (c d : Upper (Fin n)) (I : Finset ℕ)
    (θ : Fin n → Fin n) (π τ : Fin n → ℤ) (Q : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (z : Lens F) (r : Size)
    (D : Postorder.Split.Table) (p : Mem ℕ) : Prop
    extends Tilt.Kit n N H a b M d θ π (z.tone n) z.tape D p z.bits where
  compactHot : Phys.Bands.Compact n z.bits (z.activeTape r)
  compactCold : Phys.Bands.Compact n z.bits (z.coldTape r)
  coldVote : Weave.Rated n (z.coldTape r) c.hidden π
  hotFresh : ∀ {π₁ ρ} {Q' : FamilyOut F (Fin n)} {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {tickets : vertices I → Ticket F n}, loaded z r c d I θ π τ Q A₀ tickets →
    Freeze (tree d I) (wait d I) tickets π π₁ ρ →
    Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ π₁ τ (signs (z.tone n)) Q'
      A₁ → Solo.Fresh n (z.activeTape r) c π₁
  hotShort : NR15.Coat.Short (z.tone n) (z.activeTape r)
  coldShort : NR15.Coat.Short (z.tone n) (z.coldTape r)
  tally : Slice.Relaxed n (z.coldTape r) (z.tone n) D
    (Weave.marked N H b (z.tone n) (z.coldTape r)) (M*M)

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
include e

theorem Ready.split_allotted (p : Tilt.AtSplit n d π (z.tone n) z.tape D₀ p₀ z.bits)
    (a : Tilt.Limit n N₀ H₀ a' b m)
    (t : z.tape.1 ≤ N₀) (s : 100*Fintype.card {i : Fin n // s₀ i = true}+10 ≤ H₀*H₀)
    (u : D₀.1 + 1 ≤ H₀*H₀ - Fintype.card {i : Fin n // s₀ i = true})
    (h : Mem Bool) (short : NR15.Coat.Short s₀ (z.trim h))
    (compact : Phys.Bands.Compact n z.bits (z.trim h))
    (pow : Strong a₁) (par : Partners a₁.zone)
    (cut : Anchored N₀ H₀ a' a₁ ρ s₀)
    (y : Slice.Relaxed n (z.trim h) s₀ D₀ (Weave.marked N₀ H₀ b s₀ (z.trim h)) (m*m)) :
    let w := Tidy.shelf n z.tape D₀ p₀ h
    Tilt.First n N₀ H₀ a' b m a₁ ρ s₀ (z.trim h) w.thin w.positions z.bits := by
  refine ⟨pow,par,compact,?_,?_,?_,a,cut,y.map id le_rfl (Or.inl (Nat.add_le_add_right (rank_le _ _) 1)),?_,s,?_⟩
  · rw [e.agrees h];exact copied_pad p.pad h
  · exact short
  · rw [e.agrees h];exact trimmed (m:=h) p.bound.sound
  · rw [e.agrees h];exact copied_count (n:=n) t h
  exact le_trans (Nat.add_le_add_right (rank_le _ _) 1) u

include v

theorem Ready.split_wide (i : vertices I) : ¬Tiny (tree d I i).zone := by
  have b : i.val < 0+d.nodes := (e.queries.narrow _ i.property).trans_eq
    (e.depth.trans (zero_add _).symm)
  have t := v.strong.wide e.tape i.val (Nat.zero_le _) b
  have y : {j | (orderTag n z.tape).zone i.val j} = (tree d I i).zone :=
    Set.ext fun _ => e.name i.property
  rwa [y] at t

omit e v in
theorem Ready.split_wardrobe
    (e : Ready z r c d I θ π τ Q A₀)
    (u : loaded z r c d I θ π τ Q A₀ tickets)
    (v : SplitKit n N₀ H₀ a₁' b M₀ c d I θ π τ Q A₀ z r D₀ p₀)
    (b : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (h : Freeze (tree d I) (wait d I) tickets π (fun i => z.assign r old.fee i.val) ρ)
    (m : Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ
      (fun i => z.assign r old.fee i.val) τ (signs s₀) Q' A₁)
    (y : Flip.Encodes board (Spin.physical (forestForm M A₁)) s₀) :
    Shelf.Ok (coating (z.dressAt r old) board) c (newName c r₁ ρ) ρ
      (fun i => z.assign r old.fee i.val) τ s₀ Q' A₁ M := by
  have a₀ := m.clean.build.separate
  have sign (i : Fin n) : signs s₀ i = 1 ∨ signs s₀ i = -1 := by
    rw [signs]; split <;> simp
  obtain ⟨p,w,k⟩ := u.names h b.labels b.scope b.fixed a₀
  obtain ⟨g,l⟩ := u.durable b.leaves b.lasting sign
    (fun _ _ => e.split_wide v _) h (fun _ _ t => u.closed h _ t)
  refine ⟨y.size,m,e.length,(u.layout.uniform b.uniform).1,b.direct,?_,y,
    fun i => invoice_eq (e.organized v.black) i old.fee,?_,?_,k,p,g,l,w⟩
  · rw [u.layout.same]; exact b.openAt
  · intro i
    change z.namesAt (z.cover r) old.owner i.val = _
    rw [namesAt,tab_in _ _ (i.isLt.trans_eq e.width.symm)]
    simp only [newName,← e.clear]
    split
    next y =>
      obtain ⟨g,_,m⟩ := u.layout.filling.complete ((e.clear i).mp y)
      have y₀ := (e.placement u g m).1
      rw [owner,ite_eq_left y] at y₀
      rw [h.name g i m]
      exact y₀
    exact b.names i
  intro i
  change z.hiddenAt (z.cover r) i.val = true ↔ _
  rw [hiddenAt,tab_in _ _ (i.isLt.trans_eq e.width.symm),decide_eq_true_eq,e.clear]

theorem Ready.split_sleep
    (w : Silent (orderTag n (z.coldTape r)) θ π (signs s₀) (tree d I)
      (z.coldStart r d I) (wait d I) tickets 0 a₁ univ Q' A₁)
    (p : Partners a₁.zone) :
    let u := Tidy.shelf n z.tape D₀ p₀ (z.rest r)
    Tilt.First n N₀ H₀ a₁' b M₀ a₁ θ s₀ (z.coldTape r) u.thin u.positions z.bits := by
  have g := e.freeze.canonical.filling
  refine e.split_allotted v.toAtSplit v.room v.count v.rows v.run (z.rest r) v.coldShort v.compactCold
    (w.mighty fun i h => ⟨(Weave.expose g v.strong).2 i h,e.split_wide v i⟩) p ?_ ?_
  · exact fun _ _ k => v.leaves (g.sites.mpr (w.sites'.mp k))
  · exact v.tally

include u

theorem Ready.split_holds_up (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (t : Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ π₁ τ (signs s₀) Q' A₁) :
    Solo.Fresh n (z.activeTape r) c π₁ := by
  exact v.hotFresh u fr t

theorem Ready.split_cold_vote (_fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ Q' A₁)
    (_len : (darkSlots).1 = a₁.nodes) : Weave.Rated n (darkSlots) a₁.zone π :=
  (s.area e.freeze.canonical.filling).symm ▸ v.coldVote

theorem Ready.split_contents (b : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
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
include e


include v u
local notation "dense" => Spin.physical (forestForm M A₀)
local notation "α₀" => activeTape z r
local notation "β₀" => coldTape z r
local notation "ρ₀" => cover z r
local notation "κ₀" => tape z
local notation "β₁" => Tidy.clip n (tape z) (rest z r)
local notation "α₁" => Tidy.clip n (tape z) (kept z r)

theorem Ready.split_scatter
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ P' E')
    (len : (darkSlots).1 = a₁.nodes)
    (w : Shell.Permit n N₀ H₀ a₁' (b+1) M₀ (darkSlots) D₁ p₁ z.bits)
    (t : Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ π₁ τ (signs s₀) Q' A₁)
    (deep : Deep (big (Slice.sort N₀ H₀ a₁') s₀) c)
    (d₁ : Carve.between u.ledger.area (dense) = transport
      (NR15.Filtered.chain (NR15.Reel.step n (darkSlots)) (fun _ => True) (Prod.fst (darkSlots)))
      (Spin.physical (forestForm M A₁)))
    (d₂ : Carve.band u.ledger.area (dense) =
      Spin.physical (forestForm (nilForm F n) E'))
    (y : NR15.Root.Match.Lined s₀ (lowTable z.tape z.bits N₀ H₀ a₁' (dense)) V₀) :
    NR15.Root.Match.Lined s₀ (lowTable (darkSlots) z.bits N₀ H₀ a₁'
      (Spin.physical (forestForm (nilForm F n) E'))) (strips n z.depth z.bits (ρ₀) V₀) ∧
    NR15.Root.Match.Lined s₀ (lowTable (α₀) z.bits N₀ H₀ a₁' (Spin.physical (forestForm M A₁)))
      (Road.go n N₀ H₀ a₁' (b+1) M₀ (darkSlots) D₁ p₁ z.bits
         (residue n z.depth z.bits (ρ₀) V₀)) := by
  have r₀ : Slice.Raw n s₀ (β₀) D₁ p₁ := w.raw
  have g : FixedOn u.ledger.area (passing n (β₀) z.bits N₀ H₀ a₁')⁻¹ :=
    (addressed s len (B₀:=u.ledger) (fun _ => rfl) r₀ _).2
  have f := e.all_hidden u
  have p (k) (_ : k < z.tape.1) : z.rest r k = true ↔ z.kept r k ≠ true := by
    simp [rest,kept]
  have sa : Ripe c := u.layout.ripe e.ripe
  have h (k) (o : k < (α₀).1)
      (j : ¬Slice.heavy n (α₀) z.bits (Slice.sort N₀ H₀ a₁') k) :
      Old.area n (α₀) k ⊆ c.hiddenᶜ :=
    Pivot.away t deep (upward _ _) sa (Nat.zero_le k) (by rw [zero_add,← e.length];exact o) j
  have dc (g) : u.ledger.area g ⊆ c.hidden := u.layout.filling.subset (mem_univ g)
  have cr : (β₀) = (β₁) := e.agrees _
  have ar : (α₀) = (α₁) := e.agrees _
  rw [cr] at f g r₀ d₁
  rw [ar] at h
  have io := Carve.first v.bound.toRaw r₀ f g p h dc d₁
  have ii := Carve.inner_low v.bound.toRaw f g p h dc (dense)
  rw [← cr,← ar] at io
  rw [← cr,d₂] at ii
  obtain ⟨qo,qi⟩ := e.split_rows y
  refine ⟨?_,Road.direct w ?_⟩
  · rw [← ii];exact qo
  rw [← io];exact qi

theorem Ready.split_parcel
    (st : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ P' E')
    (p : Partners a₁.zone) (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (len : (darkSlots).1 = a₁.nodes) :
    let q := Tidy.shelf n z.tape D₀ p₀ (z.rest r)
    Slice.Raw n s₀ (darkSlots) q.thin q.positions := by
  have a := e.split_sleep v st p
  exact (Needles.prepared (st.kept fr e.odd) a.strong.ripe len a.sound).toRaw


end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
