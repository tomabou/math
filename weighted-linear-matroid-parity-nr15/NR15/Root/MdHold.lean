import NR15.Root.MdSubpacket
import NR15.Root.MdQuiet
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

theorem Silent.series (b : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
    (B : Base V n) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = S₀ ∧
      A₀ = Ledger.chain B ops (starter F B) l := by
  induction b with
  | void => exact ⟨[],List.nodup_nil,rfl,rfl⟩
  | chosen g =>
    refine ⟨[g],by simp,by simp,?_⟩
    rw [Ledger.chain,Ledger.chain]
    change _ = ((cards g).operator.trans
      (bundle (B.axis g) (B.axis g) (LinearEquiv.refl _ _) (emptyForm F _))).trans _
    rw [bundle_start]
    rfl
  | merge _ _ d _ u v =>
    obtain ⟨l,m,t,e⟩ := u
    obtain ⟨k,n,s,f⟩ := v
    refine ⟨l++k,?_,by rw [List.toFinset_append,t,s],?_⟩
    · apply List.nodup_append.mpr
      refine ⟨m,n,?_⟩
      intro i p j q a
      subst j
      exact Finset.disjoint_left.mp d (t ▸ List.mem_toFinset.mpr p) (s ▸ List.mem_toFinset.mpr q)
    rw [e,f,Ledger.chain_append]

theorem Silent.chain (b : Silent μ θ π χ Γ start time cards 0 c univ Q A₀)
    (x : Storage B (starter F B) θ π Γ ops P) (l : CutList l₀) :
    A₀ = Ledger.chain B ops (starter F B) l₀ := by
  obtain ⟨k,p,u,v⟩ := b.series B
  exact v.trans (x.reorder p l.nodup (fun g => by
    simp only [← List.mem_toFinset,u,l.full]))

theorem Gather.spines (b : Gather Γ slot time o c d S₀) (u : Spine d r₁ θ π χ)
    (m : g ∈ S₀) : Spine (Γ g) r₁ θ π χ := by
  induction b with
  | plain => simp at m
  | freeze j => obtain rfl := mem_singleton.mp m; exact Spine.rise.mp u
  | merge _ _ _ x y =>
    exact (mem_union.mp m).elim (x ⟨u.labels.1,u.leaves.1,u.lasting.1⟩)
      (y ⟨u.labels.2,u.leaves.2,u.lasting.2⟩)
  | rise _ _ v => exact v (Spine.rise.mp u) m

theorem Silent.spine (b : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
    (u : ∀ g, Spine (Γ g) r₁ θ π χ) : Spine c r₁ θ π χ := by
  induction b with
  | void => exact ⟨trivial,trivial,trivial⟩
  | chosen g => exact Spine.rise.mpr (u g)
  | merge _ _ _ _ x y =>
    exact ⟨⟨x.labels,y.labels⟩,⟨x.leaves,y.leaves⟩,x.lasting,y.lasting⟩

theorem Silent.area (b : Silent μ θ π χ Γ start time cards o a₁ S₀ Q A₀)
    (e : Fills Γ c d S₀) : a₁.zone = c.hidden := by
  ext i
  rw [b.zone]
  exact ⟨fun ⟨g,t,v⟩ => e.subset t v,fun m => e.complete m⟩

theorem Silent.ripe (b : Silent μ θ π χ Γ start time cards o a₁ S₀ Q A₀)
    (u : ∀ g, Ripe (Γ g)) : Ripe a₁ := by
  induction b with
  | void => rfl
  | chosen g => exact u g
  | merge _ _ _ _ x y => exact ⟨x,y⟩

theorem Gather.ripe (b : Gather Γ slot time o c d S₀) (u : Ripe d) : Ripe c := by
  induction b with
  | plain => exact u
  | freeze => trivial
  | merge _ _ _ x y => exact ⟨x u.1,y u.2⟩
  | rise _ _ y => exact y u

variable {board : Flip.Board F} {old : Shelf F}
variable {η : Fin n → ℤ} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {k : ℕ} {δ : ℤ}
variable {R₀ p h : ℕ} {J : Selection p} {S : Selection R₀} {a : Layout p S n}
  {A : Mat F R₀ p} {w : Fin p → ℤ} {L : Prices R₀ h}

namespace Cut
namespace Lens
variable {z : Lens F} {I : Finset ℕ} {r : Size} {tickets : vertices I → Ticket F n}
variable {t : ℕ} {order : List (vertices I)}

def coating (y : Bundle F) (b : Flip.Board F) : Shelf F :=
  (((b,y.2.1.1),y.1.1),y.2.1.2.1,y.2.1.2.2.2)

def dressAt (z : Lens F) (r : Size) (x : Shelf F) :=
  freezeCode ((z,r),x.fee,x.owner)

abbrev coldStart (z : Lens F) (r : Size) (d : Upper (Fin n)) (I : Finset ℕ) :=
  offset (tree d I) (position I) (rank (z.rest r))

abbrev loaded (z : Lens F) (r : Size) (c d : Upper (Fin n)) (I : Finset ℕ)
    (θ : Fin n → Fin n) (π τ : Fin n → ℤ) (Q : FamilyOut F (Fin n)) (A₀ : Op)
    (tickets : vertices I → Ticket F n) :=
  Locked (orderTag n z.tape) θ π (signs (z.tone n)) (tree d I) (position I)
    (wait d I) tickets 0 c d univ τ Q A₀

local notation "s₀" => (tone z n)

theorem Ready.wardrobe
    (e : Ready z r c d I θ π τ Q A₀)
    (u : loaded z r c d I θ π τ Q A₀ tickets)
    (v : Phys.Bands.Compact n z.bits z.tape)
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
    (fun _ _ => e.wide v _) h (fun _ _ t => u.closed h _ t)
  refine ⟨y.size,m,e.length,(u.layout.uniform b.uniform).1,b.direct,?_,y,
    fun i => invoice_eq (e.monitored v) i old.fee,?_,?_,k,p,g,l,w⟩
  · rw [u.layout.same]; exact b.openAt
  · intro i
    change z.namesAt (z.cover r) old.owner i.val = _
    rw [namesAt,tab_in _ _ (i.isLt.trans_eq e.width.symm)]
    simp only [newName,← e.clear]
    split
    next y =>
      obtain ⟨g,_,m⟩ := u.layout.filling.complete ((e.clear i).mp y)
      have y₀ := (e.placement u g m).1
      rw [owner,if_pos y] at y₀
      rw [h.name g i m]
      exact y₀
    exact b.names i
  intro i
  change z.hiddenAt (z.cover r) i.val = true ↔ _
  rw [hiddenAt,tab_in _ _ (i.isLt.trans_eq e.width.symm),decide_eq_true_eq,e.clear]

theorem Ready.hibernation
    (e : Ready z r c d I θ π τ Q A₀)
    (u : loaded z r c d I θ π τ Q A₀ tickets)
    (b : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (h : Freeze (tree d I) (wait d I) tickets π π₁ ρ) (l : CutList order) :
    ∃ e₁ P G, Silent (orderTag n (z.coldTape r)) θ π (signs s₀) (tree d I)
      (z.coldStart r d I) (wait d I) tickets 0 e₁ univ P G ∧
      e₁.zone = c.hidden ∧ (z.coldTape r).1 = e₁.nodes ∧
      G = Ledger.chain u.ledger (fun g => (tickets g).operator) (starter F u.ledger) order ∧
      Spine e₁ r₁ θ π (signs s₀) ∧ Ripe e₁ ∧
      Logged u.ledger θ π (tree d I) (fun g => (tickets g).operator)
        (fun g => (tickets g).core) (orderTag n (z.coldTape r)) (z.coldStart r d I)
        (forestForm M A₀) ∧
      Frozen u.ledger (fun g => (tickets g).operator)
        (Spin.physical (forestForm M A₀)) (mat G) := by
  obtain ⟨e₁,P,G,y,_,v⟩ := u.pack e.cold
  change Silent _ _ _ _ _ _ _ _ 0 _ _ _ _ at y
  have s := u.saved b.uniform e.odd
  have g := u.layout
  have w : Spine d r₁ θ π (signs s₀) := ⟨b.labels,b.leaves,b.lasting⟩
  have f := e.tape.clean.build.surface b.openAt
  refine ⟨e₁,P,G,y,y.area g.filling,?_,y.chain s.fresh l,
    y.spine (fun g => u.layout.spines w (mem_univ g)),
    y.ripe (fun g => entering u.layout e.ripe (mem_univ g)),
    u.logged y h e.odd f,u.frozen y h e.odd f⟩
  rw [zero_add,show rank (z.rest r) 0 = 0 by rfl,zero_add,← e.depth] at v
  exact v

set_option maxHeartbeats 1700000 in
theorem Ready.preserve
    (e : Ready z r c d I θ π τ Q A₀)
    (u : loaded z r c d I θ π τ Q A₀ tickets)
    (v : Phys.Bands.Compact n z.bits z.tape)
    (b : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (h₀ : Freeze (tree d I) (wait d I) tickets π π₁ ρ)
    (l : CutList order)
    (x : Scene A w L J a d θ π τ (signs s₀) Q A₀ M E η)
    (y : History (mates a) k d θ π (signs s₀) E η δ)
    (size : ((range n).filter (fun i => z.bits i)).card ≤ t)
    (fees : ∀ i : Fin n, z.assign r old.fee i.val = π₁ i) :
    let D₀ := starter F u.ledger
    let G := Ledger.chain u.ledger (fun g => (tickets g).operator) D₀ order
    let bundle := z.dressAt r old
    ∃ Q' A₁,
      A₀ = G.trans A₁ ∧
      History (mates a) (k+1) c ρ π₁ (signs s₀) (E.trans G) η δ ∧
      Scene A w L J a c ρ π₁ τ (signs s₀) Q' A₁ M (E.trans G) η ∧
      (∀ T, Possible Q τ M (a.removed T) ↔ Possible Q' τ M (a.removed T)) ∧
      Ripe c ∧ Phys.Bands.Compact n z.bits bundle.1.1 ∧
      (∀ board, Flip.Encodes board (Spin.physical (forestForm M A₁)) s₀ →
        Shelf.Ok (coating bundle board) c (newName c r₁ ρ) ρ π₁ τ s₀ Q' A₁ M ∧
        Binder.Bound (Binder.initial bundle.2.2 F) u.ledger D₀
          (t+Fintype.card (vertices I))) := by
  intro D₀ G bundle
  obtain ⟨P,H,m,h,_,w₀,y₀,sel⟩ := x.suspend y u h₀ e.walk rfl l
  refine ⟨P,H,h,w₀,y₀,sel,u.layout.ripe e.ripe,(e.collected v).1,?_⟩
  intro board f
  have p : Ledger.Stamp.Recorded bundle.2.2 u.ledger t :=
    (e.note u (e.monitored v) old.fee b.fees t size).1
  have z₀ := p.archive f rfl
  have s : Binder.Bound (Binder.initial bundle.2.2 F) u.ledger D₀
      (t+Fintype.card (vertices I)) := ⟨z₀.stored,z₀.owned,z₀.applies⟩
  refine ⟨?_,s⟩
  have v₀ : (fun i : Fin n => z.assign r old.fee i.val) = π₁ := funext fees
  subst π₁
  exact e.wardrobe u v b h₀ m f

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
