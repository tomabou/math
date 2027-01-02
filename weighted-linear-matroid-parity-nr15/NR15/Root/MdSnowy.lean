import NR15.Root.MdQueue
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
variable {w₁ : FamilyOut F (Fin n)}
  {D₂ : Postorder.Split.Table} {p₂' : Mem ℕ}
local notation "actor" => (fun g => Ticket.operator (tickets g))
local notation "items" => (fun g => Ticket.core (tickets g))
local notation "writer" => Ledger.starter F (Locked.ledger u)
local notation "binder" => Binder.initial (Prod.snd (Prod.snd (dressAt z r old))) F


include e u v

set_option maxHeartbeats 3500000 in
theorem Ready.store_both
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
    e.divide u v g ext fr fees s len aa k₁ eq₁ cells anch a₀ g₁
  obtain ⟨du,fees₀,cert⟩ := e.initialized u v l x y fr g size f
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

open NR53.Nested
variable {ι : Type*} {Λ : ι → ℝ} {δ₀ : ℝ}

def picked (z : Lens F) (r : Size) (hot : Bool) :=
  tab false z.depth fun j => if hot then z.kept r j else z.rest r j

theorem walk_tab (f : Mem Bool) (k : ℕ) :
    Tidy.walk (tab false k f) k = Tidy.walk f k := by
  have g (q : ℕ) (y : q ≤ k) : Tidy.walk (tab false k f) q = Tidy.walk f q := by
    induction q with
    | zero => rfl
    | succ q ih =>
      change NR53.store (Tidy.walk _ q) _ (Tidy.walk _ q q + if tab false k f q then 1 else 0) =
        NR53.store (Tidy.walk _ q) _ (Tidy.walk _ q q + if f q then 1 else 0)
      rw [ih (by omega),tab_in _ _ y]
  exact g k le_rfl

theorem guide_tab (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p : Mem ℕ)
    (f : Mem Bool) :
    (Tidy.shelf n κ D p (tab false κ.1 f)).out = (Tidy.shelf n κ D p f).out := by
  simp only [Tidy.shelf,Data.out,Data.thin,Data.positions,Data.names,Data.nonempty,
    Data.indexed,Data.keep,Data.count,Data.cuts,Data.width,Data.pos,walk_tab]

def dirs (z : Lens F) (r : Size) (D : Postorder.Split.Table) (p : Mem ℕ) (hot : Bool) :=
  let f := if hot then z.kept r else z.rest r
  (Tidy.shelf z.width z.tape D p f).out

theorem paid_dirs (hot : Bool)
    (x : ι → ((Lens F × Mem ℕ) × Postorder.Split.Table × Mem ℕ))
    (r₀ : ι → Size) (a : Budget Λ)
    (v₀ : ∀ i, (x i).1.2 = (x i).1.1.cover (r₀ i))
    (d : ∀ i, ((x i).1.1.depth:ℝ) ≤ Λ i)
    (l : ∀ i, ((x i).2.1.1:ℝ)+1 ≤ Λ i)
    (u : ∀ i, ((x i).2.1.1:ℝ)*((x i).1.1.width+1:ℝ) ≤ Λ i) :
    Paid F x (fun i => dirs (x i).1.1 (r₀ i) (x i).2.1 (x i).2.2 hot) Λ := by
  let X := (Lens F × Mem ℕ) × Postorder.Split.Table × Mem ℕ
  have t : Fixed F (fun y : X => y.1.1.depth) := by circuit
  have f : Fixed F (fun y : X × ℕ =>
      if hot then !(y.1.1.1.dark y.1.1.2 y.2) else y.1.1.1.dark y.1.1.2 y.2) := by
    cases hot <;> circuit
  have z := t.payTab (.bit false) f x a d
  have j : Fixed F (fun y : X => ((y.1.1.width,y.1.1.depth),y.2)) := by circuit
  let y := fun i => (x i).1.1
  let m := fun i => picked (y i) (r₀ i) hot
  have r : Paid F x (fun i => Tidy.shelf (y i).width (y i).tape (x i).2.1 (x i).2.2 (m i)) Λ :=
    (j.paid x a).pair (z.congr (by intro i;simp only [v₀];rfl))
  refine (r.seq (Tidy.pay_out _ a d l u)).congr ?_
  intro i
  cases hot
  · exact guide_tab (y i).width (F:=F) (y i).tape _ _ ((y i).rest _)
  exact guide_tab (y i).width (F:=F) (y i).tape _ _ ((y i).kept _)

abbrev ColumnInput (F : Type) := ℕ × Mem ℕ × Grid F

theorem both_rows (x : ι → ℕ × Mem Bool × ColumnInput F) (a : Budget Λ)
    (c : ∀ i, NR15.Root.Match.Room (x i).1 (NR15.Compact.Size (x i).2.1 (x i).1) (Λ i)) :
    Paid F x (fun i =>
      (strips (x i).1 (x i).2.2.1 (x i).2.1 (x i).2.2.2.1 (x i).2.2.2.2,
       residue (x i).1 (x i).2.2.1 (x i).2.1 (x i).2.2.2.1 (x i).2.2.2.2)) Λ := by
  have u : Fixed F (fun t : (ColumnInput F × ℕ) × ℕ =>
    if t.1.1.2.1 t.1.2 < t.1.1.1 ∧ t.1.1.2.1 t.1.2 = t.1.1.2.1 t.2
    then t.1.1.2.2 t.1.2 t.2 else 0) := by
    simp_rw [ite_and]
    circuit
  have v : Fixed F (fun t : (ColumnInput F × ℕ) × ℕ =>
    if t.1.1.2.1 t.1.2 < t.1.1.1 ∧ t.1.1.2.1 t.1.2 = t.1.1.2.1 t.2
    then 0 else t.1.1.2.2 t.1.2 t.2) := by
    simp_rw [ite_and]
    circuit
  exact (Slice.paid_rows u x a c).pair (Slice.paid_rows v x a c)

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
