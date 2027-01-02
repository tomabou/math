import NR15.Root.MdInsides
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

theorem Silent.hides' (s : Silent μ θ π χ Γ start time cards o a₂ S₀ Q A₀)
    (i : Fin n) :
    i ∈ a₂.hidden ↔ ∃ g ∈ S₀, i ∈ (Γ g).hidden := by
  induction s with
  | void => simp [Upper.hidden]
  | chosen => simp [Upper.hidden]
  | merge _ _ _ _ i j => rw [Upper.hidden,Set.mem_union,i,j];simp only [mem_union];aesop


theorem Silent.uniform' (s : Silent μ θ π χ Γ start time cards o a₂ S₀ Q A₀)
    (y : ∀ g, (Γ g).uniform χ) : a₂.uniform χ := by
  induction s with
  | void => trivial
  | chosen g => exact y g
  | merge _ _ _ _ i j => exact ⟨i,j⟩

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


def localAt (n d : ℕ) (cut name : Mem ℕ) : Mem ℕ :=
  tab 0 n fun i => if cut i < d then name i else i

def store (z : Lens F) (r : Size) (old : Shelf F) (b : Flip.Board F) : Shelf F :=
  (((b,old.fee),z.coldTape r),localAt z.width z.depth (z.cover r) old.owner,old.cut)

def strips (n d : ℕ) (lit : Mem Bool) (cut : Mem ℕ) (V : Grid F) :=
  tabRows n lit fun i j => if cut i < d ∧ cut i = cut j then V i j else 0

def residue (n d : ℕ) (lit : Mem Bool) (cut : Mem ℕ) (V : Grid F) :=
  tabRows n lit fun i j => if cut i < d ∧ cut i = cut j then 0 else V i j

include e

theorem Ready.share (i j : Fin n) :
    cover z r i.val < z.depth ∧ cover z r i.val = cover z r j.val ↔
      included (fun g => ((desc) g).zone) i j := by
  constructor
  · rintro ⟨t,v⟩
    have h := (e.pair i).resolve_left t.ne
    exact ⟨⟨_,h⟩,(e.hit h i).mp rfl,(e.hit h j).mp v.symm⟩
  rintro ⟨g,t,w⟩
  have x := (e.hit g.property i).mpr t
  exact ⟨x.trans_lt (e.queries.narrow _ g.property),x.trans ((e.hit g.property j).mpr w).symm⟩

theorem Ready.split_rows (l : NR15.Root.Match.Lined s₀ K₀ V₀) :
    NR15.Root.Match.Lined s₀
      (Carve.band (fun g => ((desc) g).zone) K₀) (strips n z.depth z.bits (z.cover r) V₀) ∧
    NR15.Root.Match.Lined s₀
      (Carve.between (fun g => ((desc) g).zone) K₀) (residue n z.depth z.bits (z.cover r) V₀) := by
  constructor
  · intro i j h
    simp only [strips,tabRows_eq _ (show z.bits i.val = true from h),e.share i j,Carve.band,Matrix.of_apply,l i j h]
  intro i j h
  simp only [residue,tabRows_eq _ (show z.bits i.val = true from h),e.share i j,Carve.between,
    Matrix.sub_apply,Carve.band,Matrix.of_apply,l i j h]
  split <;> simp

theorem Ready.make_board (s : Graded K₀ s₀ Bool.not) (u₀ : Alt K₀) :
    ∃ b : Flip.Board F, Flip.Encodes b K₀ s₀ ∧ b.2.1 = z.bits := by
  let R : Grid F := fun i j => if p : i < n then if q : j < n then K₀ ⟨i,p⟩ ⟨j,q⟩ else 0 else 0
  exact ⟨(n,z.bits,R),⟨rfl,fun i => rfl,fun i j _ => by
    change R i.val j.val = _
    simp [R],u₀,s⟩,rfl⟩

theorem Ready.stow
    (b : Shelf.Ok old d r₁ θ π τ s₀ Q A₀ M)
    (h : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ Q' A₁)
    (len : (darkSlots).1 = a₁.nodes)
    (aa : Spine a₁ r₁ θ π (signs s₀))
    (grade : Graded (Spin.physical (forestForm (nilForm F n) A₁)) s₀ Bool.not) :
    ∃ b : Flip.Board F, Shelf.Ok (z.store r old b) a₁ (locked c.hidden r₁)
        θ π π₁ s₀ Q' A₁ (nilForm F n) ∧ b.2.1 = z.bits := by
  have g := e.freeze.canonical
  have k := s.kept h e.odd
  have area := s.area g.filling
  have v : a₁.hidden = d.hidden := by
    ext i
    exact (s.hides' i).trans (g.filling.hides i).symm
  obtain ⟨b₁,o,q⟩ := e.make_board grade ((forestForm (nilForm F n) A₁).table_alt _)
  refine ⟨b₁,⟨o.size,k,len,s.uniform' (fun j => (g.uniform b.uniform).2 j (mem_univ _)),
    fun i j t => (t rfl).elim,fun _ _ _ => rfl,o,b.fees,?_,?_,fixed_name b.fixed,?_,
    aa.leaves,aa.lasting,?_⟩,q⟩
  · intro i
    change localAt z.width z.depth (z.cover r) old.owner i.val = _
    simp only [localAt,tab_in _ _ (i.isLt.trans_eq e.width.symm),e.clear i,b.names,locked]
    split <;> rfl
  · intro i
    change old.cut i.val = true ↔ i ∈ a₁.hidden
    rw [v,b.virtual]
  · rw [← area]
    exact cut_labels aa.labels Set.Subset.rfl (part aa.labels) b.fixed
  intro i x
  exact ite_eq_right (show i ∉ c.hidden by rwa [← area])


end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
