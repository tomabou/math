import NR15.Roll.Capacity

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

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

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
open Elim Crop Circuit NR53.Repair.Actual.Retie
variable {C P₀ : Matrix (Fin n) (Fin n) F} {T₀ : (Fin n → F) →ₗ[F] (Fin n → F)} {d₀ : Desk F}

variable {q₁ e₁ t t' w₁ w₂ : ℕ} {Y₁ : Grid F} {d₂ : Postorder.Split.Table}
  {J₁ : Mem (Bool × ℕ)} {R₁ : Mem ℕ} {tag₀ : Spin.Archive F (Fin n)}
open Contacts.Remap
open Repair.Actual


def insert (q n : ℕ) (R : Mem ℕ) (G : Grid F) : Grid F :=
  rectangle n q fun i t => if R t = t then G t i else 0

def expose (q n : ℕ) (R : Mem ℕ) (G W : Grid F) : Grid F :=
  rectangle q (Ledger.span n) fun i j => if j < n then W j (R i) else G i j

local notation "can" => enabled B D κ q₁ J₁ R₁

theorem Labels.hidden_zero (v : Labels B D κ q₁ J₁ Y₁)
    (d : Grouped q₁ J₁ R₁) (h : Synced emb B D c ρ π χ)
    (a : Columns.Carries (orderTag n κ) 0 c) (l : κ.1 = c.nodes)
    (b : j₀ ∈ B.area g) (r : t < q₁) (z : R₁ t = t) (y : t ∉ (can) j₀) :
    ∀ i ∈ B.area g, Y₁ t i.val = 0 := by
  rw [enabled_at b,mem_union,not_or] at y
  intro i u
  rw [v.row _ r _,formAt]
  split
  · next s =>
      have p := v.high _ r s
      refine archive_out a (p.trans_eq l) ?_
      intro k
      obtain ⟨_,_,f,w⟩ := h.hit g
      have m := together a f (Nat.zero_le _) (by rw [zero_add];exact p.trans_eq l) i (B.axis g)
        ((w.zone _).mp u) ((w.zone _).mp (B.mem g)) k
      exact y.1 (mem_filter.mpr ⟨mem_range.mpr r,z,s,m⟩)
  next s =>
    have d₁ := Bool.eq_false_iff.mpr s
    obtain ⟨g₁,w⟩ := v.low _ r d₁
    apply ite_eq_right
    intro k
    have e : i = (D g₁).pin := Fin.ext (k.trans w)
    have j : i ∈ B.area g₁ := e.symm ▸ (h.valid g₁).held.current
    have a : g₁ = g := by
      by_contra n
      exact Set.disjoint_left.mp (B.apart _ _ n) j u
    subst g₁
    exact y.2 (mem_filter.mpr ⟨mem_range.mpr r,z,Prod.ext d₁ w⟩)

theorem Labels.covered (v : Labels B D κ q₁ J₁ Y₁)
    (d : Grouped q₁ J₁ R₁) (h : Synced emb B D c ρ π χ)
    (a : Columns.Carries (orderTag n κ) 0 c) (l : κ.1 = c.nodes)
    (z : Closing d₀ emb B D k σ H) (b : Saved B θ π₀ Γ U O) (p : CutList l₀) :
    NR15.Scatter.Covered (can) q₁ (insert q₁ n R₁ (Pull.before d₀ q₁ Y₁)) := by
  intro j r i y
  change insert q₁ n R₁ _ i.val j = 0
  rw [insert,rectangle_in _ i.isLt r]
  split
  · next s =>
      by_cases e : ∃ g, i ∈ B.area g
      · obtain ⟨g,f⟩ := e
        exact silence z b p f r (v.hidden_zero d h a l f r s y)
      rw [enabled,dite_eq_right e] at y
      exact (y (mem_range.mpr r)).elim
  rfl


end NR53.Wedge.Spin.Deferred.Nested.Returning
