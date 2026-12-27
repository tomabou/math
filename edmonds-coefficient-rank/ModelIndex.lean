import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Finite loop indices

An index consists of bounded counters, pairs, and one extra tag for an option.
Its static width charges one unit for each counter, pair constructor, and tag.
There is no constructor for ordering or comparing arbitrary input data.
-/

set_option autoImplicit false
namespace BoundedRank

inductive Layout : Type → Type 1
  | fin (n : ℕ) : Layout (Fin n)
  | prod {ι κ : Type} : Layout ι → Layout κ → Layout (ι × κ)
  | opt {ι : Type} : Layout ι → Layout (Option ι)

namespace Layout

variable {ι : Type}

def enum : {ι : Type} → Layout ι → List ι
  | _, .fin n => List.finRange n
  | _, .prod l r => (enum l) ×ˢ (enum r)
  | _, .opt l => none :: (enum l).map some

def width : {ι : Type} → Layout ι → ℕ
  | _, .fin _ => 1
  | _, .prod l r => width l + width r + 1
  | _, .opt l => width l + 1

theorem mem (l : Layout ι) (i : ι) : i ∈ l.enum := by
  induction l with
  | fin n => exact List.mem_finRange i
  | prod l r hl hr => exact List.mem_product.mpr ⟨hl i.1, hr i.2⟩
  | opt l hl => cases i <;> simp [enum, hl]

theorem nodup (l : Layout ι) : l.enum.Nodup := by
  induction l with
  | fin n => exact List.nodup_finRange n
  | prod l r hl hr => exact hl.product hr
  | opt l hl =>
    exact List.nodup_cons.mpr ⟨by simp, hl.map (fun _ _ e => Option.some.inj e)⟩

end Layout

class Index (ι : Type) where
  layout : Layout ι

namespace Index
variable {ι κ α : Type}

instance (n : ℕ) : Index (Fin n) := ⟨.fin n⟩
instance [Index ι] [Index κ] : Index (ι × κ) :=
  ⟨.prod (layout (ι := ι)) (layout (ι := κ))⟩
instance [Index ι] : Index (Option ι) := ⟨.opt (layout (ι := ι))⟩

def enum (ι : Type) [Index ι] : List ι := Layout.enum layout
def width (ι : Type) [Index ι] : ℕ := Layout.width (layout (ι := ι))

@[simp] theorem width_fin (n : ℕ) : width (Fin n) = 1 := rfl
@[simp] theorem width_prod (ι κ : Type) [Index ι] [Index κ] :
    width (ι × κ) = width ι + width κ + 1 := rfl
@[simp] theorem width_opt (ι : Type) [Index ι] :
    width (Option ι) = width ι + 1 := rfl

variable [Index ι]

theorem mem_enum (i : ι) : i ∈ enum ι := Layout.mem layout i
theorem nodup_enum (ι : Type) [Index ι] : (enum ι).Nodup := Layout.nodup layout

@[simp] theorem length_enum (ι : Type) [Index ι] [Fintype ι] :
    (enum ι).length = Fintype.card ι := by
  classical
  have e : (enum ι).toFinset = Finset.univ := Finset.ext (fun i => by simp [mem_enum])
  rw [← List.toFinset_card_of_nodup (nodup_enum ι), e, Finset.card_univ]

def scan (f : ι → Option α) : Option α := (enum ι).findSome? f

end Index
end BoundedRank
