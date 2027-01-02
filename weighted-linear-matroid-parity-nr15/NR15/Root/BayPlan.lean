import NR15.Root.FieldCast

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Bay
open NR53 NR15.Run NR15.Root.Hollow Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {p : ℕ → I} {f v : ℕ → I → F} {D Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q : Finset I} {i j k : ℕ} {l m : I} {α β : Bool}
    {x y z g : I → F}

/-- A choice of output rows, one per used group plus two sources.
Each group may use an ambient set larger than its final footprint.
The two terminal axes are stored separately. -/
structure Plan (K : Matrix I I F) (P V : Finset ℕ)
    (D : ℕ → Finset I) (p : ℕ → I) (f : ℕ → I → F) (t : Bool → I) : Prop where
  alt : Alt K
  two : (P \ V).card = 2
  endAt : ∀ i ∈ P, End (D i) (f i) (axis F (p i))
  dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (D i) (D j)
  exterior : ∀ i ∈ P, ∀ α, t α ∉ D i
  source : ∀ i ∈ P \ V, D i = {p i}
  unique : Function.Injective t
  pair : ∀ α β, K (t α) (t β) = 0
  wall : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ x y, Unseen (D i) (f i) x →
    Unseen (D j) (f j) y → link K x y = 0
  bound : ∀ i ∈ P, ∀ α, ∀ x, Unseen (D i) (f i) x → (K *ᵥ x) (t α) = 0

structure Chosen (K : Matrix I I F) (P V : Finset ℕ)
    (D Y : ℕ → Finset I) : Prop where
  sub : ∀ i ∈ P, Y i ⊆ D i
  source : ∀ i ∈ P \ V, Y i = D i
  flat : ∀ i ∈ P ∩ V, Flat K (Y i)

def whole (P : Finset ℕ) (Y : ℕ → Finset I) (t : Bool → I) :=
  P.biUnion Y ∪ univ.image t

theorem mem_whole : l ∈ whole P Y t ↔ (∃ i ∈ P, l ∈ Y i) ∨ ∃ α, t α = l := by
  simp only [whole,mem_union,mem_biUnion,mem_image,mem_univ,true_and]

theorem mem_aux (t : Bool → I) (α : Bool) : t α ∈ whole P Y t :=
  mem_whole.mpr (.inr ⟨α,rfl⟩)

theorem sub_whole (u : i ∈ P) : Y i ⊆ whole P Y t :=
  fun _ m => mem_whole.mpr (.inl ⟨i,u,m⟩)

def stamp (P : Finset ℕ) (Y : ℕ → Finset I) (f : ℕ → I → F) (i : ↥P) :=
  trim (Y i.val) (f i.val)

def inputs (P V : Finset ℕ) (Y : ℕ → Finset I) (t : Bool → I) :=
  Transit.incoming P V Y (fun α => {t α})

def sense (P V : Finset ℕ) (f : ℕ → I → F) :=
  Transit.incoming P V f (fun _ => 0)

def shaft (P V : Finset ℕ) (v : ℕ → I → F) (t : Bool → I) :=
  Transit.incoming P V v (fun α => axis F (t α))

end NR15.Root.Bay
