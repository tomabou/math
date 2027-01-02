import NR15.Root.HallDead

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

abbrev Cell (I F : Type) := Finset I × (I → F)

structure Pane (K : Matrix I I F) (S : Finset I) (W : Set (I → F))
    (D : Finset (Cell I F)) : Prop where
  sub : ∀ j ∈ D, j.1 ⊆ S
  all : ∀ l ∈ S, ∃ j ∈ D, l ∈ j.1
  dis : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint i.1 j.1
  flat : ∀ j ∈ D, Flat K j.1
  wall : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ x y, Unseen i.1 i.2 x → Unseen j.1 j.2 y →
    Hollow.link K x y = 0
  span : ∀ j ∈ D, ∀ x, Unseen j.1 j.2 x → x ∈ W

def Covered (K : Matrix I I F) (h : I → I) (S : Finset I) (W : Set (I → F)) :=
  ∀ X ⊆ S, Path.Choice h id X → ∃ D, Pane K X W D

variable {W W' : Set (I → F)} {A₀ B₀ : Finset (Cell I F)}

theorem pane_nil : Pane K ∅ W ∅ := by
  constructor <;> simp

theorem pane_one (m : Flat K X) (w : ∀ y, Unseen X f y → y ∈ W) :
    Pane K X W {(X,f)} := by
  constructor <;> simp [m]
  exact w

theorem Pane.deleted (a : Pane K X W A₀) (b : Alt K) (t : X ⊆ Q)
    (m : ∀ l ∈ Q, l ∉ X → ∀ x ∈ W, (K *ᵥ x) l = 0)
    (y : Nonsingular K Q) : Nonsingular K X := by
  let D := fun j : ↥A₀ => j.val.1
  let w := fun j : ↥A₀ => j.val.2
  have u : Shade K X Q D w := by
    refine ⟨b,t,fun j => a.sub _ j.property,?_,?_,fun j => a.flat _ j.property,?_,?_⟩
    · intro l n
      obtain ⟨j,p,v⟩ := a.all _ n
      exact ⟨⟨j,p⟩,v⟩
    · exact fun i j n => a.dis _ i.property _ j.property (fun z => n (Subtype.ext z))
    · exact fun i j n => a.wall _ i.property _ j.property (fun z => n (Subtype.ext z))
    exact fun _ p v j _ r => m _ p v _ (a.span _ j.property _ r)
  exact u.deleted y

end NR15.Root.Hall
