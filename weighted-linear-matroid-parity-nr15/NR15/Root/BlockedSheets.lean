import NR15.Root.Folders

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

variable {W₀ : Stages I F} {h₀ : Finset ℕ}
    {X₀ : List (Net.Token I F)} {Z₂ : Net.Deck I F}
    {u₂ : ℕ → ℕ}


variable {ids : DNS.Stack} {W₁ : DNS.Book} {E₁ : Mem DNS.Stack}

def PrintedOn (B : Finset I) (w : Block I F) :=
  ∀ u ∈ w, u.2 ⊆ B ∧ u.2.Nonempty

theorem print_full {pin : I → F} (a : Normal K owner B₁ f ρ W)
    (b : LinearIndependent F (emitted W)) :
    PrintedOn B₁ (W.map (rename (frame pin))) := by
  intro t m
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
  exact ⟨(realizes a b w).1.1,(realizes a b w).1.2.2⟩

theorem print_unit {a : List I} (b : Arms owner ρ B₁ j₀ a) :
    PrintedOn B₁ (a.map (rowArm F j₀)) := by
  intro t m
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
  have c := (b.all _).mp w
  exact ⟨insert_subset ((b.star.2 j₀).mpr b.star.1) (singleton_subset_iff.mpr c.1),
    insert_nonempty ..⟩

def Blocked (B : Finset I) (W : Stages I F) :=
  ∀ U, Disjoint U B → Kept I F U W

theorem blocked_nil : Blocked (∅ : Finset I) ([] : Stages I F) := fun _ _ => .endAt

theorem Blocked.prepend {w : Block I F} (x : Blocked B₁ W₀)
    (a : PrintedOn B₂ w) (z : Disjoint B₂ B₁) : Blocked (B₂ ∪ B₁) (w :: W₀) := by
  intro U m
  obtain ⟨b,c⟩ := disjoint_union_right.mp m
  exact .next b a (x _ (disjoint_union_left.mpr ⟨c,z⟩))

end NR15.Root.Loom
