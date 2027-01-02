import NR15.Root.Locks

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

def medals (B : Pack F) (g : DNS.Stack) (M : Mem (Wires.Principal F))
    (l : Mem DNS.Stack) : Wires.Flagged F :=
  let y := lock g M g.1
  (publish B,((code B false y.1,code B true y.1),M,y.2.1,(listOpen y.1 (size B)).1),l)

def selected (G : Finset I) (e : I → ℕ) (M : Mem (Wires.Principal F)) :=
  (G.filter fun i => !(M (e i)).1).image fun i => (M (e i)).2.1

theorem remaining_spec (z : Stack.Lists g₁ (G₀.image e₀)) (M : Mem (Wires.Principal F))
    (i : ℕ) : remaining g₁ M i = true ↔ i ∉ selected G₀ e₀ M := by
  have h := (lock_fields z M le_rfl).1 i
  rw [show support (g₁.front g₁.1) = G₀.image e₀ from z.1] at h
  rw [hidden] at h
  have eq : ((G₀.image e₀).filter fun i => !(M i).1) =
      (G₀.filter fun i => !(M (e₀ i)).1).image e₀ := by
    ext j
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨k,u,rfl⟩,v⟩
      exact ⟨_,⟨u,v⟩,rfl⟩
    rintro ⟨k,⟨u,v⟩,rfl⟩
    exact ⟨⟨_,u,rfl⟩,v⟩
  rw [eq,image_image] at h
  exact h

theorem medals_lists (z : Stack.Lists g₁ (G₀.image e₀)) (M : Mem (Wires.Principal F))
    (B : Pack F) (l : Mem DNS.Stack) :
    let y := medals B g₁ M l
    Stack.Lists (Wires.exceptions y) ((G₀.filter fun i => Wires.odd y (e₀ i)).image e₀) ∧
      Stack.Lists (Wires.outside y) (Wires.residual e₀ G₀ y) := by
  have h := (lock_fields z M le_rfl).2.lists
  rw [show support (g₁.front g₁.1) = G₀.image e₀ from z.1] at h
  constructor
  · have q : extra M (G₀.image e₀) =
        (G₀.filter fun i => (M (e₀ i)).1).image e₀ := by
      ext j
      simp only [extra,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨k,u,rfl⟩,v⟩
        exact ⟨_,⟨u,v⟩,rfl⟩
      rintro ⟨k,⟨u,v⟩,rfl⟩
      exact ⟨⟨_,u,rfl⟩,v⟩
    rw [q] at h
    exact h
  have q : ((range (size B)).filter fun i => remaining g₁ M i) =
      range (size B) \ selected G₀ e₀ M := by
    ext i
    simp only [mem_sdiff,mem_filter,remaining_spec z]
  have t := (listOpen_good (remaining g₁ M) (size B)).lists
  rw [q] at t
  exact t

end NR15.Root.Loom
