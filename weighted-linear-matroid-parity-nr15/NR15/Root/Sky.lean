import NR15.Root.Credits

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

open Module Submodule
def atlas (x : Sheet F) (D : Finset ℕ) := x.lead ∪ D

theorem Venue.indices (c : Venue K owner f ρ heavy x R V X D v η) :
    (atlas x D).card ≤ Fintype.card I := by
  have h := c.cap
  rw [c.domain.issued.size] at h
  exact (card_union_le _ _).trans h

theorem Venue.free (c : Venue K owner f ρ heavy x R V X D v η) :
    LinearIndependent F (fun i : atlas x D => v i.val) := by
  have h : ⊤ ≤ span F (Set.range (fun i : atlas x D => v i.val)) := by
    apply c.full.trans
    apply span_mono
    rintro _ ⟨i,w,rfl⟩
    rcases mem_union.mp w with m|m
    · exact ⟨⟨_,mem_union_left D (c.domain.issued.good.2.self_mem m)⟩,c.domain.native i m⟩
    exact ⟨⟨i,mem_union_right _ m⟩,rfl⟩
  exact linearIndependent_of_top_le_span_of_card_eq_finrank h <|
    le_antisymm (by rw [finrank_pi,Fintype.card_coe]; exact Venue.indices c)
      (finrank_le_of_span_eq_top (top_unique h))

theorem shadow_count {α : Type} [Fintype α] {f : α → I → F}
    (v : LinearIndependent F f) (S : Finset I)
    (m : ∀ i j, j ∉ S → f i j = 0) : Fintype.card α ≤ S.card := by
  let g : α → ↥S → F := fun i j => f i j
  let t : (↥S → F) →ₗ[F] (I → F) :=
    { toFun := fun y j => if p : j ∈ S then y ⟨j,p⟩ else 0
      map_add' := by intros; ext j; simp;split <;> simp
      map_smul' := by intros; ext j; simp }
  have q : t ∘ g = f := by
    funext i j
    change (if p : j ∈ S then f i (⟨j,p⟩ : S).val else 0) = f i j
    split
    · rfl
    next h => exact (m i j h).symm
  have a : LinearIndependent F g := LinearIndependent.of_comp t (q.symm ▸ v)
  simpa [finrank_pi] using a.fintype_card_le_finrank

theorem Venue.count (c : Venue K owner f ρ heavy x R V X D v η)
    (y : S ⊆ atlas x D) (q : ∀ i ∈ S, Wires.Mono χ true (v i)) :
    S.card ≤ (Spine.dark χ univ).card := by
  let e := fun i : S => (⟨i.val,y i.property⟩ : atlas x D)
  have r := (Venue.free c).comp e (fun a b t => Subtype.ext (congrArg (fun j : atlas x D => j.val) t))
  rw [← Fintype.card_coe]
  apply shadow_count r
  intro i j m
  by_contra h
  exact m (mem_filter.mpr ⟨mem_univ _,q i.val i.property j h⟩)

end NR15.Root.Loom
