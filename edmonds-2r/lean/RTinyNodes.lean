import RTinyList

/-!
# Addressing a local support

The support passed to the translation routine is indexed by Ix.ofList.
This uses the last occurrence of each repeated node. Repetition is
possible in preservation tests, where one or both endpoints may already
be present in the sparse shift. We track both the original and the
duplicate-free list so their order agrees exactly with Ix.ofList.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform RankTwo.Interaction

structure Nodes {E : Type} (γ : Env E) {I : E → Type}
    [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)] (W : ∀ w, List (I w)) : Type 1 where
  raw : ReadList γ W
  clean : ReadList γ (fun w => (W w).dedup)
  nodup : Bit γ (fun w => decide (W w).Nodup)

namespace Nodes
variable {E D : Type} {γ : Env E} {δ : Env D} {σ : D → E}
    {I : E → Type} [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    {W U : ∀ w, List (I w)} {i : ∀ w, I w}

def sub (h : Nodes γ W) (s : Pull γ δ σ) : Nodes δ (fun w => W (σ w)) :=
  ⟨h.raw.sub s,h.clean.sub s,h.nodup.sub s⟩

def congr (h : Nodes γ W) (e : ∀ w, W w = U w) : Nodes γ U :=
  (funext e : W = U) ▸ h

def branch {b : E → Bool} (hb : Bit γ b)
    (yes : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = true) → Nodes ζ (fun j => W (ρ j)))
    (no : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = false) → Nodes ζ (fun j => W (ρ j))) :
    Nodes γ W :=
  ⟨ReadList.branch hb (fun s e => (yes s e).raw) (fun s e => (no s e).raw),
    ReadList.branch hb (fun s e => (yes s e).clean) (fun s e => (no s e).clean),
    Reads.shortCases hb (fun s e => (yes s e).nodup) (fun s e => (no s e).nodup)⟩

def nil : Nodes γ (fun w => ([] : List (I w))) := by
  exact ⟨ReadList.nil,ReadList.nil,Bit.const true⟩

def cons (h : Nodes γ W) (hi : Index γ i) : Nodes γ (fun w => i w :: W w) := by
  have mem := h.raw.mem hi
  refine ⟨h.raw.cons hi,?_,?_⟩
  · refine ReadList.branch mem ?_ ?_
    · intro D δ σ s e
      exact (h.clean.sub s).congr (fun w =>
        (List.dedup_cons_of_mem (of_decide_eq_true (e w))).symm)
    · intro D δ σ s e
      exact ((h.clean.sub s).cons (hi.sub s)).congr (fun w =>
        (List.dedup_cons_of_notMem (of_decide_eq_false (e w))).symm)
  · refine (mem.not.and h.nodup).congr ?_
    intro w
    simp [List.nodup_cons]

/-- After a successful distinctness test, the original order already
is the desired order. No additional membership tests are needed. -/
def distinct (h : Nodes γ W) (e : ∀ w, (W w).Nodup) :
    ReadList γ (fun w => (W w).dedup) :=
  h.raw.congr (fun w => (List.dedup_eq_self.mpr (e w)).symm)

end Nodes
end SymbolicRank.Indexed
