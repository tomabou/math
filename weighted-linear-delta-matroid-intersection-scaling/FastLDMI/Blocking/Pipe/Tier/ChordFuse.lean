import FastLDMI.Blocking.Pipe.Tier.ChordBackwardCost

/-! # Coarsening by one pair and canonical representatives -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}


structure Canonical (T : Finset I) (φ : I → I) : Prop where
  root : ∀ i ∈ T, φ i ∈ T
  fixed : ∀ i ∈ T, φ (φ i) = φ i
  low : ∀ i ∈ T, φ i ≤ i

theorem canonical (h : Palette A S L φ) : Canonical (L \ S) φ :=
  ⟨fun _ a => h.root a,fun _ a => h.fixed a,h.low⟩

theorem Canonical.fused (h : Canonical T φ) (x : i ∈ T) (l : φ i ≤ φ j) :
    Canonical T (fuse φ i j) := by
  constructor
  · intro a s
    rw [fuse]
    split
    · exact h.root i x
    exact h.root _ s
  · intro a s
    simp only [fuse]
    split
    · rw [h.fixed i x]
      simp
    next e => rw [h.fixed _ s,if_neg e]
  intro a s
  rw [fuse]
  split
  next e => exact l.trans (e ▸ h.low a s)
  exact h.low a s

theorem fuse_coarse :
    Coarse T φ (fuse φ i j) := by
  intro _ _ _ _ e
  simp only [fuse,e]

theorem fuse_same (φ : I → I) (i j : I) :
    fuse φ i j i = fuse φ i j j := by simp [fuse]

theorem fuse_le (x : i ∈ T) (y : j ∈ T) (u : Coarse T φ χ) (v : χ i = χ j) :
    Coarse T (fuse φ i j) χ := by
  intro a m b n e
  simp only [fuse] at e
  split at e <;> split at e
  · next p q => exact (u a m j y p).trans (u b n j y q).symm
  · next p _ => exact (u a m j y p).trans (v.symm.trans (u i x b n e))
  · next _ q => exact (u a m i x e).trans (v.trans (u b n j y q).symm)
  exact u a m b n e

theorem fuse_iff (x : i ∈ T) (y : j ∈ T) :
    Coarse T (fuse φ i j) χ ↔ Coarse T φ χ ∧ χ i = χ j := by
  refine ⟨fun h => ⟨fuse_coarse.trans h,h _ x _ y (fuse_same ..)⟩,?_⟩
  exact fun ⟨u,v⟩ => fuse_le x y u v

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
