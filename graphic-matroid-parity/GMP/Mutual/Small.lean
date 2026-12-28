import GMP.Mutual.Incoming

/-!
# Eligible probes and sparse versions

The only restriction on an occupied entrance concerns the successor
of the terminal. An exit is checked against the current anchor.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

def terminalShell : h.Terminal → Option h.Peak
  | some (.inl (.inl J,_,_)) | some (.inr (.inl (.inl J,_,_))) => some J
  | _ => none

namespace Bag

variable {h} (B : h.Bag)

def OpenProbe : h.Terminal → Prop
  | some (.inl (.inl J,p,_)) => p = B.count (inl J) → B.height J < k+1
  | some (.inr (.inl (.inl J,_,C))) =>
    ∀ x, C x ≠ 0 → ¬h.isTip x → B.permits J x
  | _ => True

structure SparseVersion (z : h.Terminal) (o : Option h.Peak) (X : SignalSpace n m) : Prop where
  ver : B.Version z o X
  shell : o = none ∨ o = h.terminalShell z
  small : (univ.filter (fun x => X x ≠ 0)).card ≤ 2

theorem zero_version (eq : B.offset c₁ = 0) : B.SparseVersion c₁ none 0 := by
  refine ⟨eq ▸ Version.full,.inl rfl,?_⟩
  simp

theorem empty_peak (quiet : B.count (inl J) = 0) (x : Node n m) : x ∉ B.localPositions J := by
  rw [B.count_at,h.peak_part] at quiet
  rw [localPositions,card_eq_zero.mp quiet]
  simp [original]

theorem vacant_exit (quiet : B.count (inl J) = 0) (j : ℕ) (C : SignalSpace n m) :
    B.SparseVersion (h.outlet (inl J) j C) none 0 := by
  apply B.zero_version
  funext x
  exact ite_eq_right (B.empty_peak quiet x)

theorem unused_pin (new : B.count (inl J) < j)
    (skip : ¬ (0 < B.count (inl J) ∧ j = B.count (inl J)+1)) :
    B.SparseVersion (h.inlet (inl J) j) none 0 := by
  apply B.zero_version
  change B.following J (j-1) = 0
  funext x
  rw [following]
  split
  next live =>
    have gt : j ≠ B.count (inl J)+1 := fun e => skip ⟨live,e⟩
    exact ite_eq_right (fun v => gt (by have := v.1; omega))
  rfl

theorem successor (run : Change.Lineage G.matrix s t h.code)
    (busy : 0 < B.count (inl J)) (low : B.height J < k+1)
    (read : h.Readable J.val B.proposal y) :
    B.SparseVersion (h.inlet (inl J) (B.count (inl J)+1)) (some J) (atom y) := by
  refine ⟨B.spent_version run busy low read,.inr rfl,?_⟩
  have sub : (univ.filter fun x => atom y x ≠ 0) ⊆ ({y} : Finset (Node n m)) := by
    intro x mem
    have eq : y = x := by simpa [atom] using (mem_filter.mp mem).2
    exact mem_singleton.mpr eq.symm
  exact (card_le_card sub).trans (by simp)

end Bag
end GMP.Panels.FrozenChart
