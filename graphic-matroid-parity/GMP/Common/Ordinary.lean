import GMP.Common.Exterior

/-!
# Ordinary columns with a single name
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

theorem one_supported (run : Change.Lineage G.matrix s t h.code)
    (outside : h.ExteriorPosition x) (real : t.known x = true ∨ (config G.matrix s).real x = true)
    (supp : ∀ z, C z ≠ 0 → z = x) : h.OnePoint (h.coefficients C) := by
  by_cases z : C x = 0
  · have zero : C = 0 := funext fun y => by
      by_contra nz
      obtain rfl := supp y nz
      exact nz z
    rw [zero]
    exact h.one_empty
  have eq : C = atom x := by
    funext y
    by_cases e : x = y
    · subst y
      exact (Pf.nonzero _ z).trans (ite_eq_left rfl).symm
    rw [atom,ite_eq_right e]
    exact not_not.mp (fun nz => e (supp _ nz).symm)
  rw [eq]
  exact h.one_exterior run outside real

theorem entry_point (run : Change.Lineage G.matrix s t h.code) (g : h.Group) (j : ℕ) :
    h.OnePoint (h.stencil (h.inlet g j)) := by
  have exterior : h.ExteriorPosition (h.first g) := by
    intro i hi
    cases g with
    | inl J => exact h.outside (h.peak J) _ (h.frame.date.member hi.1.1)
    | inr p => exact h.outside_pair p hi false
  have known : t.known (h.first g) = true ∨ (config G.matrix s).real (h.first g) = true := by
    cases g with
    | inl J => exact .inl (h.pending (h.peak J)).1.1
    | inr p => exact .inr rfl
  apply h.one_supported run exterior known
  intro z nz
  obtain ⟨p,eq,_,hit⟩ := h.signal_now nz
  cases eq
  change atom (h.first g) z ≠ 0 at hit
  exact (show h.first g = z by simpa [atom] using hit).symm

theorem loose_point (run : Change.Lineage G.matrix s t h.code) (p : h.Loose) (j : ℕ) :
    h.OnePoint (h.stencil (h.outlet (.inr p) j (h.directVector p))) := by
  apply h.one_supported run (x := .inl (p.val,true))
    (fun _ hi => h.outside_pair p hi true) (.inr rfl)
  intro z nz
  obtain ⟨u,eq,_,hit⟩ := h.signal_now nz
  cases eq
  change atom (.inl (p.val,true)) z ≠ 0 at hit
  exact (show (.inl (p.val,true) : Node n m) = z by simpa [atom] using hit).symm

theorem vacant_point (J : h.Peak) (j : ℕ) :
    h.OnePoint (h.stencil (h.outlet (.inl J) j 0)) := by
  have eq : h.ordinarySignal (h.outlet (.inl J) j 0) = 0 := by
    funext x
    by_contra nz
    obtain ⟨u,eq,_,hit⟩ := h.signal_now nz
    cases eq
    exact hit rfl
  rw [stencil,eq]
  exact h.one_empty

end GMP.Panels.FrozenChart
