import GMP.Panels.FrozenArmFull
import UMP.HIContactTerm

/-!
# Matching sums over the binary field

Each nonzero edge has a unique direction, from the basic side to
the other side. Signs and edge factors are all one.
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

theorem nonzero (a : Bit) : a ≠ 0 → a = 1 := by revert a; decide

omit [DecidableEq V] in
theorem bit_one (h : Adj t.A x y) : bit t.A x y = 1 := nonzero _ (bit_ne.mpr h)

variable [Fintype V]

noncomputable def terms (t : State V Bit) (U : Finset V) : Finset (Finset (V × V)) := by
  classical
  exact univ.filter (OnSupport t U)

noncomputable def value (t : State V Bit) (U : Finset V) : Bit := (terms t U).card

noncomputable def co (t : State V Bit) (U : Finset V) (x : V) : Bit :=
  if x ∈ U then value t (U.erase x) else 0

@[simp] theorem mem_terms : M ∈ terms t U ↔ OnSupport t U M := by
  classical
  simp [terms]

theorem sum : value t U = ∑ _M ∈ terms t U, (1 : Bit) := by simp [value]

theorem covered (nz : value t U ≠ 0) : HasCover t.A U := by
  have h : (terms t U).Nonempty := by
    by_contra hn
    exact nz (by rw [value,not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero])
  obtain ⟨M,m⟩ := h
  exact ⟨M,mem_terms.mp m⟩

theorem one (existsCover : HasCover t.A U) (unique : Rigid t U) : value t U = 1 := by
  obtain ⟨M,m⟩ := existsCover
  have h : terms t U = {M} := by
    ext N
    rw [mem_terms,mem_singleton]
    exact ⟨fun n => unique n m,fun e => e.symm ▸ m⟩
  simp [value,h]

theorem exposed (nz : co t U x ≠ 0) : x ∈ U ∧ HasCover t.A (U.erase x) := by
  unfold co at nz
  split at nz
  · exact ⟨by assumption,covered nz⟩
  · contradiction

theorem co_one (mem : x ∈ U) (existsCover : HasCover t.A (U.erase x))
    (unique : Rigid t (U.erase x)) : co t U x = 1 := by
  rw [co,ite_eq_left mem,one existsCover unique]

@[simp] theorem zero (off : x ∉ U) : co t U x = 0 := by simp [co,off]

end GMP.Panels.Pf
