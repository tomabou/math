import UCore
import UFacBounds
import FactorArrays

/-! # Executable views of the selected factors

The controller looks up a selected column, or returns the zero wire
for a padding channel. The stacked factors are views of a tabulated
family of pairs. Each lookup follows a bounded number of addresses.
The linear maps corresponding to the views occur only in the proofs.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

structure UpdateSlots (I J K : Type) where
  left : Matrix J (I × Bool) Slot
  right : Matrix (I × Bool) K Slot

variable {F I J K : Type} [Field F] [Height F] {s t : Tape F} {L L' : ℕ}

namespace Coeff

structure Pair (J K : Type) where
  left : Matrix J Bool Slot
  right : Matrix Bool K Slot

def pick {r : ℕ} (g : Fin r → K) (A : Matrix J K Slot) (H : Matrix K K Slot) :
    Pair J K where
  left := Matrix.of fun i b => select g (fun j => A i j) b
  right := Matrix.of fun b j => select g (fun i => H i j) b

def stack (w : I → Pair J K) : UpdateSlots I J K where
  left := Matrix.of fun i a => (w a.1).left i a.2
  right := Matrix.of fun a j => (w a.1).right a.2 j

def Represents (s : Tape F) (a : Pair J K) (M : Matrix J K F) (L : ℕ) :=
  ∃ U : Matrix J Bool F, ∃ V : Matrix Bool K F,
    s.Mat a.left U L ∧ s.Mat a.right V L ∧ U * V = M

theorem Represents.use {a : Pair J K} {M : Matrix J K F}
    (h : Represents s a M L) (st : s ≤ t) : Represents t a M L := by
  obtain ⟨U,V,hU,hV,eq⟩ := h
  exact ⟨U,V,hU.use st,hV.use st,eq⟩

theorem picked [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {r : ℕ} {f : Fin r → J} {g : Fin r → K}
    {A : Matrix J K Slot} {H : Matrix K K Slot} {M : Matrix J K F} {G : Matrix K J F}
    (a : s.Mat A M L) (h : s.Mat H (G * M) L) (pos : 1 ≤ L)
    (v : Elim.Valid M G f g) (piv : M * G * M = M) (hr : r ≤ 2) :
    Represents s (pick g A H) M L := by
  obtain ⟨ι,e⟩ := padding hr
  refine ⟨_,_,?_,?_,Factor.multiply g ι M G v piv⟩
  · intro i b
    change s.Val (select g (fun j => A i j) b) (Factor.columns g ι M i b) L
    by_cases hb : b ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := hb
      rw [select_in _ _ e, Factor.columns_in]
      exact a i (g j)
    · rw [select_out _ _ e _ hb, Factor.columns_out _ _ _ _ _ hb]
      exact s.zero.mono pos
  · intro b j
    change s.Val (select g (fun i => H i j) b) (Factor.rows g ι (G * M) b j) L
    by_cases hb : b ∈ Set.range ι
    · obtain ⟨i,rfl⟩ := hb
      rw [select_in _ _ e, Factor.rows_in]
      exact h (g i) j
    · rw [select_out _ _ e _ hb, Factor.rows_out _ _ _ _ _ hb]
      exact s.zero.mono pos

end Coeff

variable [DecidableEq I] [DecidableEq K]

structure Tape.Upd (s : Tape F) (w : UpdateSlots I J K) (u : MatUpdate I J K F)
    (L : ℕ) : Prop where
  left : s.Mat w.left (Factor.upU u) L
  right : s.Mat w.right (Factor.upL u) L

variable {w : UpdateSlots I J K} {u : MatUpdate I J K F}

theorem Tape.Upd.use (h : s.Upd w u L) (st : s ≤ t) : t.Upd w u L :=
  ⟨h.left.use st,h.right.use st⟩

theorem Tape.Upd.mono (h : s.Upd w u L) (le : L ≤ L') : s.Upd w u L' :=
  ⟨h.left.mono le,h.right.mono le⟩

theorem Coeff.stacked [Fintype I] [Fintype K] {a : I → Coeff.Pair J K}
    {P : I → Matrix J K F} (h : ∀ i, Coeff.Represents s (a i) (P i) L) :
    ∃ u, s.Upd (Coeff.stack a) u L ∧ Factors u (fun i => Matrix.toLin' (P i)) := by
  unfold Coeff.Represents at h
  choose U V hu hv eq using h
  refine ⟨Factor.assemble U V,⟨?_,?_⟩,Factor.assemble_factors _ _ _ eq⟩
  · intro i c
    exact (hu c.1 i c.2).congr (Factor.upU_assemble U V i c).symm
  · intro c j
    exact (hv c.1 c.2 j).congr (Factor.upL_assemble U V c j).symm

end SymbolicRank.Uniform
