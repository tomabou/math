import NR15.Flag.TideAtom
import NR15.Flag.CrossRun
/-! Logical channel values for a restricted (black-only) or full
sweep. Masking a probe is needed only in the proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Beam
open NR53 NR53.Wedge Module NR15.Run NR15.Flag.Ordered
open NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {s : Fin N → ℤ} {i j k : Fin N} {u v : ℤ} {T : Set (Fin N)}
    {A B : Fin N → F} {c : Bool}
    {uid : Fin N → ℕ} {row : Ids}
    {φ : Dual F (Fin N → F)}

def want (s : Fin N → ℤ) (c : Bool) (i : Fin N) := c = false ∨ s i = 1

def mask (F : Type) [Field F] (s : Fin N → ℤ) (c : Bool) :
    (Fin N → F) →ₗ[F] (Fin N → F) where
  toFun A i := if want s c i then A i else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply];split <;> simp
  map_smul' _ _ := by ext; simp only [Pi.smul_apply,RingHom.id_apply];split <;> simp

def probe (s : Fin N → ℤ) (c : Bool) (φ : Dual F (Fin N → F)) :=
  φ.comp (mask F s c)

theorem same (a : solid s u A) (h : c = false ∨ u = 1) :
    probe s c φ A = φ A := by
  have e : mask F s c A = A := by
    ext i
    change (if want s c i then A i else 0) = _
    split
    · rfl
    next y =>
      by_contra m
      exact y (h.imp_right (fun e => (a _ (Ne.symm m)).trans e))
  rw [probe,LinearMap.comp_apply,e]

theorem skip (a : solid s (s i) A) (h : ¬want s c i) :
    probe s c φ A = 0 := by
  have e : mask F s c A = 0 := by
    ext j
    change (if want s c j then A j else 0) = 0
    split
    next u =>
      by_contra m
      exact h (u.imp_right (fun e => (a _ m).symm.trans e))
    rfl
  rw [probe,LinearMap.comp_apply,e,map_zero]

structure Lists (uid : Fin N → ℕ) (s : Fin N → ℤ) (c : Bool) (T : Set (Fin N))
    (row : Ids) : Prop where
  unique : Function.Injective uid
  listed : Set.InjOn row.2 (range row.1)
  covered : ∀ i, uid i ∈ Tile.names row ↔ i ∈ T ∧ want s c i
  named : ∀ j ∈ Tile.names row, ∃ i, uid i = j

def addr (uid : Fin N → ℕ) {V : Type} [Zero V] (x : Fin N → V) (k : ℕ) :=
  if h : ∃ i, uid i = k then x h.choose else 0

theorem at_uid (h : Function.Injective uid) {V : Type} [Zero V] (x : Fin N → V) (i : Fin N) :
    addr uid x (uid i) = x i := by
  have e : ∃ k, uid k = uid i := ⟨_,rfl⟩
  rw [addr,dite_eq_left e,h e.choose_spec]

variable (r : Lists uid s c T row)
include r

theorem Lists.rows {l : ℕ} (h : l ∈ Tile.names row) :
    ∃ i ∈ T, want s c i ∧ uid i = l := by
  obtain ⟨i,rfl⟩ := r.named _ h
  exact ⟨i,((r.covered i).mp h).1,((r.covered i).mp h).2,rfl⟩

theorem Lists.read {i : Fin N} (x : Fin N → Fin N → F) (p : i ∈ T) (w : solid s (s i) (x i)) :
    Sluice.read row (addr uid (φ ∘ x)) (uid i) = probe s c φ (x i) := by
  by_cases h : want s c i
  · rw [Sluice.read,ite_eq_left ((r.covered _).mpr ⟨p,h⟩),at_uid r.unique,same w h]
    rfl
  rw [Sluice.read,ite_eq_right (fun e => h ((r.covered _).mp e).2),skip w h]

end NR15.Flag.Aux.Beam

