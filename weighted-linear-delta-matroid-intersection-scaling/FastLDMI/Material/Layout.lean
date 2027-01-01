import FastLDMI.Material.Round
import FastLDMI.Frontier.Sparse

/-!
# Allocated axes and a sparse simultaneous basis change

The position array identifies the payload axes. The inverse table
distinguishes them from scratch space in constant time. A temporary
axis must be fresh at its first use.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

structure Layout (m n : ℕ) where
  pos : Fin m → Fin n
  atIndex : Fin n → Option (Fin m)

def Layout.Valid (b : Layout m n) :=
  ∀ i j, b.atIndex i = some j ↔ b.pos j = i

def Layout.extend (b : Layout m n) (v : Fin m → K) (x : Fin n) :=
  match b.atIndex x with
  | some j => v j
  | none => 0

def Layout.core (b : Layout m n) (A : Sq K n) := A.submatrix b.pos b.pos

def Blank (A : Sq K n) (j : Fin n) := ∀ i, A i j = 0 ∧ A j i = 0

def BlankAt (A : Sq K n) (f : Fin k → Fin n) := ∀ i, Blank A (f i)

def Effect (q : Fin k → Fin m) (R : Rect K k m) (L : Sq K m) :=
  ∀ (x : Fin m → K) j, (x ᵥ* L) j = x j + ∑ i, x (q i)*R i j

def selectedRows (q : Fin k → Fin m) (L : Sq K m) : Rect K k m :=
  of fun i j => mixing L (q i) j

theorem sparse_effect {L : Sq K m} {s : Flags m} {g : Fin k → Fin m}
    (a : Sparse (mask s) L) (t : Chosen s g) :
    Effect g (selectedRows g L) L := by
  intro x j
  let D : Matrix Unit (Fin m) K := of fun _ => x
  have y := a.right D () j
  change (x ᵥ* L) j = x j + ∑ i ∈ mask s, x i*mixing L i j at y
  rw [y]
  congr 1
  symm
  refine sum_bij (fun i _ => g i) (fun i _ => (t.range _).mpr ⟨i,rfl⟩)
    (fun _ _ _ _ e => t.injective e) ?_ (fun _ _ => rfl)
  intro i h
  obtain ⟨v,rfl⟩ := (t.range _).mp h
  exact ⟨v,mem_univ _,rfl⟩

variable {b : Layout m n} {f : Fin k → Fin n}

omit [Field K] in
theorem Layout.Valid.read (e : b.Valid) (i : Fin m) : b.atIndex (b.pos i) = some i :=
  (e _ _).mpr rfl

omit [Field K] in
theorem Layout.Valid.injective (e : b.Valid) : Function.Injective b.pos := by
  intro i j t
  exact Option.some.inj ((e.read i).symm.trans ((e _ j).mpr t.symm))

theorem Layout.Valid.extend (e : b.Valid) (v : Fin m → K) (i : Fin m) :
    b.extend v (b.pos i) = v i := by simp [Layout.extend,e.read]

structure Slot (b : Layout m n) (f : Fin k → Fin n) : Prop where
  layout : b.Valid
  unique : Function.Injective f
  away : ∀ i, b.atIndex (f i) = none

theorem Slot.separate (w : Slot b f) (i : Fin k) (j : Fin m) : f i ≠ b.pos j := by
  intro e
  have t := w.away i
  rw [e,w.layout.read] at t
  contradiction

theorem Slot.erase (w : Slot b f) (v : Fin m → K) (i : Fin k) :
    b.extend v (f i) = 0 := by simp [Layout.extend,w.away]

end
end FastLDMI.Material
