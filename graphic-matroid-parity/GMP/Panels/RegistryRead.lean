import GMP.Panels.RegistryPalette

/-!
# Constant-time addressing for exclusions and witnesses
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors

variable {S : Type} {n k x : ℕ} {u : Front (Fin n)} {φ : Equiv.Perm (Fin n)}
  {R : Model S} {s : State S}

structure Registration (R : Model S) (u : Front (Fin n)) (φ : Equiv.Perm (Fin n))
    (s : State S) (k : ℕ) : Prop where
  index : Palette.Fits φ s.1.1
  lists : Rep (physical φ u) s.1.2
  active : R s.2 (rows (physical φ u)) k

def label (z : State S × ℕ) : Run (Bool × ℕ) :=
  Cost.bind (Cost.size z.1.1.1.1) fun n =>
  Cost.bind (Cost.lt z.2 n) fun valid =>
  Cost.bind (Cost.read z.1.1.1.1 z.2 0) fun c =>
  ret (valid,c)

def probe (z : State S × ℕ) : Run (Bool × ℕ × ℕ) :=
  Cost.bind (Cost.read z.1.1.2.1 z.2 (false,0,0)) fun v =>
  Cost.bind (Cost.read z.1.1.1.2 v.2.1 0) fun logical =>
  ret (v.1,logical,v.2.1)

theorem label_expr : Expr Bit (label (S := S)) := by certify_cost
theorem probe_expr : Expr Bit (probe (S := S)) := by certify_cost

theorem label_cost (z : State S × ℕ) : (label z).2 = 6 := rfl
theorem probe_cost (z : State S × ℕ) : (probe z).2 = 4 := rfl

theorem Registration.label (h : Registration R u φ s k) (i : Fin n) :
    Registry.label (s,i.val) = ((true,(φ i).val),6) := by
  simp [Registry.label,Cost.bind,Cost.read,Cost.size,Cost.lt,ret,h.index.forward,
    Array.getElem?_eq_some_iff.mp (h.index.label i) |>.choose_spec]

theorem Registration.label_outside (h : Registration R u φ s k) (off : n ≤ x) :
    Registry.label (s,x) = ((false,0),6) := by
  simp [Registry.label,Cost.bind,Cost.read,Cost.size,Cost.lt,ret,h.index.forward,not_lt.mpr off]

theorem Registration.probe (h : Registration R u φ s k) (i : Fin n) :
    Registry.probe (s,i.val) = ((u.keep i,(u.tint i).val,(φ (u.tint i)).val),4) := by
  obtain ⟨x,e⟩ := h.lists.find i
  simp only [Registry.probe,Cost.bind,Cost.read,e,Option.getD_some,physical,
    h.index.back,Equiv.symm_apply_apply,ret]

theorem Registration.shrink {s' : S} {k' : ℕ}
    (h : Registration R u φ s k) (next : R s' (rows (physical φ u)) k') :
    Registration R u φ (s.1,s') k' := ⟨h.index,h.lists,next⟩

def allowance (c : ℕ) (u : Front (Fin n)) (k : ℕ) :=
  k + (2*c+40)*u.relabel

theorem allowance_le (c : ℕ) (u : Front (Fin n)) (k : ℕ) :
    allowance c u k ≤ k + (2*c+40)*(n*n.log2) := by
  have h := u.relabel_le
  rw [Fintype.card_fin] at h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

end GMP.Panels.Registry
