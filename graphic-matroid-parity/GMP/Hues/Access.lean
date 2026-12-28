import GMP.Hues.Book
import GMP.Near.Bins.Persistent

/-!
# Current row values and permanent references

Both entry points decode the name of the original row. Even an erased
row retains its color, so a stable reference to it stays meaningful
through subsequent merges.
-/

namespace GMP.Hues

open GMP.Cost GMP.Panels

def alive (x : State × ℕ) : Run Bool :=
  Cost.bind (Registry.probe x) fun t => ret t.1

def read (x : State × ℕ) : Run ℕ :=
  Cost.bind (Cost.sub x.2 1) fun i =>
  Cost.bind (Registry.probe (x.1,i)) fun t => Cost.add t.2.1 1

theorem alive_expr : Expr Bit alive := by certify_cost [Registry.probe_expr]
theorem read_expr : Expr Bit read := by certify_cost [Registry.probe_expr]

def reader : Near.Prefix.Reader State := ⟨read,read_expr⟩

def access : Near.Bins.Access State := ⟨⟨reader,reader⟩,alive,alive_expr⟩

variable {N : ℕ} {u v : Front (Fin N)} {z : State}

theorem Valid.alive (ok : Valid u z) (i : Fin N) :
    access.alive (z,i.val) = (u.keep i,5) := by
  obtain ⟨_,h⟩ := ok
  change Hues.alive (z,i.val) = _
  rw [Hues.alive,h.probe]
  rfl

theorem Valid.read (ok : Valid u z) (i : Fin N) :
    reader.read (z,i.val+1) = ((u.tint i).val+1,8) := by
  obtain ⟨_,h⟩ := ok
  simp only [reader,Hues.read,Cost.bind,Cost.sub,Nat.add_sub_cancel,h.probe,Cost.add]

theorem Valid.row (ok : Valid u z) (i : Fin N) :
    access.palette.row.read (z,i.val+1) = ((u.tint i).val+1,8) := ok.read i

theorem Valid.ref (ok : Valid u z) (i : Fin N) :
    access.palette.ref.read (z,i.val+1) = ((u.tint i).val+1,8) := ok.read i

def active (u : Front (Fin N)) (i : ℕ) :=
  ∃ a : Fin N, a.val = i ∧ u.keep a = true

def color (u : Front (Fin N)) (i : ℕ) :=
  if h : i < N then (u.tint ⟨i,h⟩).val + 1 else 0

def key (u : Front (Fin N)) : ℕ → ℕ
  | 0 => 0
  | i+1 => color u i

def snap (u : Front (Fin N)) : Near.Bins.Snapshot State :=
  ⟨Valid u,bank u,active u,color u,N,key u⟩

@[simp] theorem active_val (u : Front (Fin N)) (i : Fin N) :
    active u i.val ↔ u.keep i = true := by
  constructor
  · rintro ⟨a,h,ha⟩
    rwa [← Fin.ext h]
  · exact fun h => ⟨i,rfl,h⟩

@[simp] theorem color_val (u : Front (Fin N)) (i : Fin N) :
    color u i.val = (u.tint i).val+1 := dite_eq_left i.isLt

@[simp] theorem key_succ (u : Front (Fin N)) (i : ℕ) :
    key u (i+1) = color u i := rfl

theorem color_eq (r : u.Refines v) (i j : ℕ) (same : color u i = color u j) :
    color v i = color v j := by
  by_cases hi : i < N <;> by_cases hj : j < N <;> simp [color,hi,hj] at same ⊢
  exact congrArg Fin.val (r.same _ _ (Fin.ext same))

theorem changes (r : u.Refines v) : Near.Bins.Changes (snap u) (snap v) := by
  refine ⟨le_rfl,?_,color_eq r,?_⟩
  · rintro i ⟨a,e,h⟩
    exact ⟨a,e,r.kept _ h⟩
  · intro i j _ same
    cases j with
    | zero =>
      change color u i = 0 at same
      change color v i = 0
      unfold color at *
      split <;> simp_all
    | succ j => exact color_eq r i j same

end GMP.Hues
