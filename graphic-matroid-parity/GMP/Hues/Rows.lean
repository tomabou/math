import GMP.Hues.Access
import GMP.Near.Prefix.Ordinary

/-!
# Atomic row access under an unchanged global registry

The validity of the numerical tables does not duplicate the credit
for color merges. During a query the registry has a specified value,
and the zero-credit atomic backend preserves this value.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Near GMP.Near.Prefix

variable {N : ℕ} {u v : Front (Fin N)} {z : Hues.State}

def one (p : Hues.State × ℕ) : Run ℕ :=
  branch (access.alive p) (fun _ => Cost.add p.2 1) (fun _ => ret 0)

theorem one_expr : Expr Bit one := by certify_cost [access.check]

def cell : Reader Hues.State := ⟨one,one_expr⟩

def entries (u : Front (Fin N)) (z : Hues.State) : World Hues.State where
  count := N
  member j i := i = j ∧ active u i
  color := color u
  valid e := e = z ∧ Hues.Valid u e
  bank _ := 0

theorem cell_bound : ReadBound cell 7 := by
  intro p
  change (one p).2 ≤ _
  have cost : (access.alive p).2 = 5 := rfl
  cases h : (access.alive p).1 <;> simp [one,branch,h,cost,Cost.add,ret]

theorem singles (u : Front (Fin N)) (z : Hues.State) :
    Singles cell (entries u z) := by
  intro e ok j hj i
  let a : Fin N := ⟨j,hj⟩
  change (i = a.val ∧ active u i) ↔ (one (e,a.val)).1 = i+1
  rw [one,Valid.alive ok.2]
  by_cases hi : i = a.val
  · subst i
    cases val : u.keep a <;> simp [branch,Cost.add,ret,val]
  · cases val : u.keep a <;> simp [branch,Cost.add,ret,hi,Ne.symm hi]

theorem palette (u : Front (Fin N)) (z : Hues.State) :
    Prefix.Colors access.palette (entries u z) N (key u) := by
  constructor
  · rintro e ok i ⟨j,hj,rfl,_⟩
    let a : Fin N := ⟨i,hj⟩
    change (access.palette.row.read (e,a.val+1)).1 = color u a.val
    rw [Valid.row ok.2,color_val]
  · intro e ok j pos small
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl _ pos)
    | succ i =>
      let a : Fin N := ⟨i,small⟩
      change (access.palette.ref.read (e,a.val+1)).1 = color u a.val
      rw [Valid.ref ok.2,color_val]

theorem later_entries (h : u.Refines v) (z w : Hues.State) :
    Advances (entries u z) (entries v w) :=
  ⟨le_rfl,fun _ _ _ q => ⟨q.1,(changes h).delete _ q.2⟩,color_eq h⟩

def base := (atoms access.palette cell).indirect

theorem base_laws {r : Links} (good : Points (entries u z) r) :
    Laws base ((entries u z).indirect r) 10 :=
  (atom_laws (singles u z) (palette u z) cell_bound).indirect good

end GMP.Hues.Private
