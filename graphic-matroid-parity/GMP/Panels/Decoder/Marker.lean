import GMP.Panels.Decoder.Homogeneous

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


variable (F : Forest P.D)

def eligible (i : Fin p) :=
  if P.tree i then F.c i.succ = i.succ ∧ F.c i.succ ≠ F.c 0 else i ∉ F.S

def marker (u : Fin p → Bit) (i : Fin p) :=
  if P.tree i then P.potential u i.succ else u i

theorem marker_add (u t : Fin p → Bit) (i : Fin p) :
    P.marker (u+t) i = P.marker u i + P.marker t i := by
  simp only [marker,P.potential_add,Pi.add_apply]
  split <;> rfl

theorem marker_zero (i : Fin p) : P.marker 0 i = 0 := by simp [marker,potential]

theorem rep_active (act : Active P.tree v) : Active P.tree (F.c v) := by
  let flag := fun x => if Active P.tree x then (1 : Bit) else 0
  have eq := F.connected flag (fun i _ => by
    simp [flag,(P.verticesD i).1,(P.verticesD i).2]) v
  by_contra no
  simp [flag,act,no] at eq

theorem constant_from_markers (null : P.Kernel u)
    (no : ∀ i, P.eligible F i → P.marker u i = 0) (act : Active P.tree v) :
    P.potential u v = 0 := by
  have constraint := (P.null_criterion.mp null).2
  have col (x) : P.potential u x = P.potential u (F.c x) := F.connected _ (fun j _ =>
    (add_zero_iff _ _).mp (congrFun constraint j)) _
  rw [col v]
  by_cases root : F.c v = F.c 0
  · rw [root,← col,P.root_potential]
  rcases P.rep_active F act with eq|⟨i,tree,eq⟩
  · rw [eq,P.root_potential]
  have here : F.c i.succ = i.succ := by rw [← eq,F.idem]
  have on : P.eligible F i := by rw [eligible,tree,ite_eq_left rfl,here]; exact ⟨rfl,eq ▸ root⟩
  have read := no i on
  rw [marker,tree,ite_eq_left rfl,← eq] at read
  exact read


end Fragment
end GMP.Panels.Decoder

