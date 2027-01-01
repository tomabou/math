import FastLDMI.Audit.Field.Products

/-!
Reusing the transfer in a checked access to load a scalar length
header. The default has already been evaluated in both branches. On a
failed bounds check we copy this one slot, which may be a row handle.
-/
namespace FastLDMI.Audit.FieldCheck
open MM

variable {F A B : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F] {m n : Nat}

def checked (d : Bound m) (p : Program F A (Fin m → B)) (i : Program F A (Fin n))
    (q : Program F A B) (x : A) : Result B :=
  let u := (p.pair (i.pair q)).run x
  let b := u.value.2.1
  let y := if h : b.val < d.length then u.value.1 ⟨b.val,d.correct ▸ h⟩ else u.value.2.2
  ⟨y,u.cost+1+1+1+1⟩

theorem checked_exact (d : Bound m) (p : Program F A (Fin m → B))
    (i : Program F A (Fin n)) (q : Program F A B) (x : A) :
    checked d p i q x = (p.safe i q).run x := by
  rw [d.eq_given]
  rfl

end FastLDMI.Audit.FieldCheck
