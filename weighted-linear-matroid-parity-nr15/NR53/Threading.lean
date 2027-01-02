import NR53.Indexing
import NR53.Tokens

/-! Correctness of the generated tokens, independent of the
particular order in which the shared rows were enumerated. -/
set_option autoImplicit false
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan
variable {F I : Type} [Field F]

namespace Loom
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {B : Matrix I I F}
  {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}

structure Describes (x : Loom F) (d : Fan I (Fin x.a) (Fin x.h)) (o : x.Index d)
    (a : ArrayFor d (Fin x.c) x.tray) (m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1) : Prop where
  address : a.pair = o.number
  key_eq : m.aux = x.key
  role : ∀ j, m.row (d.pos j) = d.row j
  recs : ∀ j : Fin x.a, x.2.2.1 j.val =
    (m.idx (d.pos j),d.row j,2*(d.side j).1.val + leg (d.side j).2)
  pure : ∀ i : Fin x.c, ∀ b, m.row (a.free (.inl (i,b))) = false ∧
    x.2.2.2.1 (2*i.val+leg b) = m.idx (a.free (.inl (i,b)))
  unit : ∀ i : ↥(loose x.r x.k), m.row (a.free (.inr i)) = true ∧
    x.2.2.2.2 (i.val.val-2*x.k) = m.idx (a.free (.inr i))

namespace Describes
variable (v : Describes x d o a m)
include v

theorem rows (j : Fin x.p) (y : j.val < x.k) (b : Bool) :
    let z := d.tag (a.place (realName j b))
    m.basic z = true ∧ x.rowToken (2*j.val+leg b) = m.number z := by
  obtain ⟨l,rfl⟩ := a.pair.surjective j
  dsimp only
  rw [a.on_pair]
  rcases l with j|g|j|j
  · have e : (a.pair (.inl j)).val = (o.order j).val := by rw [v.address]; rfl
    rw [e,at_row _ _ (o.order j).isLt,o.get,v.recs]
    cases b <;> simp [Arraying.wherePair,tag,Format.number,Format.basic,v.key_eq,key,v.role,j.2]
  · have e : (a.pair (.inr (.inl g))).val = x.b+g.val := by rw [v.address,o.group]
    rw [e,at_group _ _ g.isLt]
    simp [Arraying.wherePair,tag,Format.number,Format.basic,v.key_eq,key]
  · rw [v.address,o.axis] at y; omega
  · rw [v.address,o.pure] at y; omega

theorem columns (j : Fin x.p) (y : x.k ≤ j.val) (b : Bool) :
    let z := d.tag (a.place (realName j b))
    m.basic z = false ∧ x.colToken (2*j.val+leg b) = m.number z := by
  obtain ⟨l,rfl⟩ := a.pair.surjective j
  dsimp only
  rw [a.on_pair]
  rcases l with j|g|j|j
  · rw [v.address,o.row] at y
    have := (o.order j).isLt; unfold k at y; omega
  · rw [v.address,o.group] at y
    have := g.isLt; unfold k at y; omega
  · rw [v.address,o.axis,at_axis _ _ j.isLt,v.recs]
    cases b <;> cases y : d.row j <;>
      simp [Arraying.wherePair,tag,Format.number,Format.basic,v.key_eq,key,v.role,y]
  · rw [v.address,o.pure,at_pure]
    simp [Arraying.wherePair,tag,Format.number,Format.basic,(v.pure j b).1,(v.pure j b).2]

theorem tagged : Tagged x.tray a m x.sized := by
  constructor
  · rintro (⟨j,b⟩|i)
    · rw [row_token]
      exact v.rows j.val (given.mp j.property) b
    · rw [row_token]
      change _ ∧ x.rowToken i.val.val = _
      rw [at_unit _ _ (single.mp i.property)]
      exact ⟨(v.unit i).1,congrArg (Prod.mk true) (v.unit i).2⟩
  · intro i h b
    rw [column_token]
    exact v.columns i h b

end Describes
end Loom
end NR53.Rack
