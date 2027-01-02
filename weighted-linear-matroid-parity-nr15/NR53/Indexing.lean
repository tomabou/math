import NR53.Loom

/-! Numbering of the expanded pairs. -/
set_option autoImplicit false
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan
variable {F I : Type}
namespace Loom
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)}

structure Index (x : Loom F) (d : Fan I (Fin x.a) (Fin x.h)) where
  order : d.Rows ≃ Fin x.b
  get : ∀ i, x.ids.2 (order i).val = i.val.val

theorem indexed (w : ∀ i, d.row i = (x.2.2.1 i.val).2.1) : Nonempty (Index x d) := by
  have y : Lists (fun j => (x.2.2.1 j).2.1) x.a x.ids := enumerate_spec _ _
  let f : Fin x.b → d.Rows := fun j => ⟨⟨x.ids.2 j.val,(y.valid _ j.isLt).1⟩,by
    rw [w]; exact (y.valid _ j.isLt).2⟩
  have u : Function.Bijective f := by
    refine ⟨fun i j h => Fin.ext (y.inject _ i.isLt _ j.isLt
      (congrArg (fun q : d.Rows => q.val.val) h)),?_⟩
    intro i
    obtain ⟨j,hj,a⟩ := y.all _ i.val.isLt ((w i.val) ▸ i.property)
    exact ⟨⟨j,hj⟩,Subtype.ext (Fin.ext a)⟩
  let e := Equiv.ofBijective f u
  exact ⟨e.symm,fun i => congrArg (fun q : d.Rows => q.val.val) (e.apply_symm_apply i)⟩

namespace Index
variable (o : Index x d)

def number : d.Ports (Fin x.c) ≃ Fin x.p :=
  (Equiv.sumCongr o.order ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

theorem row (i : d.Rows) : (o.number (.inl i)).val = (o.order i).val := rfl

theorem group (g : Fin x.h) :
    (o.number (.inr (.inl g))).val = x.b+g.val := rfl

theorem axis (i : Fin x.a) :
    (o.number (.inr (.inr (.inl i)))).val = x.k+i.val := by
  simp only [k,Nat.add_assoc]; rfl

theorem pure (i : Fin x.c) :
    (o.number (.inr (.inr (.inr i)))).val = x.k+x.a+i.val := by
  simp only [k,Nat.add_assoc]; rfl

end Index
end Loom
end NR53.Rack
