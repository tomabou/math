import NR53.BranchSave

/-! Combining both growing and unchanged sites in a single
transition to the new dictionary. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
namespace Recording
variable (g : Guide E) (w : Alt B)
  (x₀ : Data F) (data : ∀ i k : Fin n, edge x₀ i.val k.val = B i k)
  (q : View A root h (Wedge.home R) B u) (m : g.Heads)

theorem steady (z : ¬(g.stage.level m.val = 2 ∧ ¬Save.Fused g m)) (i : Fin n) :
    Wedge.home R i = m.val ↔ g.toHead i = m := by
  refine ⟨fun y => ?_,fun r => (old g m z i r).1⟩
  have a : R.ofAxis i = R.ofAxis m.val := by
    simpa only [Wedge.home,R.own] using congrArg R.ofAxis y
  exact Subtype.ext ((g.together a).trans m.property)

include q in
theorem no_push (z : ¬(g.stage.level m.val = 2 ∧ ¬Save.Fused g m)) :
    Tree A root (Save.record g x₀ h t) m.val {i | g.toHead i = m} (g.forward ∘ u) := by
  have l : Wedge.home R m.val = m.val := (steady g m z _).mpr (g.held m)
  have o := q.trees _ l
  rw [Set.ext (steady g m z)] at o
  apply o.change
  · intro i b
    left
    rw [Save.record,show g.toHead i = m from b]
    split
    · rfl
    rename_i f
    rw [Save.update,Save.stage_at g m i b,ite_eq_right (fun e => z ⟨e,f⟩)]
    split <;> rfl
  intro i b
  apply (o.local_row i b).same (M := LinearMap.id) (N := g.forward)
  intro k y
  rw [g.entry,(old g m z k y).2,zero_smul,add_zero]
  rfl

include data q w in
theorem step :
    View A root (Save.record g x₀ h t) g.stage.pin (g.outside B) (g.forward ∘ u) := by
  have gets (i k) (b : Wedge.home R i = Wedge.home R k) :
      g.stage.pin i = g.stage.pin k := g.together ((home_iff R i k).mp b)
  refine ⟨g.stage.fixed,?_,?_⟩
  · intro j y
    let m : g.Heads := ⟨j,y⟩
    have e : {i | g.stage.pin i = j} = {i | g.toHead i = m} :=
      Set.ext fun _ => ⟨fun v => Subtype.ext v,fun v => congrArg Subtype.val v⟩
    rw [e]
    by_cases z : g.stage.level m.val = 2 ∧ ¬Save.Fused g m
    · exact push g w x₀ data q m z.1 z.2
    exact no_push g x₀ q m z
  · intro i k a
    rw [q.cross i k (mt (gets i k) a)]
    apply (q.support i).pairing (q.support k) (M := g.forward)
    intro r b s d
    have different : g.stage.pin r ≠ g.stage.pin s :=
      fun y => a ((gets r i b).symm.trans (y.trans (gets s k d)))
    have e := g.outer w r s
    rw [ite_eq_right different] at e
    exact e.symm

end Recording
end NR53.Phys
