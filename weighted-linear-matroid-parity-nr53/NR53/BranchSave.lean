import NR53.PopView
import NR53.FuseNode

/-! At creation, the top fields of each new stack record
are exactly the change of basis and the old cross contacts. -/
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

include data q w in
theorem push (e : g.stage.level m.val = 2) (f : ¬Save.Fused g m) :
    Tree A root (Save.record g x₀ h t) m.val {i | g.toHead i = m} (g.forward ∘ u) := by
  let d := saved g (fun _ => 0) h (fun _ => fun _ _ _ _ => False) w
  have y (i) (r : g.toHead i = m) : Save.record g x₀ h t i =
      Pile.add (h i) t (Wedge.home R i).val (g.coeff i) x₀ i.val := by
    rw [Save.record,r,ite_eq_right f,Save.update,Save.stage_at g m _ r,ite_eq_left e]
  refine .node (d := d) (v := u) (g.held _) (fun i r => (Save.heads g m i).mpr r) ?_ ?_ ?_ ?_ ?_
  · intro k r i t
    change Wedge.home R i = k at t
    exact (Save.heads g m i).mp (t.symm ▸ r)
  · constructor
    · intro i a; rw [y i a]; exact Nat.succ_pos _
    · intro i a; rw [y i a]; exact Pile.previous ..
    · intro i a; rw [y i a,Pile.top_add]; rfl
    · intro i a; rw [y i a,Pile.top_add]; rfl
    · intro i a k _; rw [y i a,Pile.top_add]; exact data _ _
  · exact fun k r => q.trees _ r.2
  · exact fun i _ k _ b => q.cross i k b
  · intro i r
    apply (q.support i).same (M := g.forward)
    intro k h
    have b : g.stage.pin k = m.val :=
      (g.together ((home_iff R _ _).mp h)).trans
        (congrArg Subtype.val (show g.toHead i = m from r))
    rw [g.entry,Plate.axis_at,b]
    rfl

theorem old (z : ¬(g.stage.level m.val = 2 ∧ ¬Save.Fused g m)) :
    ∀ i, g.toHead i = m → Wedge.home R i = m.val ∧ g.coeff i = 0 := by
  by_cases f : g.stage.level m.val = 2
  · exact (Classical.byContradiction fun h => z ⟨f,h⟩ : Save.Fused g m).2
  have r := mt (g.hot _).mpr f
  intro i b
  have a := (g.single m r i).mp b
  refine ⟨(congrArg R.hub a).trans (g.old_pin m r),?_⟩
  simp [Guide.coeff,a,r]

end Recording
end NR53.Phys
