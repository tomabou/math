import FastLDMI.Tier.Route.Motion

/-! # Cropping a product recovers exactly its selected factors -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}

variable {z : Track policy F}

open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}


namespace Track
variable (z : Track policy F)

include z
theorem rotates (e : V ≃ Fin m) (h : t ≤ k) :
    Rotates (chain e F t h) := by
  induction t with
  | zero => exact Rotates.one
  | succ t ih => exact (motion_rotate e (z.step ⟨t,h⟩).good).mul (ih (by omega))

theorem selected (e : V ≃ Fin m) (J : Finset V) (h : t ≤ k) :
    Rotates (Trial.subchain e F J t h) := by
  induction t with
  | zero => exact Rotates.one
  | succ t ih =>
    rw [Trial.subchain]
    split
    · exact (motion_rotate e (z.step ⟨t,h⟩).good).mul (ih (by omega))
    exact ih _

theorem nested (e : V ≃ Fin m) (α : Fin k) : Rotates (Trial.nested e F α) :=
  (motion_rotate e (z.step α).good).mul (z.selected e _ _)

theorem confined (e : V ≃ Fin m) (α : Fin k) :
    Trial.Confined (lift (Trial.region e (F α))) (motion e (F α)) :=
  confined_motion (z.step α).good (Trial.localize e (z.step α).good)

theorem respects (α β : Fin k) (d : β < α) :
    Trial.Respect (F α).item.scope (F β) :=
  fun i v => z.ordered _ _ d i _ v (z.step β).good.hub

theorem bounded (e : V ≃ Fin m) (α β : Fin k) (d : β < α) (u : (F β).item.hub ∈ (F α).item.scope) :
    Trial.Confined (lift (Trial.region e (F α))) (motion e (F β)) :=
  confined_motion (z.step β).good ((z.respects α β d).chosen e (z.step β).good u)

theorem omitted (e : V ≃ Fin m) (α β : Fin k) (d : β < α) (u : (F β).item.hub ∉ (F α).item.scope) :
    Trial.Confined (also (lift (Trial.region e (F α)))) (motion e (F β)) := by
  apply (z.confined e β).widen
  intro i
  cases i with
  | inl f => exact fun g a => u (((z.respects α β d) _ g).mp a)
  | inr f => exact fun g a => u (((z.respects α β d) _ g).mp a)

theorem prior (e : V ≃ Fin m) (α : Fin k) (d : t ≤ α.val) :
    let C := lift (Trial.region e (F α))
    let h := le_trans d α.isLt.le
    Split C C (chain e F t h) ∧
      part C (chain e F t h) = Trial.subchain e F (F α).item.scope t h := by
  induction t with
  | zero => exact ⟨one_split _,part_one _⟩
  | succ t ih =>
    let β : Fin k := ⟨t,lt_trans d α.isLt⟩
    obtain ⟨g,b⟩ := ih (by omega)
    dsimp only
    rw [chain,Trial.subchain]
    by_cases t : (F β).item.hub ∈ (F α).item.scope
    · have c := z.bounded e α β d t
      have w := confined_split c
      exact ⟨w.mul g,by rw [if_pos t,part_mul w g,confined_eq.mp c,b]⟩
    have c := z.omitted e α β d t
    have w : Split (lift (Trial.region e (F α))) (lift (Trial.region e (F α))) (motion e (F β)) :=
      confined_apply c (Or.inr fun _ h => h)
    exact ⟨w.mul g,by rw [if_neg t,part_mul w g,confined_away c (fun _ v x => x v),Matrix.one_mul,b]⟩

theorem current (e : V ≃ Fin m) (α : Fin k) :
    let C := lift (Trial.region e (F α))
    Split C C (chain e F (α.val+1) α.isLt) ∧
      part C (chain e F (α.val+1) α.isLt) = Trial.nested e F α := by
  obtain ⟨g,b⟩ := z.prior e α le_rfl
  have c := z.confined e α
  have w := confined_split c
  exact ⟨w.mul g,by rw [chain,part_mul w g,confined_eq.mp c,b]; rfl⟩

end Track


end
end FastLDMI.Tier.Route
