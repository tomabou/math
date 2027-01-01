import FastLDMI.Window.Charge.Papers

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree.Match Arms.Dag MM Blocking.Emit Star Scan Polar Polar.Port Arbor
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {t : Finset V} {x y : Store V K} {D E : Data V K}
  {f : V → K} {z : Trace V} {w l : List V}

namespace Clerk.Accurate
variable [DecidableEq K] {q : Clerk (H V) K} {z : Trace (H V)} (i : H V)
    (p : q.Accurate x t κ) (r : Frontier x t z)
include p r

theorem grant (a : z.on i) :
    let g := q.issue z i
    let slot := q.sheets (q.past.hub i)
    g.value.Nodup ∧ g.value.length ≤ 2*(Clerk.side slot+1) ∧
      g.cost ≤ Clerk.charge κ slot ∧ Award x t z i g.value.toFinset := by
  have fixed : q.past.hub (q.past.hub i) = q.past.hub i := by
    rw [p.past.hub]; exact r.opens.proper.fix _
  have e := p.file _ fixed
  unfold Clerk.issue
  dsimp only
  generalize k : q.past.hub i = m at e ⊢
  generalize file : q.sheets m = s at e ⊢
  cases e with
  | same n =>
    have g : i ≠ z.target i := fun y => r.ordered.passive _ a (y ▸ a)
    have y : sealedHere x ((display x t).hub i) := by rw [← p.past.hub,k];exact n
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
    exact ⟨by simp [g],le_rfl,le_rfl,Award.stay y⟩
  | @burst h y f u w l m b major all clear =>
    rw [p.past.hub] at k
    obtain rfl := r.arrival.secondary r.ordered r.covers m b k a
    have z₀ : ∀ j, j ∈ w.toFinset ∪ l.toFinset ↔ (display x t).hub j = inl h :=
      fun j => by rw [← List.toFinset_append,List.mem_toFinset]; exact all _
    rw [p.value]
    have v := r.arrival.trial m b r.ordered a
    obtain ⟨d,y,k⟩ := v
    obtain ⟨g₁,g₂,g₃,n,u₁,u₂,u₃⟩ := seek_ok (z := z) (f := drift x) (i := inl h)
      p.now p.past r.opens.lifted.alt clear major ⟨d,fun _ x => (z₀ _).mpr (y _ x),k⟩
    refine ⟨g₁,g₂,Nat.add_le_add_right g₃ _,?_⟩
    rw [u₃]
    exact Award.openAt m b (fun i g => (z₀ i).mp (u₁ g)) u₂

end Clerk.Accurate

end
end FastLDMI.Gliding
