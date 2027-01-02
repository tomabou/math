import NR15.Leaflet.Path

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Leaflet

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}

set_option maxHeartbeats 800000 in
theorem through (f₀ : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e)
    (b₀ : Replace.Packet F) (x y : Fin n) :
    entire (walk e z b₀).1 x y = entire b₀ x y +
      if a x ∈ S then (time (⟨a,h⟩ : Deck F n) x y : ℤ) else 0 := by
  induction e generalizing z a p h S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f₀.quiet t)]
      split
      next r => simp [time,Ridge.high,t x r]
      rw [add_zero]
    obtain ⟨b,i,v,t₀,h₀⟩ := f₀.choose t
    have r := less i f₀.size ((f₀.head i v).trans h₀.symm)
      (by rw [(f₀.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t w _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have m : AtHead z a p h S j d t := ⟨f₀,v,w,h₀,l₀,r₀,c⟩
      have f₁ := ih (m.inner a₀) j₀ (fun _ u => t₃.previous c a₀ l₀ r₀ u) (by omega) b₀
      have f₂ := ih m.rest (fun _ h => g _ h.1) (fun _ h => q _ h.1) (by omega)
        (Collect.push z (walk e (kids z) b₀).1)
      have e₁ : d.pin x ∈ centers d.pin (part a j) ↔ a x = j :=
        ⟨fun h => a₀.subset _ h rfl,a₀.child _⟩
      rw [step b]
      dsimp only
      rw [f₂,by_push,f₁]
      simp only [e₁,m.mask]
      rw [m.chosen,m.length]
      by_cases p₀ : a x = j
      · have u : Node a j d s h (T j) := ⟨c,a₀,j₀,fun i h => (t₃ i h).1⟩
        have d₀ := time_node u p₀ y
        rw [l₀ _ p₀] at d₀
        rw [d₀]
        change j ∈ S at v
        by_cases b₀ : a y = j <;>
          simp [Balance.flag,part,p₀,b₀,v,child,add_assoc]
      simp [p₀]

end NR15.Leaflet
