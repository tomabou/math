import NR15.Tower.Append

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tower

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR15.Ridge NR15.Crown
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x : Fin n} {a b : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {κ : Archive F (Fin n)} {f : ℕ → ℕ}



set_option maxHeartbeats 700000 in
theorem tracks (f₀ : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (q : ∀ j ∈ S, Past h π p j (part a j))
    (v₀ : ∀ i, a i ∈ S → Pile.Sums i.val (h i)) (u : Roll.depth z < e) :
    Tracks a h π (a ⁻¹' S) b₀ (walk e z b₀).1 := by
  induction e generalizing z a p h S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f₀.quiet t)]
      exact ⟨Prefix.refl _,fun _ _ => Marked.empty t⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f₀.choose t
    have y := less i f₀.size ((f₀.head i v).trans h₀.symm)
      (by rw [(f₀.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have m : AtHead z a p h S j d t := ⟨f₀,v,x,h₀,l₀,r₀,c⟩
      have b' : ∀ i ∈ part a j, Pile.Sums i.val (h i) := fun _ y => v₀ _ (m.here y)
      have y' (i) (l : d.pin i ∈ centers d.pin (part a j)) : Pile.Sums i.val (d.old i) := by
        have o := a₀.subset _ l (show i ∈ d.cell (d.pin i) from rfl)
        have k := c.from_old _ o
        exact (b' i o).pop.same ⟨k.len.symm,k.height.symm,fun _ g => (k.cells _
          (by rwa [k.height])).symm⟩
      have m₁ := ih (b₀:=b₀) (m.inner a₀) j₀
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) y' (by omega)
      rw [cells a₀] at m₁
      have m₂ := ih (b₀:=Collect.push z (walk e (kids z) b₀).1) m.rest
        (fun _ h => g _ h.1) (fun _ h => q _ h.1) (fun i l => v₀ i l.1) (by omega)
      rw [Collect.step b]
      exact attach m t₃ b' ⟨c,a₀,j₀,fun i l => (t₃ i l).1⟩ m₁ m₂


end NR15.Tower
