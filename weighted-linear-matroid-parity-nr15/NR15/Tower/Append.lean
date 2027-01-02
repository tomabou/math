import NR15.Tower.Rise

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



theorem mark (m₀ : AtHead z a p h S j d t) (v : Past h π p j (part a j))
    (q : ∀ i ∈ part a j, Pile.Sums i.val (h i))
    (g : Prefix (Collect.push z b₀) b₁) (i : Fin n) (y : a i = j) :
    Label (Branched.orderTag n b₁) ⟨a,h⟩ π i 0 b₀.1 := by
  have m := m₀.entry (π:=π) (s:=π) (A₀:=LinearEquiv.refl F _) g
  have e := m₀.fixed
  refine ⟨fun x => ?_,?_,?_⟩
  · rw [first y];exact m.area x
  · change _ = ((h i).1:ℤ)
    rw [m₀.len _ y];exact m.time
  rw [zero_tip]
  change _ = base (⟨a,h⟩ : Deck F n) π 0 (a i)
  rw [y,base0 (q j e) (m₀.points.exists_at _ e) (v j e).2,m₀.len _ e,m₀.stretch _ e]
  simpa only [Height.beginAt,Wedge.stretch,ite_true,add_sub_cancel_right] using m.base

def Tracks (a : Fin n → Fin n) (h : Fin n → Pile F) (π : Fin n → ℤ) (L : Set (Fin n))
    (b₀ b₁ : Replace.Packet F) :=
  Prefix b₀ b₁ ∧ ∀ b₂, Prefix b₁ b₂ →
    Marked (Branched.orderTag n b₂) ⟨a,h⟩ π L b₀.1 b₁.1

theorem attach (m₀ : AtHead z a p h S j d t) (v : Past h π p j (part a j))
    (q : ∀ i ∈ part a j, Pile.Sums i.val (h i)) (y : Node a j d s h P)
    (g : Tracks d.pin d.old π (part a j) b₀ b₁)
    (b : Tracks a h π (a ⁻¹' (S \ {j})) (Collect.push z b₁) b₂) :
    Tracks a h π (a ⁻¹' S) b₀ b₂ := by
  refine ⟨g.1.trans ((Prefix.append z b₁).trans b.1),?_⟩
  intro w m
  obtain ⟨u,v'⟩ := parts a m₀.mem
  rw [u]
  have z₀ := b.1.trans m
  exact (y.next m₀.fixed (g.2 w ((Prefix.append z b₁).trans z₀))
    (mark m₀ v q z₀)).merge (b.2 w m) v'


end NR15.Tower
