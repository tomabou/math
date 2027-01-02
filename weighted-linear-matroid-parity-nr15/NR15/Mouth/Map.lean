import NR15.Mouth.Sight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}


abbrev Box := (ℕ × ℕ) × ℕ × ℕ

def chart (s : Guide F) (f : Mem ℤ) (A : Grid F) (b : Box) : Shear.Chart F :=
  let t := b.2.1
  let u := b.1.1
  (b,(tab 0 t (fun k => point s u (slot t k)),
      rectangle u t (fun i k => change s i (slot t k))),
    ((fun _ => 0),tab (0,0) t (fun k => band s f (slot t k))),A)

theorem Sight.marks (w : Sight p a χ g t h s) (k : ∀ i : Fin n, f i.val = π i)
    (l : 0 < u) (r₀ : FitsRows χ u) (e : Bright a π χ g) (A : Grid F) (b H : ℕ) :
    Marks p a g χ π h (chart s f A ((u,b),t,H)) := by
  refine ⟨w.scope,r₀,w.chief,e,?_,?_,?_,?_⟩
  · intro j m
    change j < t at m
    simp only [Shear.tip,chart,tab_in _ _ m,Shear.size,point]
    split <;> assumption
  · intro j m i a b
    change j < t at m
    simp only [Shear.tip,chart,tab_in _ _ m]
    exact w.jump a b
  · intro j m i a
    change j < t at m
    change i.val < u at a
    simp only [Shear.coef,chart,rectangle_in _ a m]
    exact w.sign i _
  intro j m q
  change j < t at m
  simp only [Shear.bands,chart,tab_in _ _ m]
  exact w.interval k _ q


end NR15.Mouth
