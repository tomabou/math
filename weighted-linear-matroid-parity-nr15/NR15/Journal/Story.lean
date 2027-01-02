import NR15.Journal.Notes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Journal

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}

variable {G : Matrix (Fin n) (Fin n) F} {z₀ z₁ : Glass F} {price : Mem ℤ}
  {A : Grid F} {Y : ℕ → Fin n → F}

open NR53.Front NR53.Phys NR15.Volume
variable {z z' z'' : Cabinet F} {m₀ m₁ m₂ : Mem ℕ}
 {ι : Type*} {T : ι → ℝ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}


structure Story (χ : Fin n → Bool) (z z' : Cabinet F) (m₀ : Mem ℕ)
    (L : List (Stroke F n)) (G : Matrix (Fin n) (Fin n) F) (t : ℕ) : Prop where
  axis : Course χ (deck n z) (deck n z') L (leafPrice n z) (leafPrice n z')
  travel : Journey (deck n z) (deck n z') L G
  stored : Stores (deck n z') L m₀
  before : Firm (deck n z) χ
  after : Firm (deck n z') χ
  size : L.length ≤ t

namespace Story

theorem start (x₀ : Firm (deck n z) χ) :
    Story χ z z (levels n z) [] 1 0 :=
  ⟨.nil x₀.toAligned,⟨.nil x₀.toAligned,fun _ _ _ _ => rfl⟩,
    Stored_start n z,x₀,x₀,le_rfl⟩

theorem merge (e : Story χ z z' m₀ L₁ G₁ t) (v : Story χ z' z'' m₁ L₂ G₂ d) :
    Story χ z z'' (meet n m₀ m₁) (L₁++L₂) (G₂*G₁) (t+d) :=
  ⟨e.axis.chain v.axis,e.travel.then_ v.travel,
    Stores.merge e.travel.trail v.travel.trail e.stored v.stored,e.before,v.after,
    by rw [List.length_append];exact Nat.add_le_add e.size v.size⟩

theorem span (e : Story χ z z' m₀ L G t)
    (g₀ : mass p (live (future (deck n z') L)) ≤ 2*p.2.2) :
    Volume.Span p (deck n z) (deck n z') χ (leafPrice n z') L G
      (showGlass n z m₀) (showGlass n z' m₀) (leaves n z') t :=
  ⟨e.travel,e.before,e.after,e.stored.first,e.stored.last,leaf_at e.after.sums,
    by rw [eq_future e.axis.trail]; exact e.axis.bright,e.size,g₀⟩

end Story


end NR15.Journal
