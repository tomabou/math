import NR15.Root.HighMass
import NR15.Root.HighThrough

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


open NR15.Ridge
variable {p₀ : Mouth.Scale} {M : ℕ} {b : Mem ℕ} {ord : Prop}
    {keep : Fin v → Prop}

/-- All heights and load penalties are measured at the old scale until the
normalization, which can only lower the penalties. -/
structure Effect (z y : Depot F) (n : ℕ) (L : Prices r e) (S : Selection r)
    (p₀ : Mouth.Scale) (ord : Prop) : Prop where
  correct : Local L S y
  stay : ∀ (φ : Set (Fin n) → ℕ) Q,
    (∀ C, ord ∨ Mouth.mass p₀ C ≤ p₀.2.2 → φ C ≤ Q) → (¬ord → Q = 0) →
    ∀ i, Meter.value φ (deck n (start y 0)) i ≤ Meter.value φ (deck n (start z 0)) i + 2*Q

variable [Nonempty (↥S)] {t : Fin n → Fin v}

theorem advance (c : Chart A w B S L z R P f m g)
    (sel : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
    (depth : ∀ i, TrueDepth (piles n (start z 0) i))
    (l : Respects d (start z 0)) (loc : Covers d L S z.1.2)
    (tr : Lines.Traced d R (evalAt n z.1.1.2) a s)
    (p : Signal d (tip m g) (site G S) (grant u) (Lines.score s) t)
    (fit : G.Fits L) (ok : G.Legal L u) (h : ∀ k, u k ≤ M)
    (t₀ : 2*(p₀.1.1+2*p₀.1.2) ≤ p₀.2.2)
    (ord₀ : ord → M = 1)
    (light : ¬ord → ∀ k, keep k → volumes p₀ s t k ≤ p₀.2.2)
    (inc : ∀ i ∈ S, filter u keep (G.site i) + b i.val = M)
    (v₀ : Branched.Ready A w B S (Ordinary.shift (G.move L (filter u keep)) M)
      (increase z r live b))
    (yes : Feasible A w (G.move L (filter u keep)) B S) :
    Effect z (moved (increase z r live b) M) n (G.move L (filter u keep)) S p₀ ord := by
  have h₁ := (spaced c loc fit ok).barrier
  have h₂ := spaced c loc fit (partial_legal ok keep)
  have e := dim h₂ p h₁ tr h
  have price (i : ↥S) : (shaded h₂ p h₁).level (tip m g i) + 2*b i.val.val = 2*M := by
    rw [at_tip];have := inc _ i.property;omega
  have ray := lit c sel e price
  let z' := increase z r live b
  have len : z'.1.1.1.1.1 = n := c.length
  have sz : Window.axes (moved z' M) = n := by
    obtain ⟨n',_,_,_,_,_,_,_,_,_,_,q⟩ := v₀
    exact (congrArg Prod.fst (Front.walk (q.stacked M)).finished.2.2).trans len
  constructor
  · exact (local_rewrite sz).mpr ⟨_,ray.far len v₀ yes,passed (z:=z) c h₂⟩
  intro φ Q uφ zero i
  have mid : (e.boost f).Limited φ Q := by
    intro j a C sub
    apply uφ
    by_cases x : ord
    · exact Or.inl x
    right
    apply (Mouth.monotone sub).trans
    apply restricted c e t₀ _ j a
    intro k pos
    change 0 < cap t keep (Lines.score s) k at pos
    have y : keep (t k) := by unfold cap at pos;split at pos <;> grind
    apply le_trans _ (light x _ y)
    apply Mouth.monotone
    rintro m ⟨d,g⟩
    change 0 < cap t keep (Lines.score s) m at d
    refine ⟨?_,g⟩
    unfold cap at d
    split at d <;> omega
  have cost := ray.cost len v₀ depth mid i
  have a' : 2*M * Q = 2*Q := by
    by_cases x : ord
    · simp [ord₀ x]
    simp [zero x]
  rw [a'] at cost
  exact cost

end Glow
end NR15.Root.High
