import NR15.Root.Sheets

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

def lead (x : Sheet F) := leaders x.named x.link
def potential (x : Sheet F) := x.lead.card + x.live.card
def black (x : Sheet F) (i : ℕ) := (x.ink i).toNat
def charged (x : Sheet F) (e : Tag F) := if e.2.2 = 0 then 0 else x.black e.1
def account (x : Sheet F) :=
  2 * ∑ i ∈ x.lead, x.black i + (∑ i ∈ x.named, if (x.expression i).2.2 = 0 then 0 else x.black i)
def lights (x : Sheet F) (L : Log F) := (L.map (fun e => x.charged e.1)).sum

def Refer (N : Finset ℕ) (e : Tag F) := e.1 ∈ N ∧ e.2.1 ∈ N
def Known (N : Finset ℕ) (L : Log F) :=
  ∀ e ∈ L, Refer N e.1 ∨ e.1.2.2 = 0

/-- The zero source-one assignment validates the entire hypothetical failure
trace, including a name introduced strictly inside another comparison. -/
structure Change (X : Finset ℕ) (x y : Sheet F) : Prop where
  ext : Extends x y
  page : Paper X y

structure Effect (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :
    Prop extends Change X x y where
  line : ∀ (R V Y N : Finset ℕ) (A : Columns F), y.named ⊆ N → y.Fits A →
    Registry R V X Y N A x.link → Y = keep x.live A →
    Verdict R V X Y N A i j y.live y.link L

theorem Effect.swap (p : Effect X x i j y L) : Effect X x j i y L :=
  ⟨p.toChange,fun _ _ _ _ _ m t e b => (p.line _ _ _ _ _ m t e b).swap⟩

theorem Effect.endAt (p : Effect X x i j y L) (a : Good X x) :
    Good X y ∧ y.link i = y.link j := by
  have g := p.line _ _ _ _ _ (Subset.refl _) p.page.zero
    (a.extended p.page p.ext) (p.page.keep _).symm
  obtain ⟨_,v,q⟩ := g.lost (p.page.allLost L)
  exact ⟨⟨p.page,v⟩,q⟩

theorem Effect.result (p : Effect X x i j y L) (a : Good X x) : Good X y :=
  (p.endAt a).1

theorem Effect.same (a : Good X x) (h : x.link i = x.link j) : Effect X x i j x [] :=
  ⟨⟨.refl _,a.1⟩,fun _ _ _ _ _ _ _ t q => t.identical q h⟩

theorem Change.trans (a : Change X x y) (b : Change X y z) : Change X x z :=
  ⟨a.ext.trans b.ext,b.page⟩

structure Call (X : Finset ℕ) (x : Sheet F) (i j n : ℕ) (y : Sheet F) (L : Log F) :
    Prop extends Effect X x i j y L where
  stop : Fixes x.named x.link y.link (x.link i) (x.link j) n
  budget : y.potential + L.length ≤ x.potential
  labels : y.lead.card + (y.free - x.free) + 1 ≤ x.lead.card
  paid : y.account + y.lights L + x.black (max (x.link i) (x.link j)) ≤ x.account
  declared : Known y.named L

end Sheet
end Symbol
end NR15.Root.Flag
