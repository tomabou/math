import NR15.Root.PhaseFull

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

variable {W₀ : Finset I} {P : Pair F} {y₂ : Answer} {G R k l' : ℕ}

open NR15.Root.Mileage (Scale)
variable {V : Finset I} {N K₀ : ℕ} {H : Finset J}

variable {z r : ℕ}
variable {bill : ℕ}
variable (p₀ : Progress M W U U₀ o a c rank γ id v N R G ε H P z r bill)
include p₀

theorem Progress.next_full (e : Settings N R G ε v H) (post : Record M W V o b rank γ id v y₁)
    (sub : U ⊆ V) (rise : Slots.Weak rank a b) (one : y₁.1 = P.1.1.1+1) (cap : y₁.1 ≤ G) :
    let x₀ := plea R G v P y₁
    ∃ U₁ c', Progress M W V U₁ o b c' rank γ id v N R G ε H (outcome x₀).2.2
      (z+thin H a b) (r+(changes a b).card) (bill+fullCharge N ε x₀) := by
  intro x₀
  have w : Step M W U U₀ o a c rank γ id v P V b y₁ := ⟨p₀.toPeriod,post,sub,rise,one⟩
  have h := carried p₀.cur.trace.rise rise p₀.walk
  rw [← one] at h
  have d : tight R G v (outcome x₀).2.2 := tight_out x₀ p₀.zero
  have j : ∀ K₀, (G^8<R → (changes o b).card*2 + y₁.1*2 ≤ K₀) →
      PaidUp N R G ε (advanceWeight R G (z+thin H a b) (r+(changes a b).card) y₁.1)
        (if resetHere (inputCheck x₀) then 0 else thin H c b) (outcome x₀).2.2
        (bill+fullCharge N ε x₀) K₀ := by
    intro K₀ y
    have f : G^8<R → (changes o a).card*2 + P.1.1.1*2 ≤ K₀ := by
      intro t
      have := card_le_card (changes_mono p₀.cur.trace.rise rise)
      have := y t
      omega
    have g := w.carry_full e.bound e.room e.lim p₀.toSound p₀.snug cap y e.few (p₀.account K₀ f)
    rwa [← add_weight,← one] at g
  by_cases u : resetHere (inputCheck x₀) = true
  · refine ⟨V,b,w.restart u,d,cap,h,?_⟩
    have m : changes b b = ∅ := by ext; simp
    intro K₀ y
    rw [show thin H b b = 0 by rw [thin,m,empty_inter,card_empty]]
    have h₀ := j K₀ y
    rw [ite_eq_left u] at h₀
    exact h₀
  refine ⟨U₀,c,w.stay u,d,cap,h,?_⟩
  intro K₀ y
  have h₀ := j K₀ y
  rw [ite_eq_right u] at h₀
  exact h₀


end NR15.Root.Board.Phase
