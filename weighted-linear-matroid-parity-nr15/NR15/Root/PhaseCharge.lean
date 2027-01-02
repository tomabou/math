import NR15.Root.PhaseInvoice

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

variable {z z' ℓ ℓ' r r' : ℕ}

theorem joined (p : Slots.Weak rank o a) (q : Slots.Weak rank a b) :
    changes o a ∪ Slots.used rank a b = changes o b := by
  ext i
  rw [mem_union,mem_changes,q.changed,mem_changes]
  have h := p.mono i
  have u := q.mono i
  constructor
  · rintro (s|s)
    · have r := (p i).resolve_left s.symm
      exact fun d => (r.trans_le u).ne (congrArg _ d)
    have r := (q i).resolve_left s.symm
    exact fun d => (h.trans_lt r).ne (congrArg _ d)
  intro t
  exact or_iff_not_imp_left.mpr fun w => (by rw [← not_ne_iff.mp w]; exact t)

theorem carried (p : Slots.Weak rank o a) (q : Slots.Weak rank a b)
    (u : Slots.Walk rank H o a ℓ (changes o a) z r) :
    Slots.Walk rank H o b (ℓ+1) (changes o b) (z+thin H a b) (r+(changes a b).card) := by
  have t := u.next q
  rw [joined p q,show Slots.used rank a b = changes a b by ext; rw [q.changed,mem_changes]] at t
  exact t

def advanceWeight (R G z r ℓ : ℕ) := Mileage.count R G (r*2 + ℓ*2) z

theorem add_weight :
    advanceWeight R G (z+thin H a b) (r+(changes a b).card) (ℓ+1) =
      advanceWeight R G z r ℓ + increment R G H a b := by
  simp only [advanceWeight,Mileage.count,increment]
  split_ifs <;> omega

theorem walk_bound (w : Slots.Walk rank H o a ℓ (changes o a) z r)
    (l : ℓ ≤ G) (s : G^5 < R) (h : R ≤ G^8 → rankBase R H)
    (y : 4096 ≤ R) (e : G^8 < R → (changes o a).card*2 + ℓ*2 ≤ K₀)
    (v : G^8 < R → K₀^6 ≤ R^3*G^8)
    (g : 0 < G) (k : z ≤ R) :
    r ≤ 2*R := by
  by_cases p : G^8 < R
  · have q := Mileage.short_limit p (v p) g
    have b : ℓ * (changes o a).card ≤ G^2 * K₀ :=
      Nat.mul_le_mul (l.trans (Nat.le_self_pow (by decide) _)) (by have := e p; omega)
    exact w.total.trans (b.trans (q.trans (by omega)))
  have j := w.volume
  have q := h (not_lt.mp p)
  have u := Slots.limit_mid y s.le
  have m := mul_le_mul u q (by unfold rankBase at q; positivity) (by positivity)
  rw [Real.mul_self_sqrt (by positivity)] at m
  have b : G * (univ \ H).card ≤ R := by
    exact_mod_cast (show (G:ℝ) * (univ \ H).card ≤ R by
      linarith only [m,show 0 ≤ (G:ℝ)*(univ \ H).card by positivity])
  have d := Nat.mul_le_mul_right (univ \ H).card l
  omega

end NR15.Root.Board.Phase
