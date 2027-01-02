import NR15.WP.Skip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

variable {g : Book R V A sens} {u₀ u₁ u₂ : ℕ}
open Measure (row reverse trim secondVal)
variable {y₀ : ℕ → Z × Hub F}
def labor (g : Book R V A sens) (k : ℕ) (r : Measure.Answer F) :=
  (due k r / g.amt + 1)*g.amt + g.amt

/-- Uniform bound for A and the constant-time bookkeeping at B. -/
def allowance (g : Book R V A sens) (s : State F X) (i k : ℕ) (t : State F X) :=
  64 * used g s t + 8 * coin g i + k

def Muted (g : Book R V A sens) (b : Rate (State F X)) (c : Channel F Z)
    (y : ℕ → Z × Hub F) (s : State F X) (i j : ℕ) (v : Ref F) (k : ℕ)
    (t : State F X) :=
  ∀ (d : ℕ) (l : List (Job F)),
    Satisfies g b c y s (proc i j v k :: l) (d+1) t l (d+1) (allowance g s i k t)

def Quiet (g : Book R V A sens) (b : Rate (State F X)) (c : Channel F Z)
    (y : ℕ → Z × Hub F) (s : State F X) (i j : ℕ) (v : Ref F) (k : ℕ)
    (t : State F X) :=
  ∀ (d : ℕ) (l : List (Job F)), ∃ u,
    Satisfies g b c y s (childJobs i j v (trial sens s i j v k) l) (d+1) t l d u ∧
    labor g k (trial sens s i j v k) + u ≤ allowance g s i k t

theorem Quiet.mute (e : Quiet g bound chan y₀ s₀ i j ref₀ k s₁)
    (h : Mask chan y₀) (q : Query g s₀ i j a ref₀ k) :
    Muted g bound chan y₀ s₀ i j ref₀ k s₁ := by
  intro d l
  let r := trial sens s₀ i j ref₀ k
  obtain ⟨u,t,w⟩ := e (d+1) l
  have b : Satisfies g bound chan y₀ s₀ (proc i j ref₀ k :: l) (d+1)
      s₀ (post (branch s₀ i j r) :: childJobs i j ref₀ r l) (d+1)
      ((due k r / g.amt + 1)*g.amt) := by
    exact ⟨_,branch_step h.laws rfl q.step.limit h.notice,by rw [q.fit.rate]⟩
  have z := h.jump (s₀:=s₀) (g:=g) (bound:=bound) (m₀:=branch s₀ i j r)
    (k:=d) (l₀:=childJobs i j ref₀ r l) rfl
  exact (((b.chain z h).chain t h)).more w

theorem Muted.borrow (e : Muted g bound chan y₀ s₀ i (minId s₀ j) ref₀ k s₁)
    (h : Mask chan y₀) (d : ℕ) (l : List (Job F)) :
    Satisfies g bound chan y₀ s₀ (repeatJob i j ref₀ k :: l) (d+1) s₁ l (d+1)
      (g.amt + allowance g s₀ i k s₁ + g.amt) := by
  have z := h.pass d (WP.push (remember s₀ j)) rfl
  have v : Satisfies g bound chan y₀ s₀ (repeatJob i j ref₀ k :: l) (d+1) s₀
      (proc i (minId s₀ j) ref₀ k :: refund F :: l) (d+1) g.amt :=
    .tick (pivot_step z)
  exact (v.chain (e d _) h).chain h.refund h

theorem Muted.ask (ord : Order g s₀ i j)
    (e : Muted g bound chan y₀ s₀ (upper s₀ i j) (lower s₀ i j)
      (g.target (upper s₀ i j)) (g.weight (upper s₀ i j)) s₁)
    (h : Mask chan y₀) (d : ℕ) (l : List (Job F)) :
    Satisfies g bound chan y₀ s₀ (ask F i j :: l) (d+1) (finish s₀ s₁ i j) l (d+1)
      (allowance g s₀ (upper s₀ i j) (g.weight (upper s₀ i j)) s₁ + 6*g.amt) := by
  have v : Satisfies g bound chan y₀ s₀ (Front.ask F i j :: l) (d+1) s₀
      (jobs s₀ i j (upper s₀ i j) (lower s₀ i j) l) (d+1) g.amt :=
    .tick (test_step h.laws ord.sep h.warm)
  rw [jobs,ord.fit.target,ord.fit.weight] at v
  have r := ((v.chain h.give h).chain h.give h).chain (e d _) h
  have z : Satisfies g bound chan y₀ s₁ (connect F (upper s₀ i j) (lower s₀ i j) ::
      refund F :: refund F :: l) (d+1) (finish s₀ s₁ i j) (refund F :: refund F :: l)
      (d+1) g.amt := .tick (weld_step (h.pass d _ rfl))
  exact ((((r.chain z h).chain h.refund h).chain h.refund h)).more (by omega)

end Front
end NR15.WP
