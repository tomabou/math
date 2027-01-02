import NR15.WP.Retire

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
def advanceSkip (d : ℕ) (m : Msg F) : ℕ :=
  if op m = 9 then d+1 else if op m = 11 then d-1 else d

/-- Once a replacement succeeded in certifying failure, the rest
of this branch has no observable effect on later layers. -/
structure Mask (c : Channel F Z) (y : ℕ → Z × Hub F) : Prop where
  laws : c.Laws
  pass : ∀ d m, real m = true → c (y (d+1)) [m] (y (advanceSkip (d+1) m)) 0

variable {y₀ : ℕ → Z × Hub F}

def Satisfies (g : Book R V A sens) (t : Rate (State F X))
    (c : Channel F Z) (y : ℕ → Z × Hub F) (a : State F X) (l : List (Job F))
    (d : ℕ) (b : State F X) (r : List (Job F)) (e w : ℕ) :=
  ∃ k, Process sens t c a l (y d) b r (y e) k ∧ k * g.amt ≤ w

namespace Satisfies

theorem more (v : Satisfies g bound chan y₀ s₀ l₀ i s₁ l₁ j m) (h : m ≤ n) :
    Satisfies g bound chan y₀ s₀ l₀ i s₁ l₁ j n :=
  let ⟨k,t,u⟩ := v; ⟨k,t,u.trans h⟩

theorem chain (v : Satisfies g bound chan y₀ s₀ l₀ i s₁ l₁ j m)
    (w : Satisfies g bound chan y₀ s₁ l₁ j s₂ l₂ k n)
    (h : Mask chan y₀) : Satisfies g bound chan y₀ s₀ l₀ i s₂ l₂ k (m+n) := by
  obtain ⟨p,a,b⟩ := v
  obtain ⟨q,c,d⟩ := w
  exact ⟨_,Runs.chain a c h.laws,by rw [add_mul];exact Nat.add_le_add b d⟩

theorem tick (v : Process sens bound chan s₀ l₀ (y₀ i) s₁ l₁ (y₀ j) 1) :
    Satisfies g bound chan y₀ s₀ l₀ i s₁ l₁ j g.amt :=
  ⟨_,v,le_of_eq (one_mul _)⟩
end Satisfies

theorem Mask.idle (h : Mask chan y₀) (m : Msg F) (a : op m ≠ 9) (b : op m ≠ 11) :
    Sent chan (y₀ (k+1)) m (y₀ (k+1)) 0 := by
  rw [Sent]
  split
  next v => simpa only [advanceSkip,ite_eq_right a,ite_eq_right b] using h.pass k m v
  exact ⟨rfl,rfl⟩

theorem Mask.warm (h : Mask chan y₀) :
    Sent chan (y₀ (k+1)) (warm s₀ i) (y₀ (k+1)) 0 := by
  unfold Front.warm; split_ifs <;> exact h.idle _ (by simp [op,announce,emptyInfo,blank]) (by simp [op,announce,emptyInfo,blank])

theorem Mask.notice (h : Mask chan y₀) :
    Sent chan (y₀ (k+1)) (notice s₀ i result) (y₀ (k+1)) 0 := by
  unfold Front.notice;split
  · exact Sent.blank _ _
  exact h.warm

theorem Mask.jump (h : Mask chan y₀) (v : real m₀ = true) :
    Satisfies g bound chan y₀ s₀ (post m₀ :: l₀) (k+1) s₀ l₀
      (advanceSkip (k+1) m₀) g.amt :=
  .tick (post_send v (h.pass k m₀ v))

theorem Mask.endCall (h : Mask chan y₀) :
    Satisfies g bound chan y₀ s₀ (post (endCall F) :: l₀) (k+1) s₀ l₀ k g.amt :=
  h.jump (m₀:=Front.endCall F) (k:=k) rfl

theorem Mask.next (h : Mask chan y₀) :
    Satisfies g bound chan y₀ s₀ (post (nextCall F) :: l₀) (k+1) s₀ l₀ (k+1) g.amt :=
  h.jump (m₀:=nextCall F) rfl

theorem Mask.refund (h : Mask chan y₀) :
    Satisfies g bound chan y₀ s₀ (refund F :: l₀) (k+1) s₀ l₀ (k+1) g.amt :=
  h.jump (m₀:=WP.pop F) rfl

theorem Mask.give (h : Mask chan y₀) :
    Satisfies g bound chan y₀ s₀ (give s₀ i :: l₀) (k+1) s₀ l₀ (k+1) g.amt :=
  h.jump (m₀:=WP.push (remember s₀ i)) rfl

end Front
end NR15.WP
