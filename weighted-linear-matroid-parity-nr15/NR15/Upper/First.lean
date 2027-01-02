import NR15.Upper.Divide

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

open Line
namespace Pass
open Back (Film idOf ink key anchor active Carries ClearFilm Warm Settings Index Ready Shape reserve)
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Front.Job F)}
  {tariff : Rate (Back.State F X)}
variable {s₂ s₃ s₄ : Front.State F X} {result : Measure.Answer F}
  {ρ₀ : Rate (Front.State F X)} {m₀ m₁ : Msg F} {G₀ G₁ G₂ G₃ : Finset ℕ}
  {stack stack₁ stack₂ : Back.Context F} {u₃ : Y}
variable {via : CacheChan F Z} {z₀ z₁ z₂ : Z × Hub F}
  {mask₀ mask₁ : Caps → Prop} {seat : ℕ → Z × Hub F}
open Front (Book Fit Chief Query Step Sync Advance Order Tree Group Process Sent InClass
  minId upper lower standing childJobs trial jobs give refund ask proc connect repeatJob finish
  endCall nextCall labor allowance advanceSkip)
open Measure (row reverse trim secondVal)

variable {feed : Feed F X Z} {r₂ r₃ : Reply F}
  {fr : Back.Frame F} {b₀ b₁ b₂ : List (Back.Job F)}
  {e₀ e₁ e₂ : Back.State F X} {z₃ z₄ : StageB F X Z × Hub F}
variable {frames frames₁ frames₂ : List (Back.Frame F)}
  {l₃ l₄ : List (Front.Job F)}
variable {act₁ act₂ : Action F} {f₃ f₄ f₅ : Film F} {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ : ℕ}
open Measure (coeff split cut child left)
open Back (fed)
variable {fr₀ fr₁ : Back.Frame F}

variable {lim₀ lim₁ : ℕ} {st₀ : Back.Context F}
open Front (Direct Turn Protect remember)

open Issued (turned forward)

namespace Begun
variable (e : Begun J g box ρ₀ feed w₀ (pack frames) G₀ G₁ s₀ i j a ref₀ k root L result f₀ l₀ k₀)
include e

theorem gainTurn (u : Turn g s₀ i j a ref₀ k result)
    (v : FoundAt J g box (w₀.change r₀) G₁ s₀ (row result) j q n)
    (p : Best R (Pair V A a (g.val j)) P) :
    Gain J g box w₀ G₀ s₀ i j a k q (k₀+2+n) := by
  refine ⟨v.next,?_⟩
  intro o T z l w d _ t z' l' s y b
  have q' := v.next.trans w
  have j' := warm_won e.mat e.sync e.query.little q' d b y p
  have a₁ := e.expenseAt o z (.inl j')
  have a₂ := stake_turn e.step e.mat u.rev (.refl w₀.row) u.order u.mem
  have low := (z'.cap _).index u.cut.1.row u.cut.1.left
  have a₃ := u.order.small low t
  have l₁ : D₀.cut ≤ row result := e.mat.lo ▸ u.cut.2
  have b₁ : M.prize T (row result) (g.val (row result)) (g.val j) := by
    rw [pivotValue u.mem]
    intro P
    exact Award.pivot (e.toIssued.trimPrize v.next b) M.dag M.heads u.cut.1
      ((s.cap _).index u.cut.1.row u.cut.1.left).le
  obtain ⟨a',b'⟩ := pivotShort u.order u.little le_rfl (short_drop u.cut.1)
  have pay := v.paid o T z _ w (d.output r₀) a₃ l₁ a' b' b₁
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at pay
  rw [add_mul,add_mul];omega

theorem gainRight (u : Direct g s₀ i j a ref₀ k result)
    (v : AgainGain J g box (w₀.change r₀) G₁ s₀ i (row result)
      (secondVal result a (g.val j)) (left result) q n)
    (p : Best R (Pair V A a (g.val j)) P)
    (x : active w₀.row i = false) (y : active w₀.row j = false) :
    Gain J g box w₀ G₀ s₀ i j a k q (openTime J i result k₀+n) := by
  refine ⟨v.next,?_⟩
  intro o T z l w d c t _ l' s b pr
  have q' := v.next.trans w
  have j' := warm_won e.mat e.sync e.query.little q' d pr b p
  have a₁ := e.expenseAt o z (.inl j')
  have r : Order g s₀ (row result) j :=
    u.order (s₁:=s₀) (fun _ _ _ => .refl u.fit _)
  have a₂ := stake_drop e.step e.mat x y (.refl w₀.row) r u.little u.mem
  have a₃ := funds_step (J:=J) (.refl u.fit i) t.le u.little j' t (.inl le_rfl)
  have b₁ : M.prize T (row result) (secondVal result a (g.val j)) (A (row result)) :=
    Award.swap (Award.pivot (e.toIssued.rightPrize v.next pr) M.dag M.heads u.cut.1
      (b.index u.cut.1.row u.cut.1.left).le)
  have l₁ : D₀.cut ≤ row result := e.mat.lo ▸ u.cut.2
  have pay := v.paid o T j (row result) w (d.output r₀) c u.lt_j
    ((short_drop u.cut.1).up u.lt_j.le) l₁ (short_drop u.cut.1) le_rfl b₁
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at pay
  have a₄ : surplus J j ≤ score J j := by unfold surplus score;omega
  dsimp only [purseAt] at pay a₁ ⊢
  simp only [openTime,add_mul,one_mul];omega
end Begun

end Pass
end NR15.WP
