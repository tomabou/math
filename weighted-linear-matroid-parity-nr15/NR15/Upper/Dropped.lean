import NR15.Upper.Closed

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


abbrev PairTree (g : Book R V A sens) (s : Front.State F X) (i j : ℕ) (t : Front.State F X) :=
  Front.Tree g s (upper s i j) (lower s i j) (g.val (upper s i j))
    (g.target (upper s i j)) (g.weight (upper s i j)) t

abbrev PairStrategy (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z) (s : Front.State F X) (i j : ℕ)
    (t : Front.State F X) :=
  Strategy J g box ρ feed s (upper s i j) (lower s i j) (g.val (upper s i j))
    (g.target (upper s i j)) (g.weight (upper s i j)) t

abbrev PairLoss (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X) (i j : ℕ)
    (t : Point M Y) (H : Finset ℕ) (v : Front.State F X)
    (root : ℕ) (L : List (Action F)) (n : ℕ) :=
  Loss J g box w G s (upper s i j) (lower s i j) (g.val (upper s i j))
    (g.weight (upper s i j)) t H v root (rememberTwo L s i j) n

namespace Call
variable (e : Call J g box ρ₀ feed w₀ stack G₀ s₀ i j root L l₀ r₀ G₁ k₀)
include e

theorem drop (m : Match J g) (tree : PairTree g s₀ i j s₁)
    (v : PairLoss J g box (w₀.change r₀) G₁ s₀ i j w₁ G₂ s₁ root L n)
    (c : Closed J g box w₁ w₂ s₀ i j root L) :
    Dropped J g box w₀ G₀ s₀ i j w₂ G₂ (finish s₀ s₁ i j) root L (k₀+n+3) := by
  have h := e.order
  have f := v.sync tree e.enter.sync
  have sh := c.shift v.shift.before h f.fit
  have w := e.sync.later sh.next
  have t := tied w h c.tied
  have sy := (f.later c.history.next).merge h.top.mem h.bot.mem c.tied
  have a := tree.advance
  have b := Advance.link a.finish h.top.mem h.bot.mem (Nat.lt_succ_self _) (Nat.lt_succ_of_lt h.start.lt)
  have y : minId (finish s₀ s₁ i j) (upper s₀ i j) ≠ upper s₀ i j :=
    (Front.closed a h.top h.bot h.start.lt).2.2.1.ne
  refine ⟨c.ready,sy,t,sh,fun z => y z.fixed,?_⟩
  intro o T z u d l p
  have e₁ := smaller_tie w h t
  have w₁' : Permission M o T (upper s₀ i j) (g.tag (lower s₀ i j)) ∧
      M.charged T (upper s₀ i j) := by
    have r := White.alias l (u.link e₁).symm
    exact (Proofs.permit m h.top h.fit h.bot.mem h.start.lt d.bank d.cash
      r (u.link c.tied) rfl).symm
  obtain ⟨s',a₁⟩ := v.paid o T z (c.history.next.trans u) (d.output r₀)
    w₁'.2 w₁'.1 (h.start.lt.trans p) (h.start.low.up p.le)
  refine ⟨c.base.symm ▸ s',?_⟩
  have a₂ := e.price T w₁'.2
  have a₃ := c.cheap o T G₂
  have a₄ := funds_step (J:=J) b le_rfl (a.sealed h.top le_rfl) w₁'.2 p (.inr y)
  have a₅ := owed_down (J:=J) (show Retain w₁.row w₂.row from c.row.symm ▸ Retain.refl w₁.row) b h.bot.mem
  have a₆ := paid_surplus m (upper s₀ i j)
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at a₁
  dsimp only [purseAt,localCost,balance,stakes,Front.finish] at a₁ a₃ a₄ a₅ ⊢
  rw [add_mul,add_mul];omega
end Call

end Pass
end NR15.WP
