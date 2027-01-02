import NR15.Upper.Dropped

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

namespace Call
variable (e : Call J g box ρ₀ feed w₀ stack G₀ s₀ i j root L l₀ r₀ G₁ k₀)
include e

theorem found (m : Match J g)
    (v : Gain J g box (w₀.change r₀) G₁ s₀ (upper s₀ i j) (lower s₀ i j)
      (g.val (upper s₀ i j)) (g.weight (upper s₀ i j)) q n)
    (t : Best R (Pair V A (g.val (upper s₀ i j)) (g.val (lower s₀ i j))) P) :
    FoundAt J g box w₀ G₀ s₀ i j q (k₀+n) := by
  refine ⟨v.next,?_⟩
  intro o T z u w f l h a b p
  have r := e.order
  have pr : M.prize T u (g.val (upper s₀ i j)) (g.val (lower s₀ i j)) :=
    awardTwo (e.sync.later v.next) r p
  have c := fully_charged m f.cash r.top r.fit
    (victory f.bank (v.next.trans w) (e.sync.named _ r.top.mem) pr a t)
  have y := v.paid o T (upper s₀ i j) u w (f.output r₀) c r.start.lt r.start.low h a b pr
  have a₁ := e.price T c
  have a₂ := funds_step (J:=J) (.refl r.fit (upper s₀ i j)) l.le r.top c l (.inl le_rfl)
  have a₃ := paid_surplus m (upper s₀ i j)
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at y
  dsimp only [purseAt,localCost,balance,stakes] at y ⊢
  rw [add_mul];omega
end Call

theorem onOrder (h : Engine J g chan box tariff feed)
    (t : PairTree g s₀ i j s₁) (v : PairStrategy J g box ρ₀ feed s₀ i j s₁) :
    OnOrder J g box ρ₀ feed s₀ i j (finish s₀ s₁ i j) := by
  intro w frames G root L e l
  obtain ⟨r,H,m,a⟩ := e.call h ρ₀ l
  rcases v a.enter (askTail s₀ i j l) with ⟨p,U,n,u,c⟩|⟨q,n,u,c⟩
  · obtain ⟨y,z,r'⟩ := closeCall h c.ready e.order (c.sync t a.enter.sync) c.agree
      (pack frames) U ρ₀ l
    exact .inl ⟨y,U,_,(a.run.chain u h.cache.laws).chain z h.cache.laws,a.drop h.mat t c r'⟩
  obtain ⟨P,d⟩ := u.best
  have y := (u.extend a.run h.cache.laws).lift
    (fun _ x => restoreTwo (e.sync.later c.next) e.order x)
  exact .inr ⟨q,_,y,a.found h.mat c d⟩

end Pass
end NR15.WP
