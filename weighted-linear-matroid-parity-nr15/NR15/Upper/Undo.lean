import NR15.Upper.Ask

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


def rememberTwo (L : List (Action F)) (s : Front.State F X) (i j : ℕ) :=
  L ++ [remember s i] ++ [remember s j]

theorem restoreOne (v : Sync g s₀ p) (w : i ∈ g.domain)
    (h : M.Hit root (L ++ [remember s₀ i]) p r₀ (g.val (minId s₀ i)) b) :
    M.Hit root L p r₀ (g.val i) b := by
  rw [remember,v.fit.key,v.fit.target] at h
  exact Hit.restore h M.dag ((v.named _ (v.fit.present i w)).as (v.equal _ w))
    (v.named _ w) (g.live _ w) (Book.view w)

theorem awardOne (v : Sync g s₀ p) (w : i ∈ g.domain)
    (h : M.prize T u (g.val i) b) :
    M.prize T u (g.val (minId s₀ i)) b := by
  intro P
  exact Award.restore h M.dag (g.live _ w) ((v.named _ w).miss
    ((v.named _ (v.fit.present i w)).as (v.equal _ w)))

theorem restoreTwo (v : Sync g s₀ p) (e : Order g s₀ i j)
    (h : M.Hit root (rememberTwo L s₀ i j) p r₀ (g.val (upper s₀ i j)) (g.val (lower s₀ i j))) :
    M.Hit root L p r₀ (g.val i) (g.val j) := by
  have z : M.Hit root (rememberTwo L s₀ i j) p r₀ (g.val (minId s₀ i)) (g.val (minId s₀ j)) := by
    rcases e.orient with t|t <;> rw [t.1,t.2] at h
    · exact h
    exact Hit.swap h
  exact restoreOne v e.a (Hit.swap (restoreOne v e.b (Hit.swap z)))

theorem awardTwo (v : Sync g s₀ p) (e : Order g s₀ i j)
    (h : M.prize T u (g.val i) (g.val j)) :
    M.prize T u (g.val (upper s₀ i j)) (g.val (lower s₀ i j)) := by
  have z : M.prize T u (g.val (minId s₀ i)) (g.val (minId s₀ j)) :=
    Award.swap (awardOne v e.b (M:=M) (Award.swap (awardOne v e.a (M:=M) h)))
  intro P
  rcases e.orient with t|t <;> rw [t.1,t.2]
  · exact z
  exact Award.swap z

theorem tied (v : Sync g s₀ p) (e : Order g s₀ i j)
    (t : p.key (g.tag (upper s₀ i j)) = p.key (g.tag (lower s₀ i j))) :
    p.key (g.tag i) = p.key (g.tag j) := by
  rw [← v.equal _ e.a,← v.equal _ e.b]
  rcases e.orient with o|o <;> rw [o.1,o.2] at t
  · exact t
  exact t.symm

theorem smaller_tie (v : Sync g s₀ p) (e : Order g s₀ i j)
    (t : p.key (g.tag i) = p.key (g.tag j)) :
    p.key (g.tag (lower s₀ i j)) = p.key (g.tag j) :=
  (e.ties v _ t rfl).2

theorem short_pair (v : Order g s₀ i j)
    (x : Short R (g.val (minId s₀ i)) u) (y : Short R (g.val (minId s₀ j)) u) :
    Short R (g.val (upper s₀ i j)) u ∧ Short R (g.val (lower s₀ i j)) u := by
  rcases v.orient with e|e <;> rw [e.1,e.2]
  · exact ⟨x,y⟩
  exact ⟨y,x⟩

end Pass
end NR15.WP
