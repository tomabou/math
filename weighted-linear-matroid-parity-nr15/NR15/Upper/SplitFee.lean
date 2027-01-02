import NR15.Upper.Again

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


theorem pivotTag (y : j ∈ g.zone) : g.tag j = j :=
  (g.halt _ (g.window.sub y) (mem_pane.mp y).2.2).1
theorem pivotValue (y : j ∈ g.zone) : g.val j = A j :=
  (g.halt _ (g.window.sub y) (mem_pane.mp y).2.2).2.2

theorem pivotShort (e : Order g s₀ i j) (v : Chief g s₀ j)
    (y : i ≤ u) (z : Short R (g.val j) u) :
    Short R (g.val (upper s₀ i j)) u ∧ Short R (g.val (lower s₀ i j)) u :=
  short_pair e ((Book.small (e.fit.present _ e.a)).up ((e.fit.heads.low _ e.a).trans y))
    (by rw [v.fixed];exact z)

theorem stake_bound (v : Match J g) (e : Order g s₀ i j) (b : Chief g s₀ j)
    (y : i ∈ g.zone) :
    stakes J idx s₀ i j ≤ 2*spare J idx j := by
  have t : minId s₀ i < J.top.cut := v.hi ▸
    (e.fit.heads.low _ e.a).trans_lt (mem_pane.mp y).2.2
  unfold stakes
  rcases e.orient with t'|t' <;> rw [t'.1,t'.2,b.fixed]
  · rw [ticket_left t]
  rw [ticket_right t]

theorem no_owed (v : Match J g) (e : Order g s₀ i j) (b : Chief g s₀ j)
    (y : i ∈ g.zone) (a : Advance g s₀ s₁ (upper s₀ i j))
    (t : Advance g (finish s₀ s₁ i j) s₂ l) :
    owed J s₂ idx j = 0 := by
  rcases lt_or_ge j g.hi with h|h
  · unfold owed;rw [no_payback (Or.inl (v.hi ▸ h))];simp
  have u := e.high b ((mem_pane.mp y).2.2.trans_le h)
  have z : ¬Chief g (finish s₀ s₁ i j) j := by
    have l : minId (finish s₀ s₁ i j) (upper s₀ i j) < upper s₀ i j :=
      (Front.closed a e.top e.bot e.start.lt).2.2.1
    rw [u] at l
    exact fun c => l.ne c.fixed
  exact ite_eq_right (fun x => z (was t ⟨e.b,x⟩))

theorem stake_drop (e : Step g s₀ i j a ref₀ k result)
    (v : Match J g) (y : active idx i = false) (x : active idx j = false)
    (h : Retain idx idx₁) (r : Order g s₁ (row result) j) (b : Chief g s₁ j)
    (t : row result ∈ g.zone) :
    labor g k result + delay J i result*M.scale + repeatCost J idx i (left result) +
      stakes J idx₁ s₁ (row result) j + 5*M.scale ≤
      localCost J idx i j k + surplus J j := by
  have a₁ := e.labor
  have a₂ := e.load.2
  have a₃ := expense v y x e
  have a₄ := (stake_bound (idx:=idx₁) v r b t).trans (Nat.mul_le_mul_left 2 (spare_down h j))
  have a₅ := small_fee v j
  rw [v.scale] at a₁
  dsimp only [repeatCost,carry,localCost,tickets,surplus]
  omega

theorem stake_turn (e : Step g s₀ i j a ref₀ k result)
    (v : Match J g) (w : reverse result = true) (h : Retain idx idx₁)
    (r : Order g s₀ (row result) j) (t : row result ∈ g.zone) :
    labor g k result + repeatCost J idx₁ i (left result) +
      stakes J idx s₀ (row result) j + 5*M.scale ≤
      localCost J idx i j k + surplus J (upper s₀ (row result) j) := by
  have a₁ := e.labor
  have a₂ : coeff result = 0 := by
    rw [e.eq] at w ⊢;exact Measure.reverse_zero _ _ w
  rw [e.extra,ite_eq_left a₂,v.scale] at a₁
  have a₃ := spare_down (J:=J) h i
  have a₄ := stake_bound (idx:=idx) v r e.little t
  have a₅ := small_fee v (upper s₀ (row result) j)
  dsimp only [repeatCost,carry,localCost,tickets,surplus]
  omega

end Pass
end NR15.WP
