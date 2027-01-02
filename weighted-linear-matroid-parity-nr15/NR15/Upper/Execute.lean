import NR15.Upper.RightEnd
import NR15.Upper.TurnEnd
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

theorem turn (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (u : Turn g s₀ i j a ref₀ k result) (tr : PairTree g s₀ (row result) j s₁)
    (r : Front.Returned g s₀ (finish s₀ s₁ (row result) j) (row result) j)
    (t : Front.Tree g (finish s₀ s₁ (row result) j) i
      (minId (finish s₀ s₁ (row result) j) (row result)) a ref₀ (left result) s₂)
    (p : PairStrategy J g box ρ₀ feed s₀ (row result) j s₁)
    (v : Strategy J g box ρ₀ feed (finish s₀ s₁ (row result) j) i
      (minId (finish s₀ s₁ (row result) j) (row result)) a ref₀ (left result) s₂) :
    Pathway J g box ρ₀ feed w₀ (pack frames) G₀ s₀ i j a ref₀ k s₂ root L l₀ := by
  obtain ⟨r₀,run,en⟩ := e.leftStart h x y u
  rcases onOrder h tr p en (leftTail i (row result) ref₀ result l₀)
      with ⟨w,U,n,m,c⟩|⟨q,n,m,c⟩
  · obtain ⟨r₁,run',en'⟩ := h.renew c.ready frames (turned g f₀ j result) U
      (repeatJob i (row result) ref₀ (left result) :: exitTail l₀) _ ρ₀
    have base := (run.chain m h.cache.laws).chain run' h.cache.laws
    have g' := e.turnEntry u r c x en'
    rcases callAgain h t v g' u.mem (exitTail l₀)
        with ⟨w',H,k,m',c'⟩|⟨q,k,m',c'⟩
    · obtain ⟨r₂,step,z⟩ := h.release c'.ready frames (turned g f₀ j result) H l₀ s₂ ρ₀
      have path := (base.chain m' h.cache.laws).chain step h.cache.laws
      exact .inl ⟨w'.change r₂,H,_,path,e.turnLoss u c tr rfl t c' z⟩
    have win := (m'.extend base h.cache.laws).lift
      (W:=L) (c:=a) (d:=g.val j) fun _ t => e.turnRestore u c c'.next t
    obtain ⟨P,b⟩ := win.best
    exact .inr ⟨q,_,win,e.turnWon u c c' b⟩
  have win := (m.extend run h.cache.laws).lift (W:=L) (c:=a) (d:=g.val j) fun _ t => by
    rw [pivotValue u.mem] at t
    exact e.toIssued.success c.next (Hit.pivot t u.cut.1 M.dag)
  obtain ⟨P,b⟩ := win.best
  exact .inr ⟨q,_,win,e.gainTurn u c b⟩

theorem direct (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (u : Direct g s₀ i j a ref₀ k result)
    (t : Front.Tree g s₀ i (minId s₀ (row result)) (secondVal result a (g.val j))
      (child result) (left result) s₁)
    (r : Protect g s₀ s₁ (minId s₀ (row result)) (secondVal result a (g.val j)))
    (tr : PairTree g s₁ (row result) j s₂)
    (v : Strategy J g box ρ₀ feed s₀ i (minId s₀ (row result)) (secondVal result a (g.val j))
      (child result) (left result) s₁)
    (p : PairStrategy J g box ρ₀ feed s₁ (row result) j s₂) :
    Pathway J g box ρ₀ feed w₀ (pack frames) G₀ s₀ i j a ref₀ k
      (finish s₁ s₂ (row result) j) root L l₀ := by
  let fr := forward (delta J s₀ G₁ j result f₀) result
  obtain ⟨r₀,run,en⟩ := e.rightStart h x y u
  rcases callAgain h t v en u.mem (rightTail (row result) j l₀)
      with ⟨w,U,n,m,c⟩|⟨q,n,m,c⟩
  · obtain ⟨r₁,run',en'⟩ := h.renew c.ready frames fr U
      (ask F (row result) j :: exitTail l₀) _ ρ₀
    have base := (run.chain m h.cache.laws).chain run' h.cache.laws
    have g' := e.rightEntry u r c en'
    rcases onOrder h tr p g' (exitTail l₀) with ⟨w',H,k,m',c'⟩|⟨q,k,m',c'⟩
    · obtain ⟨r₂,step,z⟩ := h.release c'.ready frames fr H l₀ _ ρ₀
      have path := (base.chain m' h.cache.laws).chain step h.cache.laws
      exact .inl ⟨w'.change r₂,H,_,path,e.rightLoss u r c x y tr c' z⟩
    have win := (m'.extend base h.cache.laws).lift (W:=L) (c:=a) (d:=g.val j)
      fun _ t => e.secondRight u c c'.next t
    obtain ⟨P,b⟩ := m'.best
    exact .inr ⟨q,_,win,e.rightWon u r c x y c' b⟩
  have win := (m.extend run h.cache.laws).lift (W:=L) (c:=a) (d:=g.val j)
    fun _ t => e.toIssued.rightSuccess c.next (Hit.pivot (Hit.swap t) u.cut.1 M.dag)
  obtain ⟨P,b⟩ := win.best
  exact .inr ⟨q,_,win,e.gainRight u c b x y⟩
end Begun

end Pass
end NR15.WP
