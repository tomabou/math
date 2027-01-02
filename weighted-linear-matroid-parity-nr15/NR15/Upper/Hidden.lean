import NR15.Upper.Begin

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

namespace Begun
variable (b₀' : Begun J g box ρ₀ feed w₀ stack G₀ G₁ s₀ i j a ref₀ k root L result f₀ l₀ k₀)
include b₀'

theorem hidden (h : Engine J g chan box tariff feed)
    (t : Front.Tree g s₀ i j a ref₀ k s₁)
    (m : Outcome J g box feed w₀ stack G₁ s₀ i j a root L result) :
    Pathway J g box ρ₀ feed w₀ stack G₀ s₀ i j a ref₀ k s₁ root L l₀ := by
  rcases m with ⟨w,n,gate,y⟩|⟨q,n,hit,y⟩
  · have w' := y.motion.next
    have e := b₀'.sync.later w'
    have r : InClass g w.map j a (g.tag j) := ⟨rfl,y.agree⟩
    have sync := (t.bypass e r).sync
    obtain ⟨u,run,lim⟩ := silent (ρ₀:=ρ₀) (h.curtain w stack) t e r 0 l₀
    rw [← b₀'.step.eq] at run lim
    obtain ⟨U,N,z,d⟩ := run G₁
    have r' : Active J sens box ρ₀ feed w₀ stack G₁ s₀
        (Front.post (Front.branch s₀ i j result) :: childJobs i j ref₀ result l₀)
        w stack U s₁ l₀ (1+n+N) := Runs.chain (Front.post_send rfl gate) z h.cache.laws
    refine .inl ⟨w,U,_,b₀'.sent.chain r' h.cache.laws,y.ready,
      Shift.of h.mat y.motion s₁ b₀'.step.big.mem,y.agree,?_⟩
    intro o T z v f c p l a'
    obtain ⟨ok,cost⟩ := y.paid o T v f c p
    refine ⟨ok,?_⟩
    have a₁ := d.2 T (f.grant v p)
    have a₂ := mask_work h.mat (t.protect z l a') sync v f.bank f.cash
    have a₃ := b₀'.price T (warm_fail (w'.trans v) f p)
    have a₄ := owed_le (J:=J) (s₀:=s₁) (idx:=w.row) (j:=j)
    rw [allowance,h.mat.coin] at lim
    rw [dispatchCost] at cost
    simp only [purseAt,balance,localCost,carry,add_mul,one_mul]
    omega
  have y' := (hit.go (ρ₀:=ρ₀) (s₀:=s₀) (l₀:=childJobs i j ref₀ result l₀) rfl).extend
    b₀'.sent h.cache.laws
  refine .inr ⟨q,_,y',y.next,?_⟩
  intro o T z u v f c _ _ l a' b' p
  obtain ⟨P,w⟩ := y'.best
  have g' := warm_won h.mat b₀'.sync b₀'.query.little (y.next.trans v) f p b' w
  have a₁ := y.paid o T u v f c g' l a' b' p
  have a₂ := b₀'.price T (.inl g')
  have a₃ := labor_limit h.mat b₀'.step
  rw [dispatchCost] at a₁
  simp only [purseAt,balance,localCost,carry,add_mul,one_mul]
  omega

theorem anchored (h : Engine J g chan box tariff feed)
    (t : Front.Tree g s₀ i j a ref₀ k s₁)
    (x : active w₀.row i = true ∨ active w₀.row j = true) :
    Pathway J g box ρ₀ feed w₀ stack G₀ s₀ i j a ref₀ k s₁ root L l₀ := by
  apply b₀'.hidden h t
  cases y : active w₀.row i <;> cases z : active w₀.row j
  · simp [y,z] at x
  · exact b₀'.toIssued.onlyLast h y z
  · exact b₀'.toIssued.onlyFirst h y z
  exact b₀'.toIssued.double h y z

theorem bottom (h : Engine J g chan box tariff feed) (u : Measure.split result = false) :
    Pathway J g box ρ₀ feed w₀ stack G₀ s₀ i j a ref₀ k s₀ root L l₀ := by
  have t : Front.Tree g s₀ i j a ref₀ k s₀ := .leaf b₀'.step u
  cases x : active w₀.row i
  · cases y : active w₀.row j
    · apply b₀'.hidden h t
      cases z : reverse result
      · exact b₀'.toIssued.noReverse h x y z u
      exact b₀'.toIssued.leafLeft h x y z u
    exact b₀'.anchored h t (.inr y)
  exact b₀'.anchored h t (.inl x)
end Begun

end Pass
end NR15.WP
