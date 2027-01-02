import NR15.Upper.Undo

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


def askTail (s : Front.State F X) (i j : ℕ) (l : List (Front.Job F)) :=
  connect F (upper s i j) (lower s i j) :: refund F :: refund F :: l
def askJobs (g : Book R V A sens) (s : Front.State F X) (i j : ℕ) (l : List (Front.Job F)) :=
  proc (upper s i j) (lower s i j) (g.target (upper s i j)) (g.weight (upper s i j)) ::
    askTail s i j l

structure Call (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (w : Point M Y) (st : Back.Context F) (G : Finset ℕ) (s : Front.State F X)
    (i j root : ℕ) (L : List (Action F)) (l : List (Front.Job F))
    (r : Reply F) (H : Finset ℕ) (k : ℕ) : Prop extends
    Opened J g box w st G s i j root L where
  enter : Entry J g box (w.change r) st H s (upper s i j) (lower s i j)
    (g.val (upper s i j)) (g.target (upper s i j)) (g.weight (upper s i j)) root
      (rememberTwo L s i j)
  run : Active J sens box ρ feed w st G s (ask F i j :: l) (w.change r) st H s
    (askJobs g s i j l) k
  price : ∀ T, M.charged T (upper s i j) → k*M.scale + reserveHot J T H ≤
    reserveHot J T G + 3*M.scale

namespace Opened
variable (e : Opened J g box w₀ stack G₀ s₀ i j root L)
include e

theorem call (h : Engine J g chan box tariff feed)
    (ρ₀ : Rate (Front.State F X)) (l : List (Front.Job F)) :
    ∃ r H n, Call J g box ρ₀ feed w₀ stack G₀ s₀ i j root L l r H n := by
  obtain ⟨U,n,v,t,u⟩ := h.cache.warm h.mat e.sync.fit e.order.top.mem
    (panel J sens box w₀ stack 0) G₀ (mask₀:=fun T => M.charged T (upper s₀ i j))
    (fun _ x _ => x)
  have b : Active J sens box ρ₀ feed w₀ stack G₀ s₀ (ask F i j :: l) w₀ stack U s₀
      (give s₀ i :: give s₀ j :: askJobs g s₀ i j l) (1+n) := by
    have r := Front.test_step (bound:=ρ₀) (sens:=sens) (l₀:=l) h.cache.laws e.order.sep v
    rw [jobs,e.sync.fit.target,e.sync.fit.weight] at r
    exact r
  obtain ⟨_,p,q⟩ := h.insert e.atPoint (remember s₀ i) stack U
    (give s₀ j :: askJobs g s₀ i j l) s₀ ρ₀
  obtain ⟨r,p',q'⟩ := h.insert q (remember s₀ j) stack U (askJobs g s₀ i j l) s₀ ρ₀
  refine ⟨r,U,_,e,⟨q',e.sync,.basic e.noLoan u,e.pool,e.order.start⟩,
    (b.chain p h.cache.laws).chain p' h.cache.laws,?_⟩
  intro T c
  have a := t.2 T c
  simp only [add_mul,one_mul];omega
end Opened

end Pass
end NR15.WP
