import NR15.Upper.SplitFee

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


def delta (J : Zone D₀ X) (s : Front.State F X) (G : Finset ℕ)
    (j : ℕ) (r : Measure.Answer F) (x : Film F) :=
  Back.delta (diffOf J s G j r x)

def exitTail (l : List (Front.Job F)) := Front.post (endCall F) :: l
def rightTail (p j : ℕ) (l : List (Front.Job F)) :=
  Front.post (nextCall F) :: ask F p j :: exitTail l
def leftTail (i p : ℕ) (f : Ref F) (r : Measure.Answer F) (l : List (Front.Job F)) :=
  Front.post (nextCall F) :: repeatJob i p f (left r) :: exitTail l
def openTime (J : Zone D₀ X) (i : ℕ) (r : Measure.Answer F) (k : ℕ) :=
  k + (1+(delay J i r+1))

namespace Begun
variable (e : Begun J g box ρ₀ feed w₀ (pack frames) G₀ G₁ s₀ i j a ref₀ k root L result f₀ l₀ k₀)
include e

theorem rightStart (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (u : Direct g s₀ i j a ref₀ k result) :
    ∃ r, Active J sens box ρ₀ feed w₀ (pack frames) G₀ s₀ (proc i j ref₀ k :: l₀)
      (w₀.change r) (pack (forward (delta J s₀ G₁ j result f₀) result :: frames)) G₁ s₀
      (repeatJob i (row result) (child result) (left result) :: rightTail (row result) j l₀)
      (openTime J i result k₀) ∧
    Entry J g box (w₀.change r) (pack (forward (delta J s₀ G₁ j result f₀) result :: frames))
      G₁ s₀ i (minId s₀ (row result)) (secondVal result a (g.val j)) (child result)
      (left result) root (L ++ [Atlas.take F (row result)]) := by
  obtain ⟨r₀,m,l⟩ := e.toIssued.move h (e.toIssued.right x y u.fwd u.forked)
    (childJobs i j ref₀ result l₀) ρ₀
  have c := e.sent.chain m h.cache.laws
  rw [childJobs] at c
  simp only [ite_eq_left u.forked,ite_eq_right (Bool.eq_false_iff.mp u.fwd)] at c
  exact ⟨r₀,c,l,e.sync,.loan e.toIssued.diff x,e.pool,u.next⟩

theorem leftStart (h : Engine J g chan box tariff feed)
    (x : active w₀.row i = false) (y : active w₀.row j = false)
    (u : Turn g s₀ i j a ref₀ k result) :
    ∃ r, Active J sens box ρ₀ feed w₀ (pack frames) G₀ s₀ (proc i j ref₀ k :: l₀)
      (w₀.change r) (pack (turned g f₀ j result :: frames)) G₁ s₀
      (ask F (row result) j :: leftTail i (row result) ref₀ result l₀) (k₀+2) ∧
    Opened J g box (w₀.change r) (pack (turned g f₀ j result :: frames))
      G₁ s₀ (row result) j root (L ++ [Atlas.take F (row result)]) := by
  obtain ⟨r₀,m,l⟩ := e.toIssued.move h (e.toIssued.turn x y u.rev u.forked)
    (childJobs i j ref₀ result l₀) ρ₀
  have c := e.sent.chain m h.cache.laws
  rw [childJobs] at c
  simp only [ite_eq_left u.forked,ite_eq_left u.rev] at c
  exact ⟨r₀,c,l,e.sync,u.order,loaned.above e.toIssued.read.ticket u.shorter,
    restrictPool e.pool u.shorter.le⟩

theorem expenseAt (o : Atlas R V A) (z : ℕ) (d : Notice J g w₀.map i j T) :
    k₀*M.scale + M.scale + purseAt J g box o T w₀ G₁ s₀ z ≤
      purseAt J g box o T w₀ G₀ s₀ z + labor g k result := by
  have a₁ := e.price T d
  dsimp only [purseAt,balance];omega
end Begun

end Pass
end NR15.WP
