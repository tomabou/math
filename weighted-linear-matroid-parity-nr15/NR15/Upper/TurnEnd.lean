import NR15.Upper.Bridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h : ℕ} {s : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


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
    (u : Turn g s₀ i j a ref₀ k result)
    (r : Front.Returned g s₀ s₁ (row result) j)
    (v : TurnLoss J g box (w₀.change r₀) G₁ s₀ j w₁ G₂ s₁ root L result n)
include e u v

include r in
theorem turnEntry (x : active w₀.row i = false)
    (t : At J g box root (L ++ [(turned g f₀ j result).2]) (w₁.change r₁)) :
    Entry J g box (w₁.change r₁) (pack (turned g f₀ j result :: frames)) G₂ s₁
      i (minId s₁ (row result)) a ref₀ (left result) root (L ++ [(turned g f₀ j result).2]) :=
  ⟨t,v.sync,.loan e.toIssued.read ((v.shift.high i u.shorter.le).trans x),
    v.shift.before.full r.move e.pool v.left,u.again r⟩

theorem turnWon (w : AgainGain J g box (w₁.change r₁) G₂ s₁ i (row result) a (left result) q m)
    (p : Best R (Pair V A a (g.val j)) P) :
    Gain J g box w₀ G₀ s₀ i j a k q (k₀+2+n+2+m) := by
  have nx := v.shift.next.trans w.next
  refine ⟨nx,?_⟩
  intro o T z l f d c t s l₁ h y pr
  have f' := w.next.trans f
  have b := victory d.bank (nx.trans f) (e.sync.named _ u.little.mem) (Award.swap pr) y p.swap
  have j' := fully_charged e.mat d.cash u.little u.fit b
  have a₁ := e.expenseAt o z (.inl j')
  have a₂ := stake_turn e.step e.mat u.rev v.shift.before.retain u.order u.mem
  have low := (s.cap _).index u.cut.1.row u.cut.1.left
  obtain ⟨ok,a₃⟩ := v.paid o T z f' (d.output r₀) (Full.white b) (u.order.small low t)
  have a₄ := w.paid o T z l f ((d.advance ok).output r₁) c low s l₁ h
    ((h.cap _).index u.cut.1.row u.cut.1.left).le (e.afterTurn u v w.next pr)
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at a₃
  rw [purseAt_change,show (w₁.change r₁).row = w₁.row from rfl] at a₄
  simp only [add_mul];omega

theorem turnLoss (tree : PairTree g s₀ (row result) j s₃)
    (eq : s₁ = finish s₀ s₃ (row result) j)
    (tr : Front.Tree g s₁ i (minId s₁ (row result)) a ref₀ (left result) s₂)
    (w : AgainLoss J g box (w₁.change r₁) G₂ s₁ i (row result) a (left result)
      w₂ G₃ s₂ root (L ++ [(turned g f₀ j result).2]) m)
    (rd : At J g box root L (w₂.change r₂)) :
    Loss J g box w₀ G₀ s₀ i j a k (w₂.change r₂) G₃ s₂ root L (k₀+2+n+2+m+1) := by
  have p := (v.shift.before.up u.shorter.le v.left).chain w.shift.before tr.advance
  have q := w.shift.before.next.link (nextTurn u v)
  refine ⟨rd,p.after r₂,w.agree.as q,?_⟩
  intro o T z h f c d t s
  have h' := w.shift.next.trans h
  have a₁ := e.expenseAt o z (warm_fail (p.next.trans h) f d)
  have a₂ := stake_turn e.step e.mat u.rev v.shift.before.retain u.order u.mem
  have low := (s.cap _).index u.cut.1.row u.cut.1.left
  obtain ⟨ok,a₃⟩ := v.paid o T z h' (f.output r₀) d.1 (u.order.small low t)
  obtain ⟨ok',a₄⟩ := w.paid o T z h ((f.advance ok).output r₁) c (d.alias (h.link q).symm) low s
  refine ⟨ok',?_⟩
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at a₃
  rw [purseAt_change,show (w₁.change r₁).row = w₁.row from rfl] at a₄
  rw [purseAt_change,no_owed e.mat u.order u.little u.mem tree.advance (eq ▸ tr.advance)]
  simp only [add_mul,one_mul];omega
end Begun

end Pass
end NR15.WP
