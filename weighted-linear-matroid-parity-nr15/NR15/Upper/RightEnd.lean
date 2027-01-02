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
    (u : Direct g s₀ i j a ref₀ k result)
    (r : Protect g s₀ s₁ (minId s₀ (row result)) (secondVal result a (g.val j)))
    (v : RightLoss J g box (w₀.change r₀) G₁ s₀ i j a w₁ G₂ s₁ root L result n)
include e u r v

theorem rightEntry (t : At J g box root
    (L ++ [(forward (delta J s₀ G₁ j result f₀) result).2]) (w₁.change r₁)) :
    Opened J g box (w₁.change r₁)
      (pack (forward (delta J s₀ G₁ j result f₀) result :: frames)) G₂ s₁ (row result) j
      root (L ++ [(forward (delta J s₀ G₁ j result f₀) result).2]) := by
  have h := (u.order r).small (u.lt_j.trans u.lt) u.lt
  exact ⟨t,v.sync,u.order r,loaned.above e.toIssued.diff.ticket h,
    v.shift.before.pool (u.stays r) e.pool h⟩

theorem rightWon (x : active w₀.row i = false) (y : active w₀.row j = false)
    (w : FoundAt J g box (w₁.change r₁) G₂ s₁ (row result) j q m)
    (p : Best R (Pair V A (g.val (row result)) (g.val j)) P) :
    Gain J g box w₀ G₀ s₀ i j a k q (openTime J i result k₀+n+2+m) := by
  have nx := v.shift.next.trans w.next
  refine ⟨nx,?_⟩
  intro o T z l f d c t _ l₁ _ b pr
  have f' : w₁.map.Next o := w.next.trans f
  have pr' : M.prize T l (g.val (row result)) (g.val j) := e.afterRight u v w.next pr
  have j' := warm_won e.mat e.sync e.query.little (nx.trans f) d pr' b p
  have a₁ := e.expenseAt o z (.inl j')
  have bot := (u.stays r).sealed u.little le_rfl
  have a₂ := stake_drop e.step e.mat x y v.shift.before.retain (u.order r) bot u.mem
  have h := b.index u.cut.1.row u.cut.1.left
  have low := (Book.small (Book.index u.mem)).up h.le
  have p' := victory d.bank (nx.trans f) (e.sync.named _ (Book.index u.mem)) pr' low p
  rw [pivotTag u.mem] at p'
  obtain ⟨ok,a₃⟩ := v.paid o T z f' (d.output r₀) c ⟨Full.white p',fun _ => p'⟩
    (u.lt_j.trans t) ((short_drop u.cut.1).up (u.lt_j.trans t).le)
  obtain ⟨a',b'⟩ := pivotShort (u.order r) bot h.le b
  have g' := (u.order r).high bot u.lt_j
  have a₄ := w.paid o T z l f ((d.advance ok).output r₁) (g'.symm ▸ t) l₁ a' b' pr'
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at a₃
  rw [purseAt_change,show (w₁.change r₁).row = w₁.row from rfl,g'] at a₄
  simp only [openTime,add_mul,one_mul];omega

theorem rightLoss (x : active w₀.row i = false) (y : active w₀.row j = false)
    (tree : PairTree g s₁ (row result) j s₂)
    (w : Dropped J g box (w₁.change r₁) G₂ s₁ (row result) j w₂ G₃
      (finish s₁ s₂ (row result) j) root (L ++ [(forward (delta J s₀ G₁ j result f₀) result).2]) m)
    (rd : At J g box root L (w₂.change r₂)) :
    Loss J g box w₀ G₀ s₀ i j a k (w₂.change r₂) G₃ (finish s₁ s₂ (row result) j)
      root L (openTime J i result k₀+n+2+m+1) := by
  have bot := (u.stays r).sealed u.little le_rfl
  have g' := (u.order r).high bot u.lt_j
  have r' := (u.order r).done tree.advance
  have p := v.shift.before.chain
    (w.shift.before.up ((u.order r).small (u.lt_j.trans u.lt) u.lt).le w.left) r'.move
  have q := w.tie
  rw [pivotTag u.mem] at q
  have ag := (v.agree.later w.shift.before.next).as q
  refine ⟨rd,p.after r₂,e.toIssued.unwind p.next ag,?_⟩
  intro o T z h f c d t _
  have h' := w.shift.before.next.trans h
  have a₁ := e.expenseAt o z (warm_fail (p.next.trans h) f d)
  have a₂ := stake_drop e.step e.mat x y v.shift.before.retain (u.order r) bot u.mem
  obtain ⟨ok,a₃⟩ := v.paid o T z h' (f.output r₀) c (d.alias (h.link q).symm)
    (u.lt_j.trans t) ((short_drop u.cut.1).up (u.lt_j.trans t).le)
  obtain ⟨ok',a₄⟩ := w.paid o T z h ((f.advance ok).output r₁) d.1 (g'.symm ▸ t)
  refine ⟨ok',?_⟩
  rw [purseAt_change,show (w₀.change r₀).row = w₀.row from rfl] at a₃
  rw [purseAt_change,show (w₁.change r₁).row = w₁.row from rfl,g'] at a₄
  rw [purseAt_change,no_owed e.mat (u.order r) bot u.mem tree.advance (.refl r'.move.finish i)]
  simp only [openTime,add_mul,one_mul];omega
end Begun

end Pass
end NR15.WP
