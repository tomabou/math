import NR15.Pass.LeftBind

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


structure Settle (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w t v : Point M Y) (root : ℕ) (L : List (Action F)) (i j : ℕ) (f : Film F) : Prop where
  ready : At J g box root L v
  motion : Motion J box w v i
  next : t.map.Next v.map
  act : active v.row j = true
  tie : v.map.key (g.tag j) = v.map.key (key f)
  same : v.base = t.base
  low : ∀ o T, purse J g box o T v ≤ purse J g box o T t

def StandingBy (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w t : Point M Y) :=
  w.map.Next t.map ∧ t.base = w.base ∧
    ∀ o T, purse J g box o T t ≤ purse J g box o T w
namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem foldLost (x : active w₀.row i = false) (y : active w₀.row j = false)
    (b : StandingBy J g box w₀ w₁) (t : idOf f₁ = j)
    (p : Line.Returned J g box f₁ (trim result a) (g.val j) i
      (g.weight i) w₁ w₂ root L n)
    (s : Settle J g box w₀ w₂ w₃ root L i j f₁) (l : m ≤ n+2) :
    Lost J g box w₀ w₃ i j a root L m := by
  have a' := (p.agree.later s.next).as s.tie.symm
  refine ⟨s.ready,s.motion,e.untrim s.motion.next a',?_⟩
  intro o T u d c r
  have v := u.link s.tie
  have h := r.alias v
  have z : Deferred J o T f₁ := by
    apply Permit.defer _ p.saved.toExport
    rw [t];exact benefit e.mat e.query.little e.sync.fit d.cash v
  obtain ⟨s',a₁⟩ := p.paid o T (s.next.trans u) d.bank (b.2.1.symm ▸ d.safe)
    h.1 (.inl fun _ => ⟨c,h.2⟩) z
  refine ⟨s.same.symm ▸ s',?_⟩
  have a₂ := s.low o T
  have a₃ := b.2.2 o T
  have a₄ := outstanding_mono (J:=J) (T:=T) s.motion.retain
  have a₅ := (levelFee_le J (box.log w₀.base) i j (trim result a)).trans (extra_tickets x y)
  have a₆ := small_fee e.mat i
  have a₇ := Nat.mul_le_mul_right M.scale l
  rw [reportAt,t,b.2.1] at a₁
  rw [add_mul] at a₇
  rw [no_payback (Or.inr s.act)]
  simp only [escrow,dispatchCost];omega

theorem foldWon (x : active w₀.row i = false) (y : active w₀.row j = false)
    (b : StandingBy J g box w₀ w₁) (t : idOf f₁ = j)
    (v : Pending J w₁.map (box.log w₁.base) f₁ (g.val j))
    (p : Rewarded J g box f₁ (trim result a) (g.val j) i
      (g.weight i) w₁ q n)
    (s : Best R (Pair V A (trim result a) (g.val j)) P) (l : m ≤ n+2) :
    Won J g box w₀ q i j a m := by
  have nx := b.1.trans p.next
  refine ⟨nx,?_⟩
  intro o T u f d c h l₀ v₀ _ pr
  have a' : M.prize T u (trim result a) (g.val j) := e.trimPrize nx pr
  have z : Deferred J o T f₁ :=
    .inl (paid_win (fun _ => t.symm ▸ h) v.toExport d.bank
      (v.agree.later (p.next.trans f)) (Award.smaller (Award.swap a') l₀) s.swap)
  have a₁ := p.paid o T u f d.bank (b.2.1.symm ▸ d.safe) l₀ (v₀.cap _) a' (fun _ => c) z
  have a₃ := b.2.2 o T
  have a₅ := (levelFee_le J (box.log w₀.base) i j (trim result a)).trans (extra_tickets x y)
  have a₆ := small_fee e.mat i
  have a₇ := Nat.mul_le_mul_right M.scale l
  rw [reportAt,t,b.2.1] at a₁
  rw [add_mul] at a₇
  simp only [escrow,dispatchCost];omega
end Issued

end Pass
end NR15.WP
