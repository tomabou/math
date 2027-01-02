import NR15.Pass.Both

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


theorem opening_spot (v : Match J g) (f : Fit g s₀) (h : Chief g s₀ j)
    (b : M.bank o T) (p : Finance J g o T)
    (u : ∀ l ∈ g.zone, g.val j l ≠ 0 → o.key l = o.key (g.tag j)) :
    opening g j ≤ spot J T j := by
  unfold opening
  split
  · omega
  next y =>
    have c : M.charged T j := by
      rcases lt_or_ge j g.hi with r|r
      · obtain ⟨z,d⟩ := (g.ending _ h.mem (h.original f)).1 (Nat.pos_of_ne_zero y)
        have l := (Book.small h.mem).index (mem_pane.mp z).1 d
        have k := (u _ z d).symm
        rw [Proofs.real v h.mem r] at k
        exact Patron.funds b _ (Proofs.head v h f r) _ (g.window.sub z) k l
      exact (p _ h.mem r).1
    rw [spot,ite_eq_left c,←small_fee v];omega

theorem frozen_one (v : Match J g) (h : j ∈ g.domain)
    (y : active idx j = false) (c : M.charged T j) :
    opening g j ≤ frozen J T idx j := by
  have u := frozen_step (J:=J) (T:=T) y (v.bound h) (Nat.lt_succ_self _)
  rw [reserveFee,spot,ite_eq_left c,←small_fee v] at u
  have l := opening_le g j;omega
namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem earlyTrip (v : At J g box root W w₁)
    (x : active w₀.row j = false)
    (s : Pending J w₁.map (box.log w₁.base) f₁ b) (l : idOf f₁ ∈ g.domain)
    (u : w₀.map.Next w₁.map) (z : w₁.row = w₀.row)
    (m : ∀ k, k < M.tickets → k ≤ j → Slot D₀ w₀.map k → Slot D₀ w₁.map k) :
    Trip J g box s₀ (fed g j) f₁ (g.val j) b j (opening g j) w₁ root W := by
  have a := e.query.little
  refine ⟨v,e.sync.later u,e.earlier,g.mono _ a.mem,Book.small a.mem,g.below _ a.mem,
    g.live _ a.mem,open_present e.sync.fit a,opening_le ..,s,l,
    m _ (e.mat.bound a.mem) le_rfl (e.pool _ a e.query.lt.le x),z.symm ▸ x,?_⟩
  intro k h _ r d
  rw [z] at d
  exact m _ (e.mat.bound h.mem) r.le (e.pool _ h (r.trans e.query.lt).le d)

theorem bind (h : Engine J g chan box tariff feed)
    (v : Line.Returned J g box f₁ (g.val j) b j (opening g j) w₁ w₂ root W n)
    (x : active w₁.row j = false) (l : idOf f₁ ∈ g.domain) (u : w₀.map.Next w₁.map)
    (ls : List (Back.Job F)) :
    ∃ t, March sens J tariff chan box (stack,1) w₂ (Back.bindAt (fed g j) f₁ :: ls) t ls 1 ∧
      Bound J g box root W j f₁ w₂ t :=
  h.toLab.bind v.ready e.earlier.ticket (Ready.key e.earlier.mem) v.saved e.earlier.mem
    l ((v.motion.high _ le_rfl).trans x)
    ((e.sync.named _ e.earlier.mem).later (u.trans v.motion.next))
    v.agree (g.live _ e.earlier.mem) (stack,1) ls
end Issued

end Pass
end NR15.WP
