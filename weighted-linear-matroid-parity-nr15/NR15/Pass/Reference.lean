import NR15.Pass.Outcome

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


structure Refers (p : Atlas R V A) (f : Film F) (a b : Col F) : Prop where
  reads : readAt A (Back.address f) = a
  lives : Present R a
  own : p.Agrees (key f) a
  other : p.Agrees (key f) b

namespace Refers
variable (e : Refers p f₀ a b)
include e

theorem next (v : p.Next q) : Refers q f₀ a b :=
  ⟨e.reads,e.lives,e.own.later v,e.other.later v⟩

theorem restore (h : M.Hit root (L ++ [reserve (key f₀) f₀]) p r₀ b c) :
    M.Hit root L p r₀ a c :=
  Hit.restore h M.dag e.other e.own e.lives (fun _ _ => by rw [e.reads])

theorem prize (h : M.prize T u a c) : M.prize T u b c :=
  Award.relate h M.dag e.own e.other e.lives fun _ _ _ => rfl

end Refers

theorem active_film (h : At J g box root L w₀) (v : Sync g s₀ w₀.map)
    (x : Carries g f₀ i (g.val i)) (t : key f₀ = g.tag i) (y : active w₀.row i = true) :
    ∃ c, Saved J w₀.map (box.log w₀.base) (anchor w₀.row i) c ∧
      idOf (anchor w₀.row i) ∈ g.domain ∧
      w₀.map.key (g.tag i) = w₀.map.key (key (anchor w₀.row i)) ∧
      Refers w₀.map f₀ (g.val i) c := by
  obtain ⟨m,l,r,c,a⟩ := h.dir.kept _ y
  refine ⟨c,a,l,r,x.read.read,g.live _ m,?_,?_⟩
  · rw [t];exact v.named _ m
  rw [t];exact a.agree.as r.symm

theorem spent_pair (h : Saved J p (box.log w₀.base) f₀ a)
    (v : Saved J p (box.log w₀.base) f₁ b) : extraAt J box w₀ f₀ f₁ = 0 := by
  rw [extraAt,extra_of_saved v,lift_saved h]

theorem report_kept (u : Saved J p (box.log w₀.base) f₀ b)
    (h : active w₀.row i = false) (l : k ≤ g.weight i) (v : Match J g) :
    reportAt J box w₀ i k a f₀ ≤ 2 * spare J w₀.row i + J.fee i + 8*M.scale := by
  have z := levelFee_le J (box.log w₀.base) i (idOf f₀) a
  rw [extra_of_saved u] at z
  unfold reportAt
  have t := z.trans (lift_spare h)
  rw [←small_fee v];omega

theorem benefit (v : Match J g) (x : Chief g s₀ j) (h : Fit g s₀)
    (b : Finance J g o T) (y : o.key (g.tag j) = o.key i) :
    Permit D₀ o T j i := by
  rcases lt_or_ge j g.hi with l|l
  · rw [Proofs.real v x.mem l] at y
    exact .inr ⟨Proofs.head v x h l,y⟩
  exact .inl fun _ => ⟨(b _ x.mem l).1,fun e => Full.alias ((b _ x.mem l).2 e) y⟩

theorem opening_le (g : Book R V A sens) (j) : opening g j ≤ g.weight j := by
  rw [opening];split <;> omega

theorem open_present (h : Fit g s₀) (x : Chief g s₀ j) :
    Back.Past g p f₀ j (opening g j) (g.val j) := by
  rw [opening]
  split
  next t =>
    have m := g.ending _ x.mem (x.original h)
    rw [t] at m;exact Back.Past.off (m.absent (g.below _ x.mem))
  exact Back.Past.all f₀ p j (g.val j) g

end Pass
end NR15.WP
