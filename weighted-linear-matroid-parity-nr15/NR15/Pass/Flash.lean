import NR15.Pass.Reference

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

namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem insert (h : Engine J g chan box tariff feed)
    (v : prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ stack 1 b₁ 0 (WP.push act₀)) :
    ∃ r, BRun J sens tariff chan box w₀ stack (sign J s₀ i j result G₀)
      ((w₀.change r).state J (stack,1)) b₁ ((w₀.change r).hub box) 1 ∧
      At J g box root (L ++ [act₀]) (w₀.change r) := by
  obtain ⟨r,t,y⟩ := (h.port.passive e.atPoint.ok).insert e.atPoint.desk act₀
  exact ⟨r,BRun.launch (w₁:=w₀.change r) v rfl t,e.atPoint.output y⟩

theorem both (x : active w₀.row i = true) (y : active w₀.row j = true) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ stack 1 [Back.post (WP.push (reserve (key (fed g j)) (fed g j))),
        Back.testPair (anchor w₀.row i) (anchor w₀.row j),Back.back F,Back.back F]
        0 (WP.push (reserve (key f₀) f₀)) := by
  rw [e.fast (.inl x),Back.replace]
  simp only [e.front.1,e.front.2,e.current,e.second,
    show Back.index (w₀.state J (stack,0)) = w₀.row from rfl,x,y,ite_true]
  rfl

theorem first (x : active w₀.row i = true) (y : active w₀.row j = false) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ stack 1 [stepJob s₀ (opening g j) (fed g j) (anchor w₀.row i),
        Back.bindAt (fed g j) (anchor w₀.row i),Back.back F]
        0 (WP.push (reserve (key f₀) f₀)) := by
  rw [e.fast (.inl x),Back.replace]
  simp only [e.front.1,e.front.2,e.current,e.second,
    show Back.index (w₀.state J (stack,0)) = w₀.row from rfl,x,y,ite_true,
    Bool.false_eq_true,ite_false,e.track]
  rfl

theorem last (x : active w₀.row i = false) (y : active w₀.row j = true) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ stack 1 [stepJob s₀ (g.weight i) f₀ (anchor w₀.row j),Back.back F]
        0 (WP.push (reserve (key (fed g j)) (fed g j))) := by
  rw [e.fast (.inr y),Back.replace]
  simp only [e.front.1,e.front.2,e.current,e.second,
    show Back.index (w₀.state J (stack,0)) = w₀.row from rfl,x,Bool.false_eq_true,
    ite_false,e.later e.read.toCarries]
  rfl

theorem minor (h : active w₀.row j = true) :
    ∃ c, Saved J w₀.map (box.log w₀.base) (anchor w₀.row j) c ∧
      idOf (anchor w₀.row j) ∈ g.domain ∧
      w₀.map.key (g.tag j) = w₀.map.key (key (anchor w₀.row j)) ∧
      Refers w₀.map (fed g j) (g.val j) c :=
  active_film e.atPoint e.sync e.earlier (Ready.key e.earlier.mem) h

theorem major (h : active w₀.row i = true) :
    ∃ c, Saved J w₀.map (box.log w₀.base) (anchor w₀.row i) c ∧
      idOf (anchor w₀.row i) ∈ g.domain ∧
      w₀.map.key (g.tag i) = w₀.map.key (key (anchor w₀.row i)) ∧
      Refers w₀.map f₀ a c := by
  obtain ⟨t,r⟩ := e.identified h
  rw [t];exact active_film e.atPoint e.sync (t ▸ e.read.toCarries) r h

end Issued
end Pass
end NR15.WP
