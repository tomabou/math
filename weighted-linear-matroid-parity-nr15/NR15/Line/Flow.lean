import NR15.Line.Point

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

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

def Point.change (w : Point M Y) (r : Reply F) : Point M Y := {w with out := r}

theorem At.output (e : At J g box root L w₀) (v : M.Desk root W w₀.map r₀) :
    At J g box root W (w₀.change r₀) := ⟨e.ok,e.dir,v⟩

namespace Lab
variable (h₀ : Lab J g chan box tariff)
include h₀

theorem postStep (e : At J g box root L w₀) (act₀ : Action F)
    (deck : Deck F) (l : List (Job F)) :
    ∃ r, March sens J tariff chan box deck w₀ (post (WP.push act₀) :: l) (w₀.change r) l 1 ∧
      At J g box root (L ++ [act₀]) (w₀.change r) := by
  obtain ⟨r,t,m⟩ := (h₀.port.passive e.ok).insert e.desk act₀
  exact ⟨r,Runs.emit (i:=0) (j:=0) rfl rfl t,e.output m⟩

theorem backStep (e : At J g box root (L ++ [act₀]) w₀)
    (deck : Deck F) (l : List (Job F)) :
    ∃ r, March sens J tariff chan box deck w₀ (back F :: l) (w₀.change r) l 1 ∧
      At J g box root L (w₀.change r) := by
  obtain ⟨r,t,m⟩ := (h₀.port.passive e.ok).erase e.desk
  exact ⟨r,Runs.emit (i:=0) (j:=0) rfl rfl t,e.output m⟩

theorem rewind {act₁ : Action F} (e : At J g box root (L ++ [act₀] ++ [act₁]) w₀)
    (deck : Deck F) (l : List (Job F)) :
    ∃ r, March sens J tariff chan box deck w₀ (back F :: back F :: l) (w₀.change r) l 2 ∧
      At J g box root L (w₀.change r) := by
  obtain ⟨r,t,m⟩ := h₀.backStep e deck (back F :: l)
  obtain ⟨s,v,u⟩ := h₀.backStep m deck l
  exact ⟨s,t.chain v h₀.port.laws,u⟩

theorem sameStep (v : same J.cfg.tall w₀.row f₀ f₁) (l : List (Job F)) (deck : Deck F) :
    March sens J tariff chan box deck w₀ (testPair f₀ f₁ :: l) w₀ l 1 := by
  refine Runs.internal (i:=0) ?_ h₀.port.laws
  change send (w₀.state J deck) f₀ f₁ _ = _
  unfold send
  split
  · rfl
  next n => exact (n v).elim

theorem diffStep (v : ¬same J.cfg.tall w₀.row f₀ f₁)
    {dst : Z × Hub F} (t : chan (w₀.hub box) [Back.query f₀ f₁] dst k)
    (l : List (Job F)) (deck : Deck F) :
    Runs (robot sens) tariff chan (w₀.state J deck) (testPair f₀ f₁ :: l) (w₀.hub box)
      (update (w₀.state J deck) (publish J.cfg.tall w₀.row f₀ f₁)) l dst (1+k) := by
  refine Runs.emit (i:=0) ?_ rfl t
  change send (w₀.state J deck) f₀ f₁ _ = _
  unfold send
  split
  next n => exact (v n).elim
  · rfl
end Lab

end Line
end NR15.WP
