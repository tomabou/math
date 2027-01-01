import FastLDMI.Blocking.Pipe.Loaded

/-! Every active face and every suspended parent stores a peer whose full vector was supplied. The next branch receives its pivot before either numerical child is constructed. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

theorem Armed.start (m : φ k ∈ F₀) : Armed T φ F₀ (Lane.start T φ x y k) :=
  ⟨.empty,.members m,m⟩

theorem Armed.first (h : Armed T φ F₀ sl) (m : φ k ∈ F₀) :
    Armed T φ F₀ (Lane.first T φ A sl k) := by
  unfold Lane.first
  split
  · unfold Lane.pair
    split
    · exact ⟨.members m,h.right,h.peer⟩
    exact ⟨h.right,.members m,m⟩
  exact ⟨.empty,.members m,m⟩

theorem Armed.follow (g : Scheme T H φ A) (m : φ k ∈ F₀)
    (s : k ∈ T) (v : U.image φ ⊆ F₀) :
    Armed T φ F₀ (Lane.follow ((Lane.start T φ x y k).Seats ∪ cluster T φ U) x y k) := by
  have r := (Armed.start (x:=x) (y:=y) (T:=T) m).seats.join (.merge v)
  exact ⟨.empty,r,r.pin g (mem_union_left _ (mem_union_right _ (self_fiber s)))⟩

theorem Armed.second (g : Scheme T H φ A) (h : Armed T φ F₀ sl)
    (m : φ k ∈ F₀) (s : k ∈ T) (v : U.image φ ⊆ F₀) :
    Armed T φ F₀ (Lane.second A sl k ((Lane.first T φ A sl k).Seats ∪ cluster T φ U)) := by
  have r := (h.first (A:=A) m).seats.join (.merge v)
  have f := r.pin g (mem_union_left _ (Lane.first_lower (k:=k) (self_fiber s)))
  unfold Lane.second
  split
  · exact ⟨h.left,r,f⟩
  exact ⟨h.right,r,f⟩

def Face.set (T : Finset I) (φ : I → I) (F : Finset I) : Face I X K → Prop
  | .root _ => True
  | .inner l _ => Armed T φ F l

def TrailB.set (T : Finset I) (φ : I → I) (F : Finset I) : TrailB I X K → Prop
  | .stop => True
  | .first f k _ h => f.set T φ F ∧ k ∈ T ∧ φ k ∈ F ∧ h.set T φ F
  | .second f k _ U h => f.set T φ F ∧ k ∈ T ∧ φ k ∈ F ∧ U.image φ ⊆ F ∧ h.set T φ F

def TaskB.set (T F : Finset I) (q : TaskB I X K) :=
  q.face.set T q.φ F ∧ q.tail.set T q.φ F

theorem Face.grow (v : scene.set T φ F₀) (u : F₀ ⊆ F₁) : scene.set T φ F₁ := by
  cases scene with
  | root => trivial
  | inner => exact Armed.mono v u

theorem TrailB.grow (v : trail.set T φ F₀) (u : F₀ ⊆ F₁) : trail.set T φ F₁ := by
  induction trail with
  | stop => trivial
  | first _ _ _ _ ih =>
    obtain ⟨s,t,w,l⟩ := v
    exact ⟨Face.grow s u,t,u w,ih l⟩
  | second _ _ _ _ _ ih =>
    obtain ⟨s,t,w,r,l⟩ := v
    exact ⟨Face.grow s u,t,u w,r.trans u,ih l⟩

theorem TaskB.grow (v : parent.set T F₀) (u : F₀ ⊆ F₁) : parent.set T F₁ :=
  ⟨Face.grow v.1 u,TrailB.grow v.2 u⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
