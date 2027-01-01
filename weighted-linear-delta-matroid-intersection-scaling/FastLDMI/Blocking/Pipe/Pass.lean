import FastLDMI.Blocking.Pipe.DriverB

/-! Local bounds and serial consistency for a projected fragment. The log difference, input tags, tick bound and new columns refer to a single fragment of the same driver. -/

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

def ordinary (c : Machine I X) (R : Finset I) := (R ∩ c.H).image c.base

theorem ordinary_mono (c : Machine I X) (u : U ⊆ R) : ordinary c U ⊆ ordinary c R :=
  image_mono _ (inter_subset_inter u (Subset.refl _))

def Pass (drv : DriveB I X K) (mode : Bool) (c : Machine I X)
    (src dst : Cursor I X K) (sz : List (Chit I X K))
    (o₀ o₁ : List (Mail X I K)) (hit : Bool) (R : Finset I) (n f : ℕ) :=
  ∃ zs b, Fragment drv src sz zs hit dst b ∧
    o₁ = o₀ ++ zs ∧ b.columns ⊆ ordinary c R ∧ b.ticks ≤ n ∧
    b.full ≤ if mode then f else 0

theorem Pass.relax (h : Pass drv mode c src dst sz o₀ o₁ hit U n₀ f₀)
    (u : U ⊆ R) (t : n₀ ≤ n₁) (f : f₀ ≤ f₁) :
    Pass drv mode c src dst sz o₀ o₁ hit R n₁ f₁ := by
  obtain ⟨z,b,w,e,d,g,l⟩ := h
  exact ⟨z,b,w,e,d.trans (ordinary_mono c u),g.trans t,l.trans (by split <;> omega)⟩

theorem Pass.full (h : Pass drv mode c src dst sz o₀ o₁ true U n₀ f₀)
    (t : Cursor I X K) : Pass drv mode c src t sz o₀ o₁ true U n₀ f₀ := by
  simpa [Pass] using h

theorem Pass.cont (h : Pass drv mode c src via sz₁ o₀ o₁ false U n₀ f₀)
    (k : Pass drv mode c via dst sz₂ o₁ o₂ hit V n₁ f₁) :
    Pass drv mode c src dst (sz₁++sz₂) o₀ o₂ hit (U ∪ V) (n₀+n₁) (f₀+f₁) := by
  obtain ⟨y,a,p,e,d,g,l⟩ := h
  obtain ⟨z,b,q,r,s,j,m⟩ := k
  refine ⟨_,_,Ride.more p q,by rw [r,e,List.append_assoc],
    union_subset (d.trans (ordinary_mono c subset_union_left))
      (s.trans (ordinary_mono c subset_union_right)),Nat.add_le_add g j,?_⟩
  simp only [Bill.join]
  cases mode <;> simp only [Bool.false_eq_true,if_false,if_true] at l m ⊢ <;> omega

theorem Pass.stay : Pass drv mode c src src [] o₀ o₀ false R 0 0 :=
  ⟨[],_,Ride.stay,(List.append_nil _).symm,empty_subset _,le_rfl,by simp [Bill.empty]⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
