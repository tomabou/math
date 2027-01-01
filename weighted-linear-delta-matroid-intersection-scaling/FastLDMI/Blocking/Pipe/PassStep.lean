import FastLDMI.Blocking.Pipe.Pass

/-! Elementary moves of the second processor, including an output reply, a delayed ordinary column, an input tag and an optional full transform. -/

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

theorem Pass.nop (e : drv src = .give pause via)
    (h : Pass drv mode c via dst sz o₀ o₁ hit R n₀ f₀) :
    Pass drv mode c src dst sz o₀ o₁ hit R (1+n₀) f₀ := by
  obtain ⟨z,b,w,l,d,g,r⟩ := h
  exact ⟨_,_,Fragment.emit e w,l,by simp [Bill.join,Pulse.bill,pause,d],
    Nat.add_le_add_left g _,by simpa [Bill.join,Pulse.bill,pause]⟩

theorem Pass.peek {u : Chit I X K} {p : Chit I X K → Cursor I X K}
    (e : drv src = .need p)
    (h : Pass drv mode c (p u) dst sz o₀ o₁ hit R n₀ f₀) :
    Pass drv mode c src dst (u::sz) o₀ o₁ hit R (1+n₀) f₀ := by
  obtain ⟨z,b,w,l,d,g,r⟩ := h
  exact ⟨_,_,Fragment.need e w,l,by simp [Bill.join,Bill.tick,d],
    Nat.add_le_add_left g _,by simpa [Bill.join,Bill.tick]⟩

theorem Pass.fetch (e : drv src = .give ⟨none,some (c.base i),false⟩ via)
    (h : Pass drv mode c via dst sz o₀ o₁ hit R n₀ f₀) (v : i ∈ c.H) :
    Pass drv mode c src dst sz o₀ o₁ hit (insert i R) (1+n₀) f₀ := by
  obtain ⟨z,b,w,l,d,g,r⟩ := h
  refine ⟨_,_,Fragment.emit e w,l,?_,Nat.add_le_add_left g _,by simpa [Bill.join,Pulse.bill]⟩
  exact union_subset (singleton_subset_iff.mpr
    (mem_image_of_mem _ (mem_inter.mpr ⟨mem_insert_self _ _,v⟩)))
      (d.trans (ordinary_mono c (subset_insert ..)))

theorem Pass.combine {a : K} (e : drv src = .give (spend mode a) via)
    (h : Pass drv mode c via dst sz o₀ o₁ hit R n₀ f₀) :
    Pass drv mode c src dst sz o₀ o₁ hit R (1+n₀) ((decide (a ≠ 0)).toNat+f₀) := by
  obtain ⟨z,b,w,l,d,g,r⟩ := h
  refine ⟨_,_,Fragment.emit e w,l,by simp [Bill.join,Pulse.bill,spend,d],Nat.add_le_add_left g _,?_⟩
  cases mode <;> simp [Bill.join,Pulse.bill,spend] at r ⊢ <;> omega

theorem Pass.send {j : Mail X I K} (e : drv src = .give ⟨some j,none,false⟩ via) :
    Pass drv mode c src via [] o₀ (o₀ ++ [j]) hit R 1 0 := by
  cases hit with
  | false =>
    exact ⟨_,_,Fragment.emit e (show Fragment drv via [] [] false via Bill.empty from Ride.stay),
      rfl,by simp [Bill.join,Pulse.bill,Bill.empty],le_rfl,by simp [Bill.empty,Bill.join,Pulse.bill]⟩
  | true =>
    exact ⟨_,_,Row.hit e rfl,rfl,empty_subset _,le_rfl,by simp [Pulse.bill]⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
