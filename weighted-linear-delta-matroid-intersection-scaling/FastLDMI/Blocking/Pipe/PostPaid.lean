import FastLDMI.Blocking.Pipe.PrePaid

/-! Postponed names on outgoing requests. A spare cannot be mistaken for an ordinary label in the sending or receiving slab. -/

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

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

theorem post_paid (o : Layout c T n μ)
    (u : Outbound c.ord A (T \ c.H) (U \ c.H) n₀ (journal sink) Journal.meter J₀)
    (p : Portable c.ord (T \ c.H) μ (journal sink) J₀)
    (v : J₀.seen a₁ x) (e : invoice c T a₁ = some i) : i ∈ U := by
  obtain ⟨w,rfl⟩ := invoice_some e
  have m : c.ord i ∈ (T \ c.H).image c.ord :=
    (p _ _ v).resolve_right (fun f => o.free _ f (mem_image_of_mem _ w))
  obtain ⟨Z,_,d,r,_⟩ := u
  obtain ⟨j,l,h,_⟩ := (r _ _ v).resolve_left (fun f => disjoint_left.mp d f m)
  obtain rfl := o.order.injective h
  exact (mem_sdiff.mp l).1

theorem paid_exit (o : Layout c T n μ)
    (u : Outbound c.ord A (T \ c.H) (U \ c.H) n₀ (journal sink) Journal.meter J₀)
    (p : Portable c.ord (T \ c.H) μ (journal sink) J₀) :
    demands (postA c T) J₀.log ⊆ U ∧ demands (postB c T) J₀.log ⊆ U := by
  constructor
  · refine demands_subset ?_
    intro z m i e
    unfold postA at e
    cases l : z.tag with
    | none => rw [l] at e;contradiction
    | some a =>
      rw [l] at e
      exact post_paid o u p (a₁:=a) (x:=z.x) ⟨z,m,.inr ⟨l,rfl⟩⟩ e
  exact demands_subset (fun z m _ e =>
    post_paid o u p (a₁:=z.anchor) (x:=z.y) ⟨z,m,.inl ⟨rfl,rfl⟩⟩ e)

variable {Y₁ : Type} {s : Y₁} {A₁ O : Type} {w : Assembly I O}
    {xs : List A₁} {ys : List O} {drv' : Spool.Driver I A₁ O Y₁}

def deliver (x y : O → Option I) (w : Assembly I O) :=
  mount (prefetch x) none (mount (prefetch y) none w)

def dualfee (x y : O → Option I) (xs : List O) :=
  (prefee x xs).join (prefee y xs)

theorem deliver_test {x y : O → Option I} (h : Test w ys hit db)
    (v : hit = true → ys ≠ []) :
    Test (deliver x y w) ys hit ((dualfee x y ys).join db) := by
  rw [dualfee,Bill.assoc]
  exact mount_test (prefetch_row _ v) (mount_test (prefetch_row _ v) h)

theorem dualfee_price {x y : O → Option I}
    (h : demands x ys ⊆ U ∧ demands y ys ⊆ U) :
    Moderated mode U (dualfee x y ys) (4*ys.length) 0 := by
  exact ⟨union_subset h.1 h.2,by simp only [dualfee,Bill.join,prefee];omega,
    by simp [dualfee,Bill.join,prefee]⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
