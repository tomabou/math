import FastLDMI.Blocking.Pipe.Guarded

/-! Composition of delivered forecast channels over any first-success prefix. -/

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

theorem Carried.cons (h : Carried A S L c mode b [j] a U)
    (l : wins a.reply = false)
    (v : Carried A S L c mode a.final qs a' U) :
    Carried A S L c mode b (j::qs) (a.cont a') U := by
  intro F
  obtain ⟨f,x₁,d₁,c₁,q₁,k,u,g,n,r,z,t,s,ha⟩ := h F
  obtain ⟨f',x₂,d₂,c₂,q₂,j,v,w,m,y,e,p,o,hb⟩ := v f
  rw [l] at k u
  refine ⟨_,_,_,_,_,Ride.more k j,Ride.more u v,?_,union_subset n m,?_,?_,?_,?_,?_⟩
  · simp only [Arrival.cont,w,g,List.append_assoc]
  · exact union_subset (r.trans (ordinary_mono c subset_union_left))
      (y.trans (ordinary_mono c subset_union_right))
  · simp [Bill.join,z,e]
  · cases mode <;> simp [Bill.join,Arrival.cont] at t p ⊢ <;> omega
  · simp only [List.length_cons,List.length_nil,Arrival.cont,Bill.join] at s o ⊢
    omega
  intro i b t h
  rcases List.mem_append.mp h with k|k
  · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp (ha _ _ _ k)))
  exact List.mem_cons_of_mem _ (hb _ _ _ k)

theorem carry_one (h : Keeps A (L \ S) c b.forecast U)
    (v : Receive A S L c (logged sink) b j a)
    (f : Covered c.base (L \ S) U a.paid) (mode : Bool) :
    Carried A S L c mode b [j] a U := by
  cases v with
  | skip g => exact on_skip h.1 g
  | call g z v => exact on_call h g z (project_compare v mode .stop) f

theorem carried (h : Keeps A (L \ S) c b.forecast U)
    (v : Stream A S L c (logged sink) b qs rs a)
    (f : Covered c.base (L \ S) U a.paid) (mode : Bool) :
    Carried A S L c mode b qs a U := by
  induction v with
  | nil =>
    intro F
    exact ⟨_,_,_,_,_,Ride.stay,Ride.stay,(List.append_nil _).symm,
      empty_subset _,empty_subset _,rfl,by simp [Bill.empty],le_rfl,by simp [Headers]⟩
  | win z => exact carry_one h z f mode
  | @more b j a W qs ys q₀ x r y ih =>
    have w : wins a.reply = false := by rw [r];rfl
    have p := carry_one h x (fun _ m => f _ (mem_union_left _ m)) mode
    have l := (solo h x (fun _ m => f _ (mem_union_left _ m)) mode).2 w
    exact p.cons w (ih l (fun _ m => f _ (mem_union_right _ m)))

theorem Carried.rows (h : Carried A S L c mode b qs a U)
    (z : logB b = []) (w : wins a.reply = hit)
    (f : ordinary c a.paid ⊆ U) :
    ∃ cgs da db,
      Row (cart (inspect (block c.H A) (L \ S) c)) (front b) qs cgs hit da ∧
      Row (dropB mode A S L c) (∅,rear b) cgs (logB a.final) hit db ∧
      Headers qs cgs ∧
      Moderated mode U (da.join db) (24*qs.length + 15*a.retained + 3*a.visits)
        a.retained := by
  obtain ⟨F,Z,_,_,_,l,k,g,n,r,v,d,t,m⟩ := h ∅
  rw [z,List.nil_append] at g
  rw [g,←w]
  generalize wins a.reply = won at l k ⊢
  refine ⟨Z,_,_,?_,?_,m,union_subset n (r.trans f),t,by simpa [Bill.join,v]⟩
  · cases won with
    | true => exact l
    | false => exact Ride.endAt l (f:=.notify a.final.forecast a.final.gate) rfl
  cases won with
  | true => exact k
  | false =>
    exact Ride.endAt k
      (f:=fun z => (grant c (L \ S) F z,ingest a.final.forecast (trim a.final.tape) z.1)) rfl

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
