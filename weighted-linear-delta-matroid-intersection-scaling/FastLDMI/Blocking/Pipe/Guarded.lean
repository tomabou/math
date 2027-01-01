import FastLDMI.Blocking.Pipe.SentA

/-! One packet receives its deterministic column credit before the following packet may consume the channel. -/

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

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

theorem single_paid
    (h : Scheme (L \ S) c.H b.forecast A)
    (z : ∀ tk ∈ sz, honest (L \ S) tk)
    (l : Fragment (cart (inspect (block c.H A) (L \ S) c)) (front b) [j]
      (manifest (toll b.forecast) (.item j skip :: sz)) (wins a.reply) (front a.final) da)
    (g : da.columns ⊆ U) (f : da.full = 0)
    (v : Pass (followB mode A S L c) mode c (rear b) (rear a.final)
      (.item j skip::sz) (logB b) (logB a.final) (wins a.reply) a.paid n₀ f₀)
    (q : f₀ ≤ a.retained)
    (t : da.ticks + n₀ ≤ 24*1 + 15*a.retained + 3*a.visits) :
    Carried A S L c mode b [j] a U := by
  intro F₀
  obtain ⟨ys,db,r,e,s,w,k⟩ := v
  obtain ⟨F₁,u⟩ := item_drop (F₀:=F₀) h z r
  refine ⟨_,_,_,_,_,l,u,e,g,s,f,k.trans (by split <;> omega),
    (Nat.add_le_add_left w _).trans t,?_⟩
  intro j' b t m
  simp only [manifest_cons,List.mem_cons,Prod.mk.injEq,Chit.item.injEq] at m
  rcases m with ⟨⟨rfl,_⟩,_⟩|m
  · exact List.mem_singleton_self _
  obtain ⟨w,p,o⟩ := List.mem_map.mp m
  have d : w = .item j' b := congrArg Prod.fst o
  subst w
  exact False.elim (z _ p)

theorem on_skip (h : Scheme (L \ S) c.H b.forecast A)
    (g : b.gate j.a = b.gate j.b) :
    Carried A S L c mode b [j] (b.skip j) U := by
  obtain ⟨a,l,x,d,v⟩ := sent_skip (A:=block c.H A) (c:=c) (T:=L \ S) (φ:=b.forecast) g
  have r : Pass (followB mode A S L c) mode c (rear b) (rear (b.skip j).final)
      [.item j false] (logB b) (logB (b.skip j).final) false ∅ (1+0) 0 := by
    simp only [rear,logB,Receiver.skip,trim_start,packet_number,wins]
    exact Pass.peek (p:=ingest b.forecast (trim b.tape)) (u:=.item j false)
      rfl (Pass.stay (R:=∅))
  refine single_paid (sz:=[]) (skip:=false) h (by simp) l (by simp [x]) d r le_rfl ?_
  simp only [List.length_cons,List.length_nil] at v
  omega

theorem on_call (h : Keeps A (L \ S) c b.forecast U)
    (g : b.gate j.a ≠ b.gate j.b)
    (z : Lane.Ask c.row (L \ S) c.H b.forecast A j.x j.y tree
      (cluster (L \ S) b.forecast tree.visited))
    (v : Turn (followB mode A S L c) mode c
      ⟨b.forecast,.root j,.stop⟩ (j.start b.tape) tree notice)
    (r : Covered c.base (L \ S) U notice.paid) :
    Carried A S L c mode b [j] (b.advance (L \ S) j tree notice) U := by
  obtain ⟨sz,s,k⟩ := v
  have u := z.here h.1
  obtain ⟨d,l⟩ := s.bound (z.distinct h.1)
  have o := sent_active g (echo_ask h.1 z) s
  obtain ⟨a,j₀,i,a₀,a₁⟩ := advance_cart (A:=A) (b:=b) (notice:=notice) o
  have b₀ := advance_rear (b:=b) (j:=j) (notice:=notice) (tree:=tree) k
  refine single_paid h.1 (s.honest (u.trans h.1.later)) j₀ ?_ a₀ b₀ d ?_
  · rw [i,item_free];exact l.trans (kept h r u)
  change a.ticks + (1+(budgetB sz notice.visits+1)) ≤
    24*1 + 15*part tree notice.paid + 3*notice.visits
  rw [List.length_cons] at a₁
  unfold budgetB
  omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
