import FastLDMI.Blocking.Pipe.Tier.NovelSkip

/-! A streamed replay carrying the refined bill for full-width residuals. -/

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

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
open Spool Conveyor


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

variable {fee₀ fee₁ fee₂ : ℕ}

variable {tree : Lane.Tree I}
variable {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}


def Driven (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (mode : Bool) (b : FullReceiver X Y I K)
    (qs : List (Packet I X K)) (a : FullArrival X Y I K) (U : Finset I) (cost : ℕ) :=
  ∀ F₀, ∃ F₁ cgs da db ys,
    Fragment (cart (inspect (block c.H A) (L \ S) c)) (front b) qs cgs
      (wins a.reply) (front a.final) da ∧
    Fragment (dropB mode A S L c) (F₀,rear b) cgs ys
      (wins a.reply) (F₁,rear a.final) db ∧
    logB a.final = logB b ++ ys ∧
    da.columns ⊆ U ∧ db.columns ⊆ ordinary c a.paid ∧ da.full = 0 ∧
    (db.full ≤ if mode then cost else 0) ∧
    da.ticks + db.ticks ≤ 24*qs.length + 15*a.retained + 3*a.visits ∧
    Headers qs cgs
theorem advance_tight
    (w : Pass (followB mode A S L c) mode c
      (.start ⟨b.forecast,.root j,.stop⟩ (trim (j.start b.tape)))
      (.back b.forecast (trim notice.next) .stop tree.visited)
      sz (j.start b.tape).child.log notice.next.child.log (wins notice.reply)
      notice.paid (budgetB sz notice.visits) fee₀) :
    Pass (followB mode A S L c) mode c
      (rear b) (rear (b.advance (L \ S) j tree notice).final)
      (.item j true :: sz) (logB b) (logB (b.advance (L \ S) j tree notice).final)
      (wins notice.reply) notice.paid (1+(budgetB sz notice.visits+1)) fee₀ := by
  rw [packet_number,trim_start] at w
  have l := w.next (dst:=rear (b.advance (L \ S) j tree notice).final) (by
    cases notice with
    | mk s r p n => cases r <;> intro v
                    · rfl
                    · contradiction)
  have d : logB (b.advance (L \ S) j tree notice).final = notice.next.child.log := by
    cases notice with
    | mk s r p n => cases r <;> rfl
  rw [d]
  exact Pass.peek (p:=ingest b.forecast (trim b.tape)) (u:=.item j true) rfl l
theorem single_driven
    (h : Scheme (L \ S) c.H b.forecast A)
    (z : ∀ tk ∈ sz, honest (L \ S) tk)
    (l : Fragment (cart (inspect (block c.H A) (L \ S) c)) (front b) [j]
      (manifest (toll b.forecast) (.item j skip :: sz)) (wins a.reply) (front a.final) da)
    (g : da.columns ⊆ U) (f : da.full = 0)
    (v : Pass (followB mode A S L c) mode c (rear b) (rear a.final)
      (.item j skip::sz) (logB b) (logB a.final) (wins a.reply) a.paid n₀ f₀)
    (t : da.ticks + n₀ ≤ 24*1 + 15*a.retained + 3*a.visits) :
    Driven A S L c mode b [j] a U f₀ := by
  intro F₀
  obtain ⟨ys,db,r,e,s,w,k⟩ := v
  obtain ⟨F₁,u⟩ := item_drop (F₀:=F₀) h z r
  refine ⟨_,_,_,_,_,l,u,e,g,s,f,k,
    (Nat.add_le_add_left w _).trans t,?_⟩
  intro j' b t m
  simp only [manifest_cons,List.mem_cons,Prod.mk.injEq,Chit.item.injEq] at m
  rcases m with ⟨⟨rfl,_⟩,_⟩|m
  · exact List.mem_singleton_self _
  obtain ⟨w,p,o⟩ := List.mem_map.mp m
  have d : w = .item j' b := congrArg Prod.fst o
  subst w
  exact False.elim (z _ p)

theorem driven_skip (h : Scheme (L \ S) c.H b.forecast A)
    (g : b.gate j.a = b.gate j.b) :
    Driven A S L c mode b [j] (b.skip j) U 0 := by
  obtain ⟨a,l,x,d,v⟩ := sent_skip (A:=block c.H A) (c:=c) (T:=L \ S) (φ:=b.forecast) g
  have r : Pass (followB mode A S L c) mode c (rear b) (rear (b.skip j).final)
      [.item j false] (logB b) (logB (b.skip j).final) false ∅ (1+0) 0 := by
    simp only [rear,logB,Receiver.skip,trim_start,packet_number,wins]
    exact Pass.peek (p:=ingest b.forecast (trim b.tape)) (u:=.item j false)
      rfl (Pass.stay (R:=∅))
  refine single_driven (sz:=[]) (skip:=false) h (by simp) l (by simp [x]) d r ?_
  simp only [List.length_cons,List.length_nil] at v
  omega

theorem Driven.cons (h : Driven A S L c mode b [j] a U fee₀)
    (l : wins a.reply = false)
    (v : Driven A S L c mode a.final qs a' U fee₁) :
    Driven A S L c mode b (j::qs) (a.cont a') U (fee₀ + fee₁) := by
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

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

