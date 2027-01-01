import FastLDMI.Blocking.Pipe.Progress

/-! Reassemble a resumed invocation with its original chronological input and exactly the union of the charged columns. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

variable {root : Tower I A S} {child : Tower I O Y}
    {u v : Y} {w : Bool} {kind : Bill I}

variable {tr : Pure I O Y} {eng : Engine I O Y} {k : ℕ}
    {rem old news : List A} {tail : List O} {δ γ ρ : Bill I}

theorem Result.again
    (q : Burst p L cap C s us t vs zs true δ)
    (z : eng u zs (δ.stock C) v false γ n)
    (e : xs = old ++ rem) (f : us = old ++ vs)
    (h : Result (Link p tr) (Push L cap p eng) L cap (k+1)
      (t,v) rem vs win ρ ((δ.join γ).stock C)) :
    Result (Link p tr) (Push L cap p eng) L cap (k+1)
      (s,u) xs us win ((δ.join γ).join ρ) C := by
  rcases h with ⟨w,⟨a,b⟩,_,_,_,d,h,g⟩|⟨_,_,_,a,_,d,b,c,t,w⟩
  · refine .inl ⟨w,⟨a,by rw [f,b,e,List.append_assoc]⟩,_,_,_,.again q z d,union_subset_union (Subset.refl _) h,?_⟩
    rw [Bill.gas_join,Bill.gas_join L C (δ.join γ) ρ]
    omega
  exact .inr ⟨_,_,_,_,_,.again q z d,by rw [f,e,b,List.append_assoc],
    by simp only [c,Bill.assoc],t,w⟩

theorem Result.idle
    (q : Burst p L cap C s us t vs zs false δ)
    (z : eng u zs (δ.stock C) v false γ n)
    (e : xs = old ++ rem) (f : us = old ++ vs)
    (l : Row p t rem tail win a) (o : tr v tail win b) (idle : tail = [] → b = .empty) :
    Result (Link p tr) (Push L cap p eng) L cap (k+1)
      (s,u) xs us win ((δ.join γ).join (a.join b)) C := by
  obtain ⟨w,f₀,r⟩ := q.quiet
  refine .inr ⟨_,_,_,_,_,.idle q z,by rw [f,w,List.append_nil,e],rfl,.through l o,?_,?_⟩
  · intro d y
    subst rem
    rw [(l.waits r).2.1] at d
    contradiction
  intro y;subst rem
  obtain ⟨e,_,w⟩ := l.waits r
  rw [w,idle e,Bill.empty_join]

theorem Bill.shuffle (a b c d : Bill I) :
    (a.join b).join (c.join d) = (a.join c).join (b.join d) := by
  rw [assoc,assoc,←assoc b,comm b c,assoc]

end FastLDMI.Blocking.Route.Pipe.Spool
