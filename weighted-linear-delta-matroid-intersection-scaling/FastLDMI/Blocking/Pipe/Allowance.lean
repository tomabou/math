import FastLDMI.Blocking.Pipe.BurstRange

/-! An input call may supply too little work or a speculative extension past the first true success. No extension is permitted when the whole ideal tape is a sequence of losses. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

def Fits (win : Bool) (known supplied : List A) :=
  (∃ tail, known = supplied ++ tail) ∨ win = true ∧ (∃ tail, supplied = known ++ tail)

theorem Fits.nil (win : Bool) (known : List A) : Fits win known [] := .inl ⟨_,rfl⟩

theorem Fits.self (win : Bool) (known : List A) : Fits win known known := .inl ⟨[],by simp⟩

theorem Fits.empty (h : Fits win [] us) (e : win = false) : us = [] := by
  rcases h with ⟨t,r⟩|⟨q,_⟩
  · exact (List.append_eq_nil_iff.mp r.symm).1
  rw [q] at e; contradiction

theorem Fits.cons {a b : A} (h : Fits win (a::xs) (b::us)) :
    a = b ∧ Fits win xs us := by
  unfold Fits at *
  simp only [List.cons_append,List.cons.injEq] at h
  rcases h with ⟨t,q,r⟩|⟨q,t,r,d⟩
  · exact ⟨q,.inl ⟨_,r⟩⟩
  exact ⟨r.symm,.inr ⟨q,_,d⟩⟩

theorem Fits.extended (e : win = true) (h : ∃ tail, us = xs ++ tail) :
    Fits win xs us := .inr ⟨e,h⟩

def Continue (p : Driver I A O S) (t : S) (xs us vs : List A)
    (ys zs : List O) (win : Bool) (a b : Bill I) :=
  ∃ old rem out d, us = old ++ vs ∧ xs = old ++ rem ∧ ys = zs ++ out ∧
    a = b.join d ∧ Row p t rem out win d ∧ Fits win rem vs

def Finish (xs us : List A) (ys zs : List O) (win : Bool) :=
  win = true ∧ (∃ tail, us = xs ++ tail) ∧ (∃ tail, zs = ys ++ tail)

end FastLDMI.Blocking.Route.Pipe.Spool
