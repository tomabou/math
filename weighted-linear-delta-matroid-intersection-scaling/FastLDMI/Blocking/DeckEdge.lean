import FastLDMI.Blocking.Deck

/-! One scalar outgoing edge test per local address. -/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} [DecidableEq U] [Fintype U]
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}


namespace Deck

variable {q : Deck V E U} {b : Bool}


variable [DecidableEq V]

def next (origin : Option (Slot V E × Bool)) (B : Finset V) (n : V → ℕ) :
    Option (V × ℕ × Bool) :=
  match origin with
  | some ((c,.source),false) => if c ∈ B ∧ 0 < n c then some (c,0,false) else none
  | some ((c,.out k _),true) => some (c,k,true)
  | some ((c,.out k _),false) => if k+1 < n c then some (c,k+1,false) else none
  | _ => none

def outlet (q : Deck V E U) (B : Finset V) (n : V → ℕ) (i : U) : Option U :=
  (next (q.read i) B n).map fun p =>
    if p.2.2 then q.mate (q.atStep p.1 p.2.1) else q.atStep p.1 p.2.1


namespace Good

variable (r : Good q S B n L)
include r


omit [DecidableEq U] in
theorem hit (a : (q.ladder B n).arrow q.mate i j) : q.outlet B n i = some j := by
  rcases a with ⟨y,m,rfl,rfl⟩|⟨c,k,s,t,rfl⟩
  · obtain ⟨c,k,_,w⟩ := y_iff.mp m
    change q.outlet B n (q.mate y) = some (q.mate (q.selector.head y))
    rw [head w,outlet,r.flip (show q.read y = _ from w)]
    rfl
  cases k with
  | zero =>
    have h := r.origin.mp (show q.origin c = some i from t)
    have v : c ∈ B ∧ 0 < n c := s
    simp [outlet,show q.read i = _ from h,next,v.1,v.2,ladder]
  | succ k =>
    obtain ⟨_,b⟩ := r.leaving (s.early (Nat.le_succ _)) t
    have g : k+1 < n c := s.2
    simp [outlet,show q.read i = _ from b,next,g,ladder]

omit [DecidableEq U] in
theorem exact_hit (h : q.outlet B n i = some j) :
    (q.ladder B n).arrow q.mate i j := by
  unfold outlet at h
  cases u : q.read i with
  | none => simp [u,next] at h
  | some p =>
    rcases p with ⟨⟨c,_|k|⟨k,e⟩⟩,b⟩
    · cases b with
      | false =>
        by_cases a : c ∈ B ∧ 0 < n c
        · simp [u,next,a.1,a.2] at h
          exact .inr ⟨c,0,a,r.origin.mpr u,h.symm⟩
        simp [u,next,a] at h
      | true => simp [u,next] at h
    · cases b <;> simp [u,next] at h
    cases b with
    | false =>
      by_cases a : k+1 < n c
      · simp [u,next,a] at h
        exact .inr ⟨c,k+1,⟨(r.exit u).1,a⟩,pick u,h.symm⟩
      simp [u,next,a] at h
    | true =>
      simp [u,next] at h
      have w : q.defined c (.out k e) (q.mate i) := r.flip u
      exact .inl ⟨q.mate i,y_iff.mpr ⟨_,_,_,w⟩,(r.invol i).symm,
        h.symm.trans (congrArg q.mate (head w).symm)⟩

omit [DecidableEq U] in
theorem arrow_iff : (q.ladder B n).arrow q.mate i j ↔ q.outlet B n i = some j :=
  ⟨fun a => r.hit a, fun h => r.exact_hit h⟩

end Good
end Deck
end
end FastLDMI.Blocking
