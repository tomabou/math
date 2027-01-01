import FastLDMI.Blocking.Dispatch

/-! Replay needs no rescan of a shell for each retained message.
A chosen exit is final exactly when its continuation edge, if
present, leads to a slot outside the retained path. -/
namespace FastLDMI.Blocking.Replay
open LDMI Finset Layers
variable {V E U I : Type} [DecidableEq U] [Fintype U] [DecidableEq V]
    {S B : Finset V} {q : Deck V E U} {L : V → List (ℕ × E)} {n : V → ℕ}
    {c : V} {i : U} {k : ℕ} {Q : Finset U}


def tail (tag : U → Option (V × ℕ)) (out : U → Option U) (mark : U → Bool) (y : U) :=
  match tag y with
  | none => false
  | some _ => match out y with
    | none => true
    | some j => !(mark j)

def flag (Q : Finset U) := fun i => decide (i ∈ Q)

def recover (tag : U → Option (V × ℕ)) (out : U → Option U) (items : U → List I)
    (u : List U) := (u.filter (tail tag out (flag u.toFinset))).flatMap items

def list (m : U → U) (p : List U) := p.flatMap fun i => [i,m i]

def rewind (m : U → U) (p : Track U) := list m p.1 ++ list m p.2

omit [Fintype U] in
theorem lists (m : U → U) (p : List U) :
    (list m p).toFinset = parse m p ∧ (list m p).length = 2*p.length := by
  induction p with
  | nil => simp [list,parse]
  | cons i p ih =>
    unfold list at ih ⊢
    rw [List.flatMap_cons,List.toFinset_append,List.length_append,ih.1,ih.2,parse]
    simp [Nat.mul_succ,add_comm]

omit [Fintype U] in
theorem rewind_spec (m : U → U) (p : Track U) :
    (rewind m p).toFinset = records m p ∧
    (rewind m p).length = 2*(p.1.length+p.2.length) := by
  rw [rewind,List.toFinset_append,List.length_append,(lists m _).1,(lists m _).1,
    (lists m _).2,(lists m _).2,records,Nat.mul_add]
  exact ⟨rfl,rfl⟩

omit [Fintype U] in
theorem distinct (v : List U) (h : v.toFinset.card = v.length) : v.Nodup :=
  (Multiset.toFinset_card_eq_card_iff_nodup (m:=(v : Multiset U))).mp h

variable (r : Deck.Good q S B n L) (a : (q.ladder B n).Closed Q)
include r a

theorem lasts (u : (q.ladder B n).Exit Q c k i) :
    tail q.exitLabel (q.outlet B n) (flag Q) i ↔ k+1 = (q.ladder B n).span Q c := by
  obtain ⟨e,t⟩ := r.leaving u.stage ⟨u.pos,u.eq⟩
  rw [tail,Deck.exitLabel_iff.mpr ⟨e,t⟩]
  have early := u.early a
  have le : (q.ladder B n).span Q c ≤ n c := Ladder.span_le ..
  unfold Deck.defined at t
  by_cases b : k+1 < n c
  · have z : q.outlet B n i = some (q.atStep c (k+1)) := by
      simp [Deck.outlet,t,Deck.next,b]
    have h : q.atStep c (k+1) ∈ Q ↔ k+1 < (q.ladder B n).span Q c :=
      a.atStep ⟨u.stage.1,b⟩
    simp [z,flag,h]
    omega
  have z : q.outlet B n i = none := by simp [Deck.outlet,t,Deck.next,b]
  simp [z]
  omega

theorem final_iff (m : i ∈ Q) :
    tail q.exitLabel (q.outlet B n) (flag Q) i ↔ ∃ c, (q.ladder B n).Last Q c i := by
  refine ⟨fun w => ?_,?_⟩
  · cases t : q.exitLabel i with
    | none => simp [tail,t] at w
    | some u =>
      obtain ⟨c,k⟩ := u
      obtain ⟨_,g⟩ := Deck.exitLabel_iff.mp t
      obtain ⟨u,b,_⟩ := r.exit g
      have s : (q.ladder B n).Exit Q c k i :=
        ⟨⟨u,b⟩,m,(Deck.pick (B:=B) (n:=n) g).1,Deck.head g⟩
      exact ⟨_,_,s,(lasts r a s).mp w⟩
  rintro ⟨_,_,s,e⟩
  exact (lasts r a s).mpr e
end FastLDMI.Blocking.Replay
