import FastLDMI.Blocking.DirectoryRun
import FastLDMI.Blocking.DeckEdge

/-! Each outgoing address is obtained by a single bounded dictionary
access. The only domain comparisons are on the stage number, a
membership bit and the local visibility tag. -/
namespace FastLDMI.Blocking.Deck
variable {V E U : Type} {q : Deck V E U} {c : V} {k : ℕ} {i : U}

def exitLabel (q : Deck V E U) (i : U) : Option (V × ℕ) :=
  match q.read i with
  | some ((c,.out k _),false) => some (c,k)
  | _ => none

theorem exitLabel_iff : q.exitLabel i = some (c,k) ↔ ∃ e, q.defined c (.out k e) i := by
  unfold exitLabel defined
  rcases q.read i with _|⟨⟨x,_|t|⟨t,e⟩⟩,b⟩
  · simp
  all_goals cases b <;> simp

end FastLDMI.Blocking.Deck

namespace FastLDMI.Blocking.Emit.Dir
open LDMI MM Sparse
variable {V U E K : Type} [DecidableEq V] [Field K] [DecidableEq K] {m n d : ℕ}


def pass (r : Row V E) (B : Finset V) (n : V → ℕ) : Result (Option (V × ℕ × Bool)) :=
  match r with
  | some ((c,.source),false) =>
    if c ∈ B ∧ 0 < n c then ⟨some (c,0,false),2+2+2+2+(1+1+1+1+1)+2+4+2⟩
    else ⟨none,2+2+2+2+(1+1+1+1+1)+1⟩
  | some ((c,.out k _),true) => ⟨some (c,k,true),2+2+2+2+1+1+4+2⟩
  | some ((c,.out k _),false) =>
    if k+1 < n c then ⟨some (c,k+1,false),2+2+2+2+1+(1+1+1+1)+1+4+2⟩
    else ⟨none,2+2+2+2+1+(1+1+1+1)+1⟩
  | none => ⟨none,2+1⟩
  | _ => ⟨none,2+2+2+2+1⟩

theorem pass_spec (r : Row V E) (B : Finset V) (n : V → ℕ) :
    (pass r B n).value = Deck.next r B n ∧ (pass r B n).cost ≤ 22 := by
  rcases r with _|⟨⟨c,_|k|⟨k,e⟩⟩,b⟩
  · exact ⟨rfl,of_decide_eq_true rfl⟩
  all_goals cases b <;> simp only [pass,Deck.next] <;>
    first | exact ⟨trivial,of_decide_eq_true rfl⟩ | split <;> exact ⟨rfl,of_decide_eq_true rfl⟩

def door (e : V ≃ Fin d) (s : Image V E m) (c : V) (k : ℕ) : Result (Deck.Addr m) :=
  let g := get e m s.dir c (k+1)
  match g.value with
  | none => ⟨Deck.blank m,1+5+g.cost+2+1+1⟩
  | some i => ⟨i,1+5+g.cost+2+1⟩

def send (e : V ≃ Fin d) (s : Image V E m) (B : Finset V) (n : V → ℕ) (i : Deck.Addr m) :
    Result (Option (Deck.Addr m)) :=
  let p := pass (s.read i) B n
  match p.value with
  | none => ⟨none,1+1+3+p.cost+2+1⟩
  | some (c,k,b) =>
    let g := door e s c k
    if b then ⟨some (s.mate g.value),1+1+3+p.cost+2+5+4+g.cost+1+1+1+2⟩
    else ⟨some g.value,1+1+3+p.cost+2+5+4+g.cost+1+2⟩

omit [DecidableEq V] in
theorem door_spec (e : V ≃ Fin d) (s : Image V E m)
    (h : Fits m s.dir) (c : V) (k : ℕ) :
    (door e s c k).value = s.model.atStep c k ∧
    (door e s c k).cost ≤ priceAt m d + 10 := by
  have := get_le e m s.dir c (k+1)
  simp only [door,get_value e h,Image.model]
  cases s.dir (c,k+1) <;> exact ⟨rfl,by simp only; omega⟩

theorem send_spec (e : V ≃ Fin d) (s : Image V E m) (h : Fits m s.dir)
    (B : Finset V) (n : V → ℕ) (i : Deck.Addr m) :
    (send e s B n i).value = s.model.outlet B n i ∧ (send e s B n i).cost ≤ 2*priceAt m d := by
  obtain ⟨a,b⟩ := pass_spec (s.read i) B n
  have f := price_pos m d
  simp only [send,a,Deck.outlet,show s.model.read = s.read from rfl]
  cases q : Deck.next (s.read i) B n with
  | none => exact ⟨rfl,by simp only; omega⟩
  | some x =>
    obtain ⟨c,k,v⟩ := x
    obtain ⟨p,t⟩ := door_spec e s h c k
    cases v <;> simp only [p,Bool.false_eq_true,if_true,if_false,Option.map_some] <;>
      exact ⟨by trivial,by omega⟩

def lastTag (r : Row V E) : Result (Option (V × ℕ)) :=
  match r with
  | some ((c,.out k _),false) => ⟨some (c,k),2+2+2+2+1+2+2⟩
  | none => ⟨none,2+1⟩
  | _ => ⟨none,2+2+2+2+1⟩

omit [DecidableEq V] in
theorem lastTag_spec (q : Deck V E U) (i : U) :
    (lastTag (q.read i)).value = q.exitLabel i ∧
    (lastTag (q.read i)).cost ≤ 13 := by
  unfold Deck.exitLabel
  rcases q.read i with _|⟨⟨c,_|k|⟨k,e⟩⟩,b⟩
  · exact ⟨rfl,of_decide_eq_true rfl⟩
  all_goals cases b <;> exact ⟨rfl,of_decide_eq_true rfl⟩
end FastLDMI.Blocking.Emit.Dir
