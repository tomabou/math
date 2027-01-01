import FastLDMI.Blocking.Tower

/-!
The recursive comparison. A level has one retry for each possible
colour merge and one terminal pass. The proof below the interpreter
will exclude exhaustion on every input with initially valid colours.
-/

namespace FastLDMI.Blocking.Root
open MM

abbrev Answer {n : ℕ} (s : Shape n) := Result (s.Labels × Option s.Path)
abbrev Query {n : ℕ} (s : Shape n) := s.Labels → Duo n → Answer s

namespace Compare
open Term
variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ} {s : Shape m}

def endpoints : Term K (Flags n × Duo n) Bool :=
  ((fst.get snd.left).both (fst.get snd.right)).both (snd.left.neq snd.right)

theorem endpoints_val (l : Flags n) (u : Duo n) :
    (endpoints (K := K)).val (l,u) = true ↔ l u.1 ∧ l u.2 ∧ u.1 ≠ u.2 := by
  simp [endpoints,both,Term.get,neq,fst,snd,left,right,pipe,and_assoc]

theorem endpoints_work : (endpoints (K := K) (n := n)).work = 34 := rfl

def start (K : Type) [Field K] [DecidableEq K] (l : Flags n) (u : Duo n) :
    Answer (.base n) :=
  let x := (endpoints (K := K)).run (l,u)
  ⟨((), if x.value then some () else none),1+2+x.cost+1+1+1+2⟩

/-- The only call supplied to `layer` in `search` is the same comparison
on the strictly smaller tower. The nonrecursive charges account for the
fuel guard, reading live/label/row references and endpoints, branching
on option tags, setting up calls and allocating output tuple slots. -/
def layer (lower : Query s) (l : Flags m) (b : Buffer K m n k) (u : Duo n) :
    ℕ → (s.Labels × Colours m) → Answer (s.step n)
  | 0,c => ⟨(c,none),1+1+2⟩
  | r+1,c =>
    let x := Probe.rows b l c.2 u.1 u.2
    match x.value with
    | none => ⟨(c,none),1+2+5+x.cost+1+1+2⟩
    | some pair =>
      let z := lower c.1 pair
      match z.value.2 with
      | some path =>
        ⟨((z.value.1,c.2),some (path,pair)),1+2+5+x.cost+1+1+3+z.cost+2+1+3+2+1+2+2⟩
      | none =>
        let j := (Probe.joinCode (K := K)).run (c.2,pair)
        let t := layer lower l b u r (z.value.1,j.value)
        ⟨t.value,1+2+5+x.cost+1+1+3+z.cost+2+1+3+j.cost+1+2+1+t.cost⟩

def search : {n : ℕ} → {s : Shape n} → Deck K k s → Query s
  | _,_,.base l,_,u => start K l u
  | _,_,@Deck.step _ _ m _ _ d b _ _,c,u =>
      layer (search d) d.flags b u (m+1) c

end Compare
end FastLDMI.Blocking.Root
