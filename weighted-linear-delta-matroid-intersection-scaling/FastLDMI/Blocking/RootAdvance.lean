import FastLDMI.Blocking.Mass
import FastLDMI.Blocking.RefreshCost
import FastLDMI.Blocking.BufferWork

/-! Advance all the current cursors, inserting the next buffered
rank-two corrections before refreshing the live flags. -/
namespace FastLDMI.Blocking.Root.Deck
open MM Term

variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ} {s : Shape n}
    {d : Deck K k s} {c : s.Labels} {u : Duo n} {a : s.Path}

def delete : Term K (Flags n × Duo n) (Flags n) :=
  tab (((fst.up.get snd).both (snd.neq snd.left.up)).both (snd.neq snd.right.up))

theorem delete_work : (delete (K:=K) (n:=n)).work = 4+n*39 := by
  simp only [delete,tab,Term.get,both,neq,up,left,right,fst,snd,pipe,pair,
    work,Atom.work,Code.work,Nat.reduceAdd,loopCost]
  ring

theorem delete_eq (l : Flags n) (u : Duo n) : (delete (K:=K)).val (l,u) =
    Shape.without l u := rfl

def advance : {n : ℕ} → {s : Shape n} → Deck K k s → Duo n → s.Path →
    Result (Deck K (k+2) s)
  | _,_,.base l,u,_ =>
    let p := (delete (K:=K)).run (l,u)
    ⟨.base p.value,2+1+2+p.cost+2⟩
  | _,_,.step d b t _,u,a =>
    let v := advance d a.2 a.1
    let q := Buffer.insert.run (b,a.2,u)
    let h := Refresh.run q.value v.value.flags t
    ⟨.step v.value q.value h.value.1 h.value.2,
      2+4+2+3+v.cost+4+q.cost+1+3+h.cost+2+5⟩

theorem web_advance (d : Deck K k s) (u : Duo n) (a : s.Path) :
    (d.advance u a).value.web = s.strip K d.web u a := by
  induction d with
  | base l =>
    simp only [advance,Term.run_eq,delete_eq,web,Shape.strip]
  | @step m n sh d b t l ih =>
    simp only [advance,Term.run_eq,web,Shape.strip,ih]
    rw [show Buffer.value (Buffer.insert.val (b,a.2,u)) =
      reduce (Buffer.value b) a.2.1 a.2.2 u.1 u.2 from Buffer.insert_val ..]

theorem Chosen.survive (h : d.Chosen c u a) :
    Survives d.reach (d.advance u a).value.reach u.1 u.2 := by
  rw [reach_eq,reach_eq,web_advance]
  exact Shape.route_survives h.route

theorem Chosen.sound_advance (h : d.Chosen c u a) (q : d.Sound c) :
    (d.advance u a).value.Sound c := by
  induction d with
  | base l => trivial
  | @step m n sh d b t l ih =>
    simp only [advance,Sound]
    exact ⟨ih h.1 q.1,h.1.survive.colours q.2⟩

theorem Chosen.valid_advance (h : d.Chosen c u a) (v : d.Valid) (q : d.Sound c) :
    (d.advance u a).value.Valid := by
  induction d with
  | base l => trivial
  | @step m n sh d b t l ih =>
    have ok := ih h.1 v.1 q.1
    simp only [advance,Term.run_eq,Valid]
    refine ⟨ok,?_,Refresh.live_val _ _ _⟩
    intro j
    rw [Refresh.tails_val]
    apply resume_ready ok.live
    rw [show Buffer.value (Buffer.insert.val (b,a.2,u)) =
      reduce (Buffer.value b) a.2.1 a.2.2 u.1 u.2 from Buffer.insert_val ..]
    exact (v.2.1 j).1.keep q.2 (fun i => (v.1.live i).mp) h.2 h.1.survive

end FastLDMI.Blocking.Root.Deck
