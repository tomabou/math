import GMP.Near.Bins.Reuse

/-!
# Querying all ordinary members below a union vertex

The result is one plus an active row number. Zero is returned
exactly when there is no eligible row. The same execution returns
the updated cursors and receives a path charge only on success.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit

variable {E : Type} {x : Epoch}

def query (a : Access E) (v : Active E × Union.Call) : Run (Active E × ℕ) :=
  let z := Union.search (service a) ((v.1.1,v.2),v.1.2)
  (((v.1.1,z.1.1),z.1.2),z.2)

theorem checkedQuery (a : Access E) : Checked Bit (query a) := by
  have pre : Move Bit (fun v : Active E × Union.Call =>
      ((v.1.1,v.2),v.1.2)) := by certify_cost
  have post : Move Bit (fun v : Union.Context × Union.Local (Backend E) × ℕ =>
      ((v.1.1,v.2.1),v.2.2)) := by certify_cost
  exact .output (.input pre (Union.checkedSearch (service a))) post

def Permitted (N : Network) (R : Rule x) (S : Snapshot E) (c : Union.Call) :=
  c.1 < R.copies ∧ Cluster.Valid (count N.g) c.2.1 ∧ c.2.2 ≤ S.references

def Wanted (N : Network) (R : Rule x) (S : Snapshot E) (c : Union.Call) (i : ℕ) :=
  (∃ u, reaches N.g c.2.1 u ∧ R.Chosen c.1 u i) ∧ S.active i ∧
    (c.2.2 = 0 ∨ S.color i ≠ S.key c.2.2)

def charge (N : Network) (C y : ℕ) :=
  16+C+if y = 0 then 0 else 3*C*(N.height+1)

def ServiceBound (a : Access E) (A B C : ℕ) :=
  ∀ (N : Network) (x : Epoch) (R : Rule x) (S : Snapshot E) d r f,
    Honors x S a → Labels (file x.1) N.g → Compiled R d r f →
    Union.Laws (service a) (scene N R S d r f A B) C

variable {N : Network} {R : Rule x} {S : Snapshot E} {A B C H : ℕ}
    {v : Active E} {a : Access E} {c : Union.Call}

theorem wants_eq (h : Labels (file x.1) N.g) (ok : Permitted N R S c) (d r f A B) :
    (scene N R S d r f A B).Wants c.1 c.2.2 c.2.1 = Wanted N R S c := by
  funext i
  apply propext
  constructor
  · rintro ⟨⟨_,u,path,_,present,live⟩,allowed⟩
    exact ⟨⟨u,path,present⟩,live,allowed⟩
  rintro ⟨⟨u,path,present⟩,live,allowed⟩
  exact ⟨⟨Nat.ne_of_gt ok.2.1.1,u,path,h.has present,present,live⟩,allowed⟩

theorem query_core (bound : ServiceBound a A B C)
    (price : Union.HeaderBound (service a) H)
    (names : Honors x S a) (labels : Labels (file x.1) N.g)
    (online : Online N R S A B v) (ok : Permitted N R S c) :
    let z := query a (v,c)
    let K := H+C+23
    Online N R S A B z.1.1 ∧ Union.Result (Wanted N R S c) z.1.2 ∧
      z.2+balance S A B K z.1.1 ≤ balance S A B K v + charge N K z.1.2 := by
  obtain ⟨g,state⟩ := v
  obtain ⟨eq,d,r,f,made,ready⟩ := online
  change g = N.g at eq
  subst g
  have legal : (scene N R S d r f A B).Legal c := ok
  have laws := bound _ _ _ _ _ _ _ names labels made
  obtain ⟨next,result,pay⟩ := Union.search_spec price laws legal ready
  rw [Union.World.Answer,wants_eq labels ok] at result
  rw [Union.query_charge] at pay
  exact ⟨⟨rfl,d,r,f,made,next⟩,result,pay⟩

theorem query_spec (a : Access E) : ∃ A B K,
    ∀ (N : Network) (x : Epoch) (R : Rule x) (S : Snapshot E) v c,
    Honors x S a → Labels (file x.1) N.g → Online N R S A B v → Permitted N R S c →
    let z := query a (v,c)
    Online N R S A B z.1.1 ∧ payload z.1.1 = payload v ∧
      Union.Result (Wanted N R S c) z.1.2 ∧
      z.2+balance S A B K z.1.1 ≤ balance S A B K v + charge N K z.1.2 := by
  obtain ⟨A,B,C,price⟩ := service_spec a
  obtain ⟨H,head⟩ := Union.search_bound (service a)
  refine ⟨A,B,H+C+23,?_⟩
  intro N x R S v c honors labels online legal
  have held := online.change (lock_in S (payload v)) ⟨online.valid,rfl⟩
  obtain ⟨next,result,pay⟩ := query_core (C := C) price head
    (honors.lock _) labels held (c := c) legal
  exact ⟨next.change (lock_out _ _) next.valid.1,next.valid.2,result,pay⟩

end GMP.Near.Bins
