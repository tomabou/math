import GMP.Queries.Bridge.Separate

/-!
# Online changes at an open interval

At any time, remaining graph edges form a submultiset of the
specified initial rows. The price u reserves a fixed amount per
bypassing row for future openings at the next depth.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

variable {A B S Y : Type} {d c k u : ℕ} {C : Config}
  {v V : Multiset (Edge A B)} {b : Multiset (Row A)}
  {t : Test d A B Y} {R : Account (Row A) S}
  {p : Handler (Row A) S} {rate : ℕ → ℕ} {s : Data d A B S}

def Live (C : Config) (d : ℕ) (t : Test d A B Y) (V : Multiset (Edge A B))
    (u : ℕ) (R : Account (Row A) S) : Account (Row A) (Data d A B S) :=
  fun s x k => ∃ v b j, v ≤ V ∧ x = input v b ∧ Held C d t R b s v j ∧
    k = j+b.card*u

def route (d : ℕ) (t : Test d A B Y) (z : A × B) (p : Handler (Row A) S) :
    Handler (Row A) (Data d A B S) :=
  fun w =>
  Cost.bind (Pool.fetch (0,0,z) (w.1.1,w.2.2.1)) fun a =>
  branch (ret a.1)
    (fun _ => store d t z p (w.1,false,w.2.2.1,a.2))
    (fun _ => pass p w)

theorem route_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (z : A × B) (hp : Checked Bit p) : Checked Bit (route d t z p) := by
  certify_cost [Pool.fetch_checked (.pair .index (.pair .index (.pair a e))) (0,0,z),
    store_checked a e w z hp,pass_checked (d := d) (B := B) a hp]

def debit (d r c u : ℕ) := Marks.cost d r (c+2)+c+u+34

theorem route_out (z : A × B) (r : Row A) (op : Bool)
    (h : (Pool.fetch (0,0,z) (s.1,r.1)).1.1 = false) :
    route d t z p (s,op,r) =
      ((pass p (s,op,r)).1,6 + ((pass p (s,op,r)).2+1)+1) := by
  simp only [route,Cost.bind,branch,ret,h,Pool.fetch_cost,Bool.false_eq_true,
    ite_false,Nat.zero_add]

theorem route_in (z : A × B) (x : Edge A B)
    (h : (Pool.fetch (0,0,z) (s.1,(thin x).1)).1 = (true,x.2)) :
    route d t z p (s,false,thin x) =
      ((store d t z p (s,false,x)).1,6 + ((store d t z p (s,false,x)).2+1)+1) := by
  simp only [route,Cost.bind,branch,ret,h,Pool.fetch_cost,ite_true,Nat.zero_add]
  rfl

theorem route_spec (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (h : Funded p (Legal (C.capacity d)) R c) (ok : C.Good V) (u : ℕ) :
    Funded (route d t z p) (Legal C.M) (Live C d t V u R) (debit d (rate C.h) c u) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro s x y ⟨op,r⟩ k ⟨v,b,j,sub,rfl,a,rfl⟩ l e tgl
  have lb := input_source l
  have g := ok.shrink sub
  unfold debit
  cases op
  · change input v b = r ::ₘ y at tgl
    rcases separate a.fetch l (0,0,z) tgl with ⟨v',x,rfl,rfl,rfl,hit⟩|⟨b',rfl,rfl,miss⟩
    · have inc := (Multiset.le_cons_self v' x).trans sub
      obtain ⟨i,bnew,time⟩ := (store_spec w pos z h lb).change a g
        (ok.shrink inc) (c := (false,x)) rfl
      rw [route_in _ _ hit]
      exact ⟨i+b.card*u,⟨v',b,i,inc,rfl,bnew,rfl⟩,by dsimp only; omega⟩
    · obtain ⟨i,bnew,time⟩ := (pass_spec h t v).change a lb
        (input_source e) (c := (false,r)) rfl
      rw [route_out _ _ _ miss,Multiset.card_cons,Nat.succ_mul]
      exact ⟨i+b'.card*u,⟨v,b',i,sub,rfl,bnew,rfl⟩,by dsimp only; omega⟩
  · change y = r ::ₘ input v b at tgl
    subst y
    have miss := separated a.fetch e (0,0,z)
    rw [← input_add] at e
    obtain ⟨i,bnew,time⟩ := (pass_spec h t v).change a lb
      (input_source e) (c := (true,r)) rfl
    rw [route_out _ _ _ miss,← input_add]
    exact ⟨i+(r ::ₘ b).card*u,⟨v,r ::ₘ b,i,sub,rfl,bnew,rfl⟩,by
      rw [Multiset.card_cons,Nat.succ_mul]; dsimp only; omega⟩

end GMP.Queries.Bridge
