import GMP.Time.Search.Record

/-!
# The cut-book interface of an issued action

The same registers handle a discovery, an insertion on two arms,
and a reuse. The output retains the arrival list.
-/

namespace GMP.Search.Cuts.Book

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input

def flag (d : Change.Plan) : Run Bool :=
  Cost.bind (Cost.eq d.bud 0) fun absent =>
  Cost.bind (Cost.conj d.lower absent) fun plain =>
  Cost.neg plain

theorem flag_checked : Expr Bit flag := by certify_cost

theorem flag_eq (d : Change.Plan) : flag d = (marks d,5) := by
  by_cases h : d.bud = 0 <;> simp [flag,Cost.bind,Cost.eq,Cost.conj,Cost.neg,marks,h]

def append (z : (Change.Plan × Roll.Data) × Book) : Run (Roll.Data × Book) :=
  Cost.bind (Change.seed z.1.1) fun b =>
  branch (flag z.1.1)
    (fun _ => record ((b,z.1.1),z.1.2,z.2))
    (fun _ => Cost.frame setPort (z.1.2,(b,z.1.1.peer),z.2))

theorem append_checked : Checked Bit append := by
  certify_cost [Change.seed_checked,flag_checked,record_checked,setPort_checked]

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Change.Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {f : Family (Node n m)} {q : Book} {r : Roll.Data}

theorem append_spec (h : q.Holds t f) (ok : valid A s t)
    (a : Change.Action A s t k x y w d xs live)
    (roll : r = Roll.encode ((config A s).height w) live xs) :
    let u := append ((d,r),q)
    u.1.1 = r ∧ (∃ g, u.1.2.Holds w g) ∧ u.2 ≤ 39 + 9*xs.length := by
  obtain ⟨b,l⟩ := a.lump ok
  have step := Transfer.actual a ok l
  have sc := Change.seed_cost d
  have total := a.label_growth ok
  have room := h.room
  have one := a.positive
  rcases classified a ok l with plain|added
  · obtain ⟨z,rfl,peer⟩ := plain.one
    have proof := Family.paired_sound h.sound step plain.virgin plain.cuts plain.times plain.pairs
    simp only [append,Cost.bind,l.target,branch,flag_eq,plain.no,Bool.false_eq_true,ite_false,
      Cost.frame,setPort_eq,← peer]
    exact ⟨trivial,⟨_,assign_store h.stores _ _,proof,
      show f.size ≤ _ by omega⟩,by omega⟩
  obtain ⟨y,avail,proof⟩ := Family.added_sound h.sound step added
  obtain ⟨active,cost⟩ := attach_spec h step roll (Family.forming w b y d.round)
  have valid := joined_spec h y d.round active
  have price := record_cost (num b) q r d
  simp only [append,Cost.bind,l.target,branch,flag_eq,added.yes,ite_true]
  rw [record_val,tip_val h.stores avail]
  exact ⟨active.hold.1,⟨_,valid,proof,show f.size+1 ≤ _ by omega⟩,by omega⟩

end GMP.Search.Cuts.Book
