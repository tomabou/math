import GMP.Panels.Poll
import GMP.Panels.Bounded

/-!
# Scalar family survey

The loop carries the same metadata, permissions, and color arrays
through every visit. Only three scalar words accumulate the result.
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Finset

abbrev Electors := (Book × Store) × ℕ × ℕ
abbrev Ballot := Electors × Sample

def vote (z : ℕ × Ballot) : Run Ballot :=
  let box := z.2.1
  let b := box.1.1.2
  Cost.bind (Cost.add box.2.1 z.1) fun j =>
  Cost.bind (Cost.read b.1 j 0) fun first =>
  Cost.bind (Cost.add first box.2.2) fun x =>
  Cost.bind (Cost.read b.2 x false) fun active =>
  Cost.bind (Cost.read box.1.2.1 x (false,0,0)) fun v =>
  Cost.bind (Cost.conj active v.1) fun keep =>
  Cost.bind (includeRow (z.2.2,x,keep,v.2.1)) fun r =>
  ret (box,r)

def ballot (z : ℕ × Electors) : Run Ballot :=
  bounded vote (z.1,z.2,blank)

theorem vote_checked : Checked Bit vote := by certify_cost [includeRow_expr]

theorem ballot_checked : Checked Bit ballot := by
  certify_cost [bounded_checked vote_checked]

variable {n : ℕ} {u : Front (Fin n)} {U : Finset (Fin n)}
  {b : Book} {s : Store} {base shift i : ℕ} {x : Fin n} {z : Sample}
  {xs : List (Fin n)}

theorem vote_eq (rep : Rep u s) (look : item b.2 (base+i) + shift = x.val) :
    let box := ((b,s),base,shift)
    let t := includeRow (z,x.val,allowed b.2 x.val && u.keep x,(u.tint x).val)
    vote (i,box,z) = ((box,t.1),t.2+13) := by
  obtain ⟨_,row⟩ := rep.find x
  unfold item at look
  simp only [vote,Cost.bind,Cost.add,Cost.read,Cost.conj,look,row,Option.getD_some,ret,
    allowed,Prod.mk.injEq,true_and]
  omega

def addValid (b : Drawer) (U : Finset (Fin n)) (x : Fin n) :=
  if allowed b x.val then insert x U else U

theorem vote_spec (rep : Rep u s) (look : item b.2 (base+i) + shift = x.val)
    (old : Poll u U z) :
    let box := ((b,s),base,shift)
    let t := vote (i,box,z)
    t.1.1 = box ∧ Poll u (addValid b.2 U x) t.1.2 ∧ t.2 ≤ 18 := by
  dsimp only
  rw [vote_eq rep look]
  refine ⟨rfl,?_,Nat.add_le_add_right (includeRow_le _) _⟩
  cases e : allowed b.2 x.val with
  | false => simpa [addValid,includeRow,branch,ret,e] using old
  | true => simpa [addValid,e] using old.includeRow x

def votes (s : Store) (b : Book) (base shift i len : ℕ) (z : Sample) :=
  loopFrom (fun j q => vote (j,q)) len i (((b,s),base,shift),z)

theorem addValid_eq (b : Drawer) (U : Finset (Fin n)) (x : Fin n) (xs : List (Fin n)) :
    addValid b U x ∪ (permitted b xs).toFinset = U ∪ (permitted b (x::xs)).toFinset := by
  cases e : allowed b x.val
  · simp [addValid,e,permitted_no]
  · rw [permitted_yes e]
    ext j
    simp [addValid,e]

theorem votes_spec (rep : Rep u s) (data : Listed b.2 base shift i xs) (old : Poll u U z) :
    let t := votes s b base shift i xs.length z
    t.1.1 = ((b,s),base,shift) ∧ Poll u (U ∪ (permitted b.2 xs).toFinset) t.1.2 ∧
      t.2 ≤ 20*xs.length+1 := by
  induction xs generalizing U i z with
  | nil => simpa [votes,loopFrom,permitted] using old
  | cons x xs ih =>
    let m := ((b,s),base,shift)
    let out := vote (i,m,z)
    obtain ⟨stay,poll,cost⟩ := vote_spec rep data.head old
    obtain ⟨unchanged,answer,spent⟩ := ih data.tail poll
    have eq : out.1 = (m,out.1.2) := Prod.ext stay rfl
    simp only [votes,List.length_cons,loopFrom]
    rw [eq]
    rw [addValid_eq] at answer
    refine ⟨unchanged,answer,?_⟩
    unfold votes at spent
    unfold out m at *
    rw [Nat.mul_succ]
    omega

end GMP.Panels.Commit
