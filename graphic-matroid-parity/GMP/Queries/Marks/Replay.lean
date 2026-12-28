import GMP.Queries.Net.Journal
import GMP.Structures.Credit

/-!
# Replaying a physical journal

Use the length and the actual scalar cells of the journal. Processing
a prefix requires no copy of the prefix. Its list occurs only in the
invariant of the counted loop.
-/

namespace GMP.Queries.Marks

open GMP.Cost GMP.Structures.Mutations Net List

variable {A S K : Type}

abbrev Stream (A S : Type) := (ℕ × Log A) × S

def item (p : Handler A S) (b : A) (i : ℕ) (s : Stream A S) : Run (Stream A S) :=
  Cost.bind (Cost.read s.1.2 i (false,b)) fun x =>
  frame p (s.1,s.2,x)

def replay (p : Handler A S) (b : A) (s : Log A × S) : Run S :=
  Cost.bind (Cost.size s.1) fun n =>
  let z := loop n (item p b) ((n,s.1),s.2)
  (z.1.2,z.2)

variable {p : Handler A S} {L : Multiset A → Prop} {R : Account A S} {credit : ℕ}
  {s : S} {u v : Multiset A} {l : List (Command A)} {a : Log A} {c : ℕ}

def core (p : Handler A S) (b : A) (s : Stream A S) : Run S :=
  let z := loop s.1.1 (item p b) s
  (z.1.2,z.2)

theorem core_checked [Field K] [DecidableEq K] (sa : Scalar K A) (hp : Checked K p)
    (b : A) : Checked K (core p b) := by certify_cost

theorem replay_checked [Field K] [DecidableEq K] (sa : Scalar K A) (hp : Checked K p)
    (b : A) : Checked K (replay p b) := by
  change Checked K (fun x : Log A × S =>
    Cost.bind (Cost.size x.1) fun i => core p b ((i,x.1),x.2))
  certify_cost [core_checked sa hp b]

theorem prefix_spec (h : Funded p L R c) (r : Replay L u l v) (ini : R s u credit)
    (b : A) (n : ℕ) (part : l <+: a.toList) :
    let z := loop l.length (item p b) ((n,a),s)
    z.1.1 = (n,a) ∧ ∃ j, R z.1.2 v j ∧ z.2+j ≤ 1+l.length*(c+4)+credit := by
  induction r with
  | nil => exact ⟨rfl,credit,ini,by simp⟩
  | @snoc v w xs x r e lv lw ih =>
    obtain ⟨tail,t⟩ := part
    have prev : xs <+: a.toList := ⟨x::tail,by simpa using t⟩
    have atx : a[xs.length]? = some x := by
      rw [← Array.getElem?_toList,← t,List.append_assoc,List.getElem?_append_right le_rfl]
      simp
    simp only [List.length_append,List.length_singleton]
    rw [loop_succ]
    let q := loop xs.length (item p b) ((n,a),s)
    have old := ih prev
    have pair : q.1.1 = (n,a) := old.1
    obtain ⟨k,g,tim⟩ := old.2
    change q.2+k ≤ 1+xs.length*(c+4)+credit at tim
    obtain ⟨j,o,w⟩ := h.change g lv lw e
    have eq : item p b xs.length q.1 = (((n,a),(p (q.1.2,x)).1),1+(p (q.1.2,x)).2+1) := by
      simp only [item,Cost.bind,Cost.read,pair,atx,frame,Option.getD_some]
    dsimp only
    rw [eq]
    refine ⟨rfl,j,o,?_⟩
    change q.2 + (1+(p (q.1.2,x)).2+1)+2+j ≤ _
    have work : (p (q.1.2,x)).2+j ≤ c+k := w
    rw [Nat.succ_mul]
    omega

theorem replay_spec (h : Funded p L R c) (r : Replay L u a.toList v) (ini : R s u credit)
    (b : A) :
    let z := replay p b (a,s)
    ∃ j, R z.1 v j ∧ z.2+j ≤ 3+a.size*(c+4)+credit := by
  have k := prefix_spec h r ini b a.size (List.prefix_refl _)
  rw [Array.length_toList] at k
  obtain ⟨j,o,t⟩ := k.2
  exact ⟨j,o,by simp only [replay,Cost.bind,Cost.size]; omega⟩

end GMP.Queries.Marks
