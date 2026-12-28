import GMP.Execution.Code
import GMP.Execution.Views
import GMP.Queries.Keys.Trie

/-!
# Reading every digit of a compound key

A direct scalar program for the key traversal in the comparison index.
We check the whole result, including the modified trie on insertion,
and count the loads on every input. A miss visits every later digit.
-/

namespace GMP.Queries.TrieChecks

open GMP.Execution GMP.Structures GMP.Structures.Trie

abbrev K := Keys.Bit
abbrev CodeOf := Code K
abbrev FormatOf := ScalarTrace.Format K false
abbrev Move := Transfer K

private abbrev Slot := (((Hop × ℕ) × ℕ) × ℕ) × Bool

private def memory : Move Slot Storage :=
  .comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))

private def create : CodeOf Slot Position :=
  .bind (.idx .add (.fst memory.view) (.lit .index 1))
    (.output
      (.update .index
        (.comp (.save (.pair .index .index) (.pair (.snd .arg) (.snd .arg)))
          (.comp .swap (.split .arg (.comp .fst (.comp memory .snd)))))
        (.snd (.fst (.fst (.fst .arg)))) (.snd .arg))
      .assoc)

private def found : CodeOf Slot Position :=
  .value (.comp (.save .index (.snd (.fst .arg))) (.comp .swap (.split .arg memory)))

def hop : CodeOf Hop Position :=
  .bind (.idx .mul (.lit .index 2) (.fst (.snd (.fst .arg))))
    (.bind (.idx .add (.snd .arg) (.snd (.snd (.fst (.fst .arg)))))
      (.bind (.read .index (.snd (.snd (.fst (.fst .arg)))) (.snd .arg) (.lit .index 0))
        (.bind (.idx .eq (.snd .arg) (.lit .index 0))
          (.branch (.conj (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))) (.snd .arg))
            create found))))

def digit : CodeOf (ℕ × Scan) Scan :=
  .input .snd
    (.bind (.idx .mod (.snd (.fst .arg)) (.lit .index 2))
      (.bind (.idx .div (.snd (.fst (.fst .arg))) (.lit .index 2))
        (.input
          (.comp
            (.save (.pair (.pair (.pair .bit .index) .index) (.pair .bit (.pair .index .index)))
              (.pair (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd .arg))
                (.pair (.fst (.fst (.fst (.fst (.fst .arg)))))
                  (.pair (.fst (.snd (.fst (.fst .arg)))) (.snd (.fst .arg))))))
            (.comp .swap (.comp (.split .arg (.comp .fst (.comp .fst (.comp .snd .snd)))) .assoc)))
          (.frame hop))))

def shape : (k : Keys.Format) → FormatOf k.Data
  | .atom => .index
  | .pair p q => .pair (shape p) (shape q)

def splitKey (p q : Keys.Format) :
    Move (Keys.Format.Lookup (.pair p q))
      (((Bool × ℕ) × q.Data) × Keys.Format.Lookup p) :=
  .comp (.split
    (.take (.pair (.pair (.pair .bit .index) (shape q)) (.pair (.pair .bit .index) (shape p)))
      (.pair (.pair (.fst .arg) (.snd (.snd .arg))) (.pair (.fst .arg) (.fst (.snd .arg)))))
    .arg) .assoc

def lookup : (k : Keys.Format) → CodeOf (Keys.Format.Lookup k) Position
  | .atom => .output (.loop (.snd (.fst (.fst .arg))) digit) .snd
  | .pair p q => .input (splitKey p q) (.pipe (.frame (lookup p)) (lookup q))

private def Counts (q : List Event) (n c : ℕ) :=
  q.count .load = n ∧ q.length = c + 3*q.count .store

private def checks : List Event :=
  [.arithmetic,.assign,.arithmetic,.assign,.load,.assign,.compare,.assign,.logic,.guard]

private theorem hop_log (a : Bool) (i b : ℕ) (s : Storage) :
    hop.eval ((a,i,b),s) =
      let q : Log Position := if a && decide (child s i b = 0) then
        ((s.1+1,grow s (2*i+b)),[.arithmetic,.assign,.store])
      else ((child s i b,s),[])
      (q.1,checks ++ q.2) := by
  simp only [hop,create,found,memory,Code.eval,ScalarTerm.eval,Transfer.run,Transfer.view,
    ReadView.run,Index.run,ScalarTrace.Format.access,ScalarTrace.set,join,choose,post,op,
    pureVal,checks,List.cons_append,List.nil_append]
  rfl

private theorem hop_eq (z : Hop) : erase (hop.eval z) = jump z ∧ Counts (hop.eval z).2 1 10 := by
  obtain ⟨⟨a,i,b⟩,s⟩ := z
  rw [jump_eq,hop_log]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem digit_log (i : ℕ) (z : Scan) :
    digit.eval (i,z) =
      let p := hop.eval ((z.1.1.1,z.2.1,z.1.2 % 2),z.2.2)
      (((z.1.1,z.1.2 / 2),p.1),.arithmetic :: .assign :: .arithmetic :: .assign :: p.2) := by
  rfl

private theorem digit_eq (i : ℕ) (z : Scan) :
    erase (digit.eval (i,z)) = tick i z ∧ Counts (digit.eval (i,z)).2 1 14 := by
  obtain ⟨e,l,c⟩ := hop_eq ((z.1.1.1,z.2.1,z.1.2 % 2),z.2.2)
  rw [digit_log]
  constructor
  · simp only [tick,Cost.bind,Cost.div,Cost.mod,Cost.frame,← e,erase,List.length_cons]
    exact Prod.ext rfl (by omega)
  simp [Counts,l,c]
  omega

private theorem scan (z : Scan) (n i : ℕ) :
    Counts (repeatFrom digit.eval n i z).2 n (16*n+1) := by
  induction n generalizing i z with
  | zero => simp [Counts,repeatFrom]
  | succ n ih =>
    obtain ⟨l,c⟩ := (digit_eq i z).2
    obtain ⟨u,v⟩ := ih (digit.eval (i,z)).1 (i+1)
    rw [repeatFrom]
    simp [Counts,List.count_append,l,c,u,v]
    omega

private theorem eval_eq (k : Keys.Format) (z : Keys.Format.Lookup k) :
    erase ((lookup k).eval z) = k.find z := by
  induction k with
  | atom =>
    change Scan at z
    change erase (post (repeatFrom digit.eval z.1.1.2 0 z) Prod.snd) = Trie.scalar z
    rw [erase_post,repeat_eq]
    have e : (fun i x => erase (digit.eval (i,x))) = tick := by
      funext i x
      exact (digit_eq i x).1
    rw [e]
    rfl
  | pair p q a b =>
    simp only [lookup,Code.eval,erase_join,erase_carry,a,b]
    rfl

private theorem count (k : Keys.Format) (z : Keys.Format.Lookup k) :
    let e := ((lookup k).eval z).2
    e.count .load = z.1.1.2*k.width ∧
      e.length+1 = (16*z.1.1.2+2)*k.width + 3*e.count .store := by
  induction k with
  | atom =>
    change Scan at z
    obtain ⟨l,c⟩ := scan z z.1.1.2 0
    refine ⟨l.trans (Nat.mul_one _).symm,?_⟩
    change (repeatFrom digit.eval z.1.1.2 0 z).2.length+1 =
      (16*z.1.1.2+2)*1+3*(repeatFrom digit.eval z.1.1.2 0 z).2.count .store
    omega
  | pair p q a b =>
    let l := (lookup p).eval ((z.1.1,z.1.2.1),z.2)
    let r := (lookup q).eval ((z.1.1,z.1.2.2),l.1)
    obtain ⟨x,y⟩ := a ((z.1.1,z.1.2.1),z.2)
    obtain ⟨u,v⟩ := b ((z.1.1,z.1.2.2),l.1)
    change l.2.count .load = z.1.1.2*p.width at x
    change r.2.count .load = z.1.1.2*q.width at u
    change l.2.length+1 = (16*z.1.1.2+2)*p.width+3*l.2.count .store at y
    change r.2.length+1 = (16*z.1.1.2+2)*q.width+3*r.2.count .store at v
    change (l.2 ++ .assign :: r.2).count .load = _ ∧
      (l.2 ++ .assign :: r.2).length+1 =
        (16*z.1.1.2+2)*(p.width+q.width)+3*(l.2 ++ .assign :: r.2).count .store
    simp [List.count_append,x,u,Keys.Format.width,Nat.mul_add]
    omega

/-- Each traversal in either mode visits one scalar cell per digit.
Installing a missing child adds three events. -/
theorem traversal (k : Keys.Format) (z : Keys.Format.Lookup k) :
    let t := (lookup k).eval z
    let h := z.1.1.2
    erase t = k.find z ∧ t.2.count .load = h*k.width ∧
      t.2.length+1 = (16*h+2)*k.width + 3*t.2.count .store :=
  ⟨eval_eq k z,count k z⟩

end GMP.Queries.TrieChecks
