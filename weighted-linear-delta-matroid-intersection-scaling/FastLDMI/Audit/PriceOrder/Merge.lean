import FastLDMI.Audit.PriceOrder.Events

/-! Linear merge and the split traversal. The list arguments are
represented by heads and tails. Each output node uses three writes. -/

namespace FastLDMI.PriceOrder
open Arms.Dag
variable {V : Type} {q : V → ℤ} {B n : ℕ}

def cut : ℕ → List V → Run V (List V × List V)
  | 0, l => ⟨([],l),[.zero 0,.branch,.load,.save,.save]⟩
  | n+1, [] => ⟨([],[]),[.zero (n+1),.branch,.tag,.branch,.save,.save]⟩
  | n+1, i::l =>
    let r := cut n l
    ⟨(i::r.value.1,r.value.2),
      [.zero (n+1),.branch,.tag,.branch,.load,.load,.less (n+1),.jump] ++
        r.log ++ [.load,.save,.save,.save,.save,.save]⟩

theorem cut_ok (n : ℕ) (l : List V) : Agrees (cut n l) (DTree.Match.cutAt n l) := by
  induction n generalizing l with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases l with
    | nil => exact ⟨rfl,rfl⟩
    | cons i l =>
      rw [cut,DTree.Match.cutAt]
      simp only [Agrees,List.length_append,List.length_cons,List.length_nil,
        (ih l).1,(ih l).2,steps]
      exact ⟨trivial,by omega⟩

theorem cut_clean (l : List V) (h : n ≤ B) : Clean q B (cut n l).log := by
  induction n generalizing l with
  | zero => simp [cut,clean_cons,legal,clean_nil]
  | succ n ih =>
    cases l with
    | nil => simp [cut,clean_cons,legal,clean_nil,h]
    | cons i l =>
      have k := ih l (by omega)
      rw [cut]
      simp only [clean_join,clean_cons,legal,clean_nil,k,true_and,and_true]
      omega

/-- Each nonempty merge call compares only its two head keys. The
indices themselves are retained for the output. -/
def merge (q : V → ℤ) : ℕ → List V → List V → Run V (List V)
  | 0, _, _ => ⟨[],[.zero 0,.branch,.literal]⟩
  | n+1, [], r => ⟨r,[.zero (n+1),.branch,.tag,.branch,.load,.save]⟩
  | n+1, l, [] => ⟨l,[.zero (n+1),.branch,.tag,.branch,.tag,.branch,.load,.save]⟩
  | n+1, i::l, j::r =>
    let t := test q i j
    let a := if t.value then merge q n l (j::r) else merge q n (i::l) r
    ⟨(if t.value then i else j)::a.value,
      [.zero (n+1),.branch,.tag,.branch,.tag,.branch,.load,.load,.load,.load] ++
        t.log ++ [.branch,.less (n+1),.jump] ++ a.log ++
          [.load,.load,.save,.save,.save,.jump]⟩

theorem merge_ok (q : V → ℤ) (n : ℕ) (l r : List V) :
    Agrees (merge q n l r) (Gliding.weave q n l r) := by
  induction n generalizing l r with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases l with
    | nil => exact ⟨rfl,rfl⟩
    | cons i l =>
      cases r with
      | nil => exact ⟨rfl,rfl⟩
      | cons j r =>
        rw [merge,Gliding.weave]
        by_cases e : Gliding.testKey q i j = true
        · simp only [Agrees,List.length_append,List.length_cons,List.length_nil,steps,
            test_size,test_eval,e,if_true,(ih l (j::r)).1,(ih l (j::r)).2]
          exact ⟨trivial,by omega⟩
        simp only [Agrees,List.length_append,List.length_cons,List.length_nil,steps,
          test_size,test_eval,if_neg e,(ih (i::l) r).1,(ih (i::l) r).2]
        exact ⟨trivial,by omega⟩

theorem merge_clean (q : V → ℤ) (l r : List V) (h : n ≤ B) :
    Clean q B (merge q n l r).log := by
  induction n generalizing l r with
  | zero => simp [merge,clean_cons,legal,clean_nil]
  | succ n ih =>
    cases l with
    | nil => simp [merge,clean_cons,legal,clean_nil,h]
    | cons i l =>
      cases r with
      | nil => simp [merge,clean_cons,legal,clean_nil,h]
      | cons j r =>
        have k : Clean q B (if (test q i j).value then merge q n l (j::r)
            else merge q n (i::l) r).log := by
          split <;> apply ih <;> omega
        rw [merge]
        simp only [clean_join,clean_cons,legal,clean_nil,k,true_and,and_true,test_legal]
        omega

end FastLDMI.PriceOrder
