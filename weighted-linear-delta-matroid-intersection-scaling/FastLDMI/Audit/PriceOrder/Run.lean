import FastLDMI.Audit.PriceOrder.Merge

/-! Every nontrivial split computes a single quotient by two. All
uses in the two recursive calls read that result or its complement. -/

namespace FastLDMI.PriceOrder
open Arms.Dag
variable {V : Type} {q : V → ℤ} {B n k : ℕ}

def divide (q : V → ℤ) : ℕ → ℕ → List V → Run V (List V)
  | 0, _, _ => ⟨[],[.zero 0,.branch,.literal]⟩
  | k+1, n, l =>
    if n < 2 then ⟨l,[.zero (k+1),.branch,.small n,.branch,.load,.save]⟩
    else
      let h := n/2
      let s := cut h l
      let a := divide q k h s.value.1
      let b := divide q k (n-h) s.value.2
      let t := merge q (n+1) a.value b.value
      ⟨t.value,
        [.zero (k+1),.branch,.small n,.branch,.less (k+1),.save,
          .load,.half n,.save,.load,.jump] ++ s.log ++
        [.load,.address,.load,.load,.jump] ++ a.log ++
        [.save,.load,.load,.rest n h,.load,.address,.load,.jump] ++ b.log ++
        [.save,.load,.more n,.load,.load,.load,.jump] ++ t.log ++ [.load,.save,.jump]⟩

theorem divide_ok (q : V → ℤ) (k n : ℕ) (l : List V) :
    Agrees (divide q k n l) (Gliding.divide q k n l) := by
  induction k generalizing n l with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [divide,Gliding.divide]
    split
    · exact ⟨rfl,rfl⟩
    let p := DTree.Match.cutAt (n/2) l
    have a := ih (n/2) p.value.1
    have b := ih (n-n/2) p.value.2
    simp only [Agrees,List.length_append,List.length_cons,List.length_nil,steps,
      (cut_ok (n/2) l).1,(cut_ok (n/2) l).2,p] at a b ⊢
    simp only [a.1,a.2,b.1,b.2,(merge_ok _ _ _ _).1,(merge_ok _ _ _ _).2]
    exact ⟨trivial,by omega⟩

theorem divide_clean (q : V → ℤ) (l : List V) (x : 2 ≤ B)
    (h : k ≤ B) (e : n+1 ≤ B) : Clean q B (divide q k n l).log := by
  induction k generalizing n l with
  | zero => simp [divide,clean_cons,legal,clean_nil]
  | succ k ih =>
    rw [divide]
    split
    · simp only [clean_cons,legal,clean_nil,true_and,and_true]; omega
    have z : k ≤ B := by omega
    have p := cut_clean (q:=q) (n:=n/2) (B:=B) l (by omega)
    have a := ih (n:=n/2) (cut (n/2) l).value.1 z (by omega)
    have b := ih (n:=n-n/2) (cut (n/2) l).value.2 z (by omega)
    simp only [clean_join,clean_cons,legal,clean_nil,true_and,and_true,p,a,b,
      merge_clean q _ _ e]
    omega

def run (q : V → ℤ) (l : List V) : Run V (List V) :=
  let t := count l
  let s := divide q (t.value+1) t.value l
  ⟨s.value,[.load,.jump] ++ t.log ++
    [.load,.load,.more t.value,.load,.load,.load,.jump] ++ s.log ++ [.save]⟩

theorem same (q : V → ℤ) (l : List V) :
    Agrees (run q l) (Gliding.sort q l) := by
  simp only [Agrees,run,Gliding.sort,steps,List.length_append,List.length_cons,List.length_nil,
    (count_ok l).1,(count_ok l).2,(divide_ok _ _ _ _).1,(divide_ok _ _ _ _).2]
  exact ⟨trivial,by omega⟩

theorem clean (q : V → ℤ) (l : List V) :
    Clean q (l.length+2) (run q l).log := by
  have x := count_clean (q:=q) l (Nat.le_add_right l.length 2)
  have y := divide_clean (B:=l.length+2) (k:=l.length+1) (n:=l.length) q l
    (by omega) (by omega) (by omega)
  simp only [run,clean_join,clean_cons,legal,clean_nil,true_and,and_true,x,count_val,y]
  omega

/-- Replacing the original subroutine as a higher-order argument is
valid for arbitrary keys, lists, including duplicates, and callers. -/
theorem sort_eq :
    (fun (q : V → ℤ) l => (run q l).result) = Gliding.sort := by
  funext q l; exact (same q l).eq

theorem certified (q : V → ℤ) (l : List V) :
    let r := run q l
    r.result = Gliding.sort q l ∧
    Gliding.Listed q l r.value ∧
    Clean q (l.length+2) r.log ∧
    r.log.length ≤ 19+110*(l.length.log2+1)*l.length := by
  obtain ⟨a,b⟩ := Gliding.sort_ok q l
  have e := same q l
  exact ⟨e.eq,e.1.symm ▸ a,clean q l,e.2.trans_le b⟩

end FastLDMI.PriceOrder
