import FastLDMI.Window.Class.Sort

/-!
A log for the actual sorter on dual-price keys. There are only two
operations on signed data: fetch one key or compare two fetched keys.
Natural counters can be incremented, decremented, halved or subtracted.
The output of each operation is computed when its event is produced.
-/

namespace FastLDMI.PriceOrder

inductive Op (V : Type)
  | load | save | branch | tag | jump | literal | address
  | zero (n : ℕ)
  | small (n : ℕ)
  | more (n : ℕ)
  | less (n : ℕ)
  | half (n : ℕ)
  | rest (n k : ℕ)
  | key (i : V) (x : ℤ)
  | compare (i j : V) (x y : ℤ) (b : Bool)

variable {V A : Type} {q : V → ℤ} {B n : ℕ}

def legal (q : V → ℤ) (B : ℕ) : Op V → Prop
  | .zero n => n ≤ B
  | .small n => n ≤ B ∧ 2 ≤ B
  | .more n => n ≤ B ∧ n+1 ≤ B
  | .less n => 1 ≤ n ∧ n ≤ B ∧ n-1 ≤ B
  | .half n => n ≤ B ∧ 2 ≤ B ∧ n/2 ≤ B
  | .rest n k => n ≤ B ∧ k ≤ n ∧ n-k ≤ B
  | .key i x => x = q i
  | .compare i j x y b => x = q i ∧ y = q j ∧ b = decide (x ≤ y)
  | _ => True

def Clean (q : V → ℤ) (B : ℕ) (l : List (Op V)) :=
  ∀ o ∈ l, legal q B o

theorem clean_join {l k : List (Op V)} :
    Clean q B (l ++ k) ↔ Clean q B l ∧ Clean q B k := by
  simp [Clean,or_imp,forall_and]

theorem clean_cons {l : List (Op V)} {o : Op V} :
    Clean q B (o :: l) ↔ legal q B o ∧ Clean q B l := by
  simp [Clean]

theorem clean_nil : Clean q B [] := by simp [Clean]

structure Run (V A : Type) where
  value : A
  log : List (Op V)

def Run.result (x : Run V A) : MM.Result A :=
  ⟨x.value,x.log.length⟩

def Agrees (x : Run V A) (r : MM.Result A) :=
  x.value = r.value ∧ x.log.length = r.cost

theorem Agrees.eq {x : Run V A} {r : MM.Result A} (h : Agrees x r) :
    x.result = r := by
  rw [Run.result,h.1,h.2]

/-- The two addresses and fetched scalar weights are retained in the
observation, while only the result bit is used to choose a branch. -/
def test (q : V → ℤ) (i j : V) : Run V Bool :=
  let x := q i
  let y := q j
  let b := decide (x ≤ y)
  ⟨b,[.load,.address,.key i x,.load,.address,.key j y,.compare i j x y b]⟩

theorem test_legal (i j : V) : Clean q B (test q i j).log := by
  simp [test,clean_cons,clean_nil,legal]

theorem test_eval (q : V → ℤ) (i j : V) :
    (test q i j).value = Gliding.testKey q i j := rfl

theorem test_size (q : V → ℤ) (i j : V) : (test q i j).log.length = 7 := rfl

/-- Counting is a traversal, not a direct request for list length. -/
def count : List V → Run V ℕ
  | [] => ⟨0,[.tag,.branch,.literal]⟩
  | _::l =>
    let r := count l
    ⟨r.value+1,[.tag,.branch,.load,.jump] ++ r.log ++ [.more r.value]⟩

theorem count_ok (l : List V) : Agrees (count l) (Blocking.Emit.Seq.count l) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    rw [count,Blocking.Emit.Seq.count]
    simp only [Agrees,List.length_append,List.length_cons,List.length_nil,ih.1,ih.2]
    exact ⟨trivial,trivial⟩

theorem count_val (l : List V) : (count l).value = l.length := by
  rw [(count_ok l).1,Blocking.Emit.Seq.count_eq]

theorem count_clean (l : List V) (h : l.length ≤ B) : Clean q B (count l).log := by
  induction l with
  | nil => simp [count,clean_cons,legal,clean_nil]
  | cons i l ih =>
    rw [List.length_cons] at h
    rw [count]
    simp only [clean_join,clean_cons,legal,clean_nil,count_val]
    have k := ih (by omega)
    simp [k,h,show l.length ≤ B by omega]

end FastLDMI.PriceOrder
