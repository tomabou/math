import GMP.Time.Lookup

/-!
# Processing several blocks by a fixed number of table lookups

The query returns its table reference for further use. Every input of
at most k times b bits is handled with k reads, independently of its
contents. The powers of two below occur in the proof of the routine.
The code uses the previously computed radix.
-/

namespace GMP.Cost.Chunk

abbrev Progress := ℕ × ℕ × ℕ × Out
abbrev Query := (Tables × ℕ) × Progress
abbrev Request := (Tables × ℕ) × ℕ × ℕ
abbrev Update := (ℕ × Query) × Out

def high : ℕ × Query → Run Out :=
  entry (ref (fun z => z.2.1.1.1.2))
    (ref (fun z => z.2.2.1)) (ref (fun z => z.2.2.2.1)) (fun z => z.2.1.1.2)

def r : Update → Run ℕ := ref (fun z => z.1.2.1.1.1.2)
def offset : Update → Run ℕ := ref (fun z => z.1.2.2.2.2.1)
def loRadix : Update → Run ℕ := ref (fun z => z.1.2.2.2.2.2.2.1)
def lastHigh : Update → Run ℕ := ref (fun z => z.2.2.2)
def zero : Update → Run ℕ := ref (fun _ => 0)

def evolve : Update → Run Progress :=
  both (binary Cost.div (ref (fun z => z.1.2.2.1)) r)
    (both (binary Cost.div (ref (fun z => z.1.2.2.2.1)) r)
      (both (binary Cost.add offset (ref (fun z => z.1.2.1.1.1.1)))
        (both (binary Cost.add (ref (fun z => z.1.2.2.2.2.2.1))
            (binary Cost.mul loRadix (ref (fun z => z.2.1))))
          (both (binary Cost.mul loRadix (ref (fun z => z.2.2.1)))
            (choice (binary Cost.eq lastHigh zero)
              (binary Cost.add (ref (fun z => z.1.2.2.2.2.2.2.2)) zero)
              (binary Cost.add offset lastHigh))))))

def nextBlock (z : ℕ × Query) : Run Query :=
  bind (high z) (fun hi =>
    bind (evolve (z,hi)) (fun p => ret (z.2.1,p)))

def start (x : Request) : Query := (x.1,x.2.1,x.2.2,0,0,1,0)
def endQuery (s : Query) : Tables × Out := (s.1.1,s.2.2.2.2)

def query (x : Request) : Run (Tables × Out) :=
  let z := loop x.1.2 (fun i s => nextBlock (i,s)) (start x)
  (endQuery z.1,z.2)

variable {F : Type} [Field F] [DecidableEq F]

theorem high_expr : Expr F high := by
  have c : View F (fun z : ℕ × Query => z.2.1.1) := .fst (.fst (.snd .arg))
  have t : View F (fun z : ℕ × Query => z.2.2) := .snd (.snd .arg)
  exact entry_expr (.ref .index (.snd (.fst c))) (.ref .index (.fst t))
    (.ref .index (.fst (.snd t))) (.snd c)

theorem evolve_expr : Expr F evolve := by
  have c : View F (fun z : Update => z.1.2.1.1.1) := .fst (.fst (.fst (.snd (.fst .arg))))
  have p : View F (fun z : Update => z.1.2.2) := .snd (.snd (.fst .arg))
  have low : View F (fun z : Update => z.1.2.2.2.2.2) := .snd (.snd (.snd p))
  have a : Expr F r := .ref .index (.snd c)
  have b : Expr F offset := .ref .index (.fst (.snd (.snd p)))
  have l : Expr F loRadix := .ref .index (.fst (.snd low))
  have d : Expr F lastHigh := .ref .index (.snd (.snd (.snd .arg)))
  have z : Expr F zero := .ref .index (.lit .index 0)
  exact .both (.binary .div (.ref .index (.fst p)) a)
    (.both (.binary .div (.ref .index (.fst (.snd p))) a)
      (.both (.binary .add b (.ref .index (.fst c)))
        (.both (.binary .add (.ref .index (.fst low))
            (.binary .mul l (.ref .index (.fst (.snd .arg)))))
          (.both (.binary .mul l (.ref .index (.fst (.snd (.snd .arg)))))
            (.choice (.binary .eq d z)
              (.binary .add (.ref .index (.snd (.snd low))) z)
              (.binary .add b d))))))

theorem nextBlock_checked : Checked F nextBlock := by
  apply Checked.bind high_expr (q := fun z : Update =>
    bind (evolve z) (fun p => ret (z.1.2.1,p)))
  apply Checked.bind evolve_expr (q := fun z : Update × Progress => ret (z.1.1.2.1,z.2))
  exact .value (.split (.comp .fst (.comp .snd .fst)) .arg)

theorem query_checked : Checked F query := by
  have initMove : Move F start := .split .arg
    (.take (.pair .index (.pair .index (.pair .index out_scalar)))
      (.pair (.fst .arg) (.pair (.snd .arg)
        (.lit (.pair .index out_scalar) (0,0,1,0)))))
  have post : Move F endQuery := .split .fst (.comp .snd (.comp .snd .snd))
  have loopOK := Checked.loop (n := fun s : Query => s.1.2)
    (.snd (.fst .arg)) (nextBlock_checked (F := F))
  exact .output (.input initMove loopOK) post

def readBlocks (F : Type) [Field F] [DecidableEq F] :
    Routine F Request (Tables × Out) := ⟨query,query_checked⟩


def ready (b : ℕ) : Tables := ((b,2^b),data b)

theorem high_eq (b k i a m j : ℕ) (o : Out) :
    high (i,(ready b,k),a,m,j,o) = (extract a m b,14) :=
  entry_eq b (fun _ : Unit => a) (fun _ => m) ()

theorem evolve_eq (b k i a m j : ℕ) (lo hi : Out) :
    evolve ((i,(ready b,k),a,m,j,lo),hi) =
      ((a/2^b,m/2^b,j+b,combine j lo hi),35) := by
  simp only [evolve,ready,combine,both,binary,ref,ret,choice,branch,bind,Cost.div,Cost.mul,
    Cost.add,Cost.eq,offset,r,lastHigh,loRadix,zero]
  by_cases h : hi.2.2 = 0
  · simp only [h,decide_true,ite_true]
    rfl
  simp only [h,decide_false,Bool.false_eq_true,ite_false]

theorem nextBlock_eq (b k i a m j : ℕ) (lo : Out) :
    nextBlock (i,(ready b,k),a,m,j,lo) =
      (((ready b,k),a/2^b,m/2^b,j+b,combine j lo (extract a m b)),51) := by
  rw [nextBlock,high_eq]
  simp only [bind,ret,evolve_eq]

def afterBlocks (b k a m i : ℕ) : Query :=
  ((ready b,k),a/2^(i*b),m/2^(i*b),i*b,extract a m (i*b))

theorem query_loop (b k a m i : ℕ) :
    loop i (fun j s => nextBlock (j,s)) (start ((ready b,k),a,m)) =
      (afterBlocks b k a m i,1+53*i) := by
  induction i with
  | zero => simp [start,afterBlocks,extract]
  | succ i ih =>
    rw [loop_succ,ih]
    simp only [afterBlocks,nextBlock_eq,Nat.succ_mul,pow_add,Nat.div_div_eq_div_mul,
      extract_append,Prod.mk.injEq,true_and]
    omega

/-- The input can be queried again using the same table, since the
return includes its unchanged reference. -/
theorem query_eq (b k a m : ℕ) :
    query (((build b).1,k),a,m) = ((ready b,extract a m (k*b)),1+53*k) := by
  rw [build_eq]
  change (endQuery (loop k (fun j s => nextBlock (j,s)) (start ((ready b,k),a,m))).1,
    (loop k (fun j s => nextBlock (j,s)) (start ((ready b,k),a,m))).2) = _
  rw [query_loop]
  rfl

end GMP.Cost.Chunk
