import NR15.Root.OutputWires

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

abbrev Records := (Mem ℕ × Mem Bool × Mem ℤ) × DNS.Book
def record (s : Records) (i : ℕ) (l : Lamp) : Records :=
  ((store s.1.1 i l.1,store s.1.2.1 i l.2.1,store s.1.2.2 i l.2.2),
    if l.2.1 then DNS.Book.push s.2 i else s.2)
def blank : Records := ((fun _ => 0,fun _ => false,fun _ => 0),DNS.Book.zero)
def posted (B : Pack F) := scan blank (fun i s => record s i (cell B i))
def table (s : Records) (i : ℕ) := (s.1.1 i,s.1.2.1 i,s.1.2.2 i)

theorem listed {B : Pack F} (w : i < n) : table (posted B n) i = cell B i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change table (record (posted B n) n _) i = _
    by_cases e : i = n
    · subst i; simp [record,table]
    simp only [table,record,store_other _ _ e]
    exact ih (by omega)

theorem posted_ok (B : Pack F) (n : ℕ) :
    DNS.Book.Good (posted B n).2 ((range n).filter fun i => (cell B i).2.1) := by
  induction n with
  | zero => simpa [posted,scan,blank] using DNS.Book.empty
  | succ n ih =>
    change DNS.Book.Good (if (cell B n).2.1 then DNS.Book.push (posted B n).2 n else _) _
    rw [range_add_one,filter_insert]
    split
    · exact ih.push (by simp)
    exact ih

def publish (B : Pack F) : Wires.Result F :=
  let v := posted B (size B)
  (((code B false all,v.1.1),code B true all),(size B,v.1.2),v.2.1,endAt B)

theorem listed_publish (B : Pack F) (w : i < size B) :
    ((Wires.complete (publish B)).2 i, Wires.palette (publish B) i, Wires.rates (publish B) i)
      = cell B i := listed w

theorem published (B : Pack F) :
    DNS.Stack.Lists (Wires.black (publish B))
      ((range (size B)).filter fun i => Wires.palette (publish B) i) := by
  rw [show ((range (size B)).filter fun i => Wires.palette (publish B) i) =
      (range (size B)).filter (fun i => (cell B i).2.1) from filter_congr
      (fun i t => by rw [← listed_publish B (mem_range.mp t)])]
  exact (posted_ok B _).lists

theorem publish_le (B : Pack F) : base B ≤ Wires.next (publish B) :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem lit_true (u : Bool) : Lit false u := fun h => False.elim (Bool.false_ne_true h)

def Inputs (P : Cable) (Y : Finset ℕ) (v : ℕ → I → F) (e : I → ℕ) (χ : I → Bool) :=
  ∀ u g m, (∀ j, Lit u (χ j) → m (e j) = g j) → supply Y P g v u m

end NR15.Root.Loom
