import NR15.Flag.TagBranch

/-! Certificates remain valid when newer records are appended,
and the interpreter needs only an upper bound on the work. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b c : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}
variable {x y z : Frames} {v : Mark} {t u : Array} {g : Book} {w : Ids}


def Agrees (t u : Array) (n : ℕ) := ∀ i < n, u i = t i

def Valid (t : Array) (n a : ℕ) (S : Finset ℕ) (k : ℕ) :=
  ∀ u, Agrees t u n → Returns u a S k

theorem Valid.grow (h : Valid t n a S k) (r : Agrees t u n)
    (p : n ≤ m) (q : k ≤ l) : Valid u m a S l := by
  intro v e x Q g b
  obtain ⟨_,a,c⟩ := h v (fun i y => (e _ (y.trans_le p)).trans (r _ y)) x b
  exact ⟨_,a.trans_le q,c⟩

theorem Valid.mono (h : Valid t n a S k) (q : k ≤ l) : Valid t n a S l :=
  h.grow (fun _ _ => rfl) le_rfl q

theorem Valid.leaf (h : t a = TagTree.leaf i) (d : a < n) : Valid t n a {i} 2 :=
  fun _ e => visit ((e _ d).trans h)

theorem Valid.branch {D : ℕ → Finset ℕ} {K : ℕ → ℕ}
    (h : t a = TagTree.branch w) (d : a < n)
    (yes : ∀ i < w.1, Valid t n (w.2 i) (D i) (K i)) :
    Valid t n a ((range w.1).biUnion D) (2 + ∑ j ∈ range w.1, K j) :=
  fun _ e => joined ((e _ d).trans h) (fun i b => yes i b _ e)

def nil : Frames := (0,fun _ => (0,0))
def beginAt (a : ℕ) : State := (push nil (a,0),Book.zero)
def read (t : Array) (a n : ℕ) := (loop t (beginAt a) n).2.1

theorem end_loop (x : State) (e : x.1.1 = 0) (n : ℕ) : loop t x n = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [more,ih,step,ite_eq_left e]

theorem Valid.read (h : Valid t n a S k) (d : k ≤ l) :
    Stack.Lists (TagTree.read t a l) S := by
  obtain ⟨c,b,x,e,p,q⟩ := h t (fun _ _ => rfl) nil Book.empty
  rw [empty_union] at q
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (b.le.trans d)
  rw [TagTree.read,beginAt,again,e,end_loop x p.1.symm]
  exact q.lists

end NR15.Flag.TagTree
