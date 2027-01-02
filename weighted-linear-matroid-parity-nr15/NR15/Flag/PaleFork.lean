import NR15.Flag.PaleFiber

/-! A new label stores a leaf or a fork to one old dark arm and
one physical singleton. Out-of-range ranks never read an old arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Counter
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


namespace Fork
def links (i j : ℕ) : Ids := (2,store (fun _ => j) 0 i)
def form (x : Handle) (i j : ℕ) : TagTree.Node :=
  if decide (i ≠ 0) && decide (i ≤ Bundle.count x.1) then
    TagTree.branch (links (tokenAt x i) j)
  else TagTree.leaf j

variable {A B : TagTree.Array} {S R : Finset ℕ}

theorem pair (u : TagTree.Valid A n i S k) (v : TagTree.Valid A n j R 2)
    (p : a < n) (g : A a = TagTree.branch (links i j)) :
    TagTree.Valid A n a (S ∪ R) (k+4) := by
  let D := fun l : ℕ => if l = 0 then S else R
  let K := fun l : ℕ => if l = 0 then k else 2
  have h : ∀ l < (links i j).1, TagTree.Valid A n ((links i j).2 l) (D l) (K l) := by
    intro l m
    change l < 2 at m
    interval_cases l
    · simpa only [D,K,links,store_same,ite_eq_left rfl] using u
    simpa [D,K,links,store] using v
  have w := TagTree.Valid.branch g p h
  have c : (range (links i j).1).biUnion D = S ∪ R := by
    ext y
    simp [links,mem_biUnion,D,show range 2 = ({0,1} : Finset ℕ) by decide]
  have l : 2 + ∑ i ∈ range (links i j).1, K i = k+4 := by
    simp [K,links,sum_range_succ]
    omega
  rw [c,l] at w
  exact w

variable {x : Handle} {tag : L → ℕ}
    (u : Resides d x.1 tag A n k)
    (v : TagTree.Valid B m j {j} 2)
    (r : TagTree.Agrees A B n) (l : n ≤ m)

include u v r l in
theorem valid (p : a < m) (g : B a = form x i j) :
    TagTree.Valid B m a (((labels d i).image tag) ∪ {j}) (2+(k+4)) := by
  simp only [form,u.len,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [labels]
  split at g
  next t =>
    rw [dite_eq_left t]
    have h : i ≤ d.n := t.2
    let b : Fin d.n := ⟨d.n-i,by have := t.1;omega⟩
    have c : tokenAt x i = Bundle.token x.1 b.val := by rw [tokenAt,u.len]
    rw [c] at g
    have d := pair ((u.trace b).grow r l le_rfl) v p g
    exact d.mono (by omega)
  next t =>
    rw [dite_eq_right t,image_empty,empty_union]
    exact (TagTree.Valid.leaf g p).mono (by omega)

end Fork
end NR15.Flag.Ordered.Pale.Counter

