import Rank2.OnlineMerge.Fork
import Rank2.OnlineMerge.Leaf
import Rank2.Merge.Tree

/-! Halve the capacity, stopping on an empty query. At each internal
node both new index intervals are obtained with one minimum and one
subtraction. The program is total even for too short an alphabet. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast OnlineFast
variable {d t s n l k c u r M : ℕ} {B : UniformMM.Config}

abbrev Part (d t n c u r : ℕ) := ∀ s : ℕ, s ≤ n → Proc d t s c u r

def recast (e : l = s) (p : Proc d t l c u r) : Proc d t s c u r := e ▸ p

theorem read_recast {p : Proc d t l c u r} (e : l = s) (hp : AtLeast p l) :
    AtLeast (recast e p) s := by subst s;exact hp

@[macro_inline] def castEC {a b : ℕ} {p : Proc d t l c u r}
    (e : l = s) (x : EC p a b) : EC (recast e p) a b := by subst s;exact x

noncomputable def blank (d t s c u r : ℕ) : Proc d t s c u r :=
  .tab fun _ => .lit false

noncomputable def unit (k d t c u r : ℕ) : Part d t 1 c u r :=
  fun s _ => if h : 1=s then recast h (leaf k d t c u r) else blank d t s c u r

noncomputable def branch (B : UniformMM.Config) (M : ℕ) (p : Part d t n c u r) :
    Part d t (2*n) c u r :=
  fun s hs =>
    if s=0 then blank d t s c u r else
    let j := min n s
    let i := s-j
    recast (show j+i=s by unfold i j;omega)
      (fork (p j (min_le_left ..)) (p i (by unfold i j;omega))
        (kit B (j+i) c u r ((1+c)*(2*n)) M))

noncomputable def tree (B : UniformMM.Config) (k d t c u r M : ℕ) :
    ∀ n, Dyad n → Part d t n c u r :=
  bisect (R:=fun n _ => Part d t n c u r)
    (fun _ => unit k d t c u r) (fun _ _ ih => branch B M (ih ()))

theorem leaf_read (k d t c u r : ℕ) : AtLeast (leaf k d t c u r) 1 := by
  unfold leaf
  split
  · unfold bottom endpoint
    apply AtLeast.weaken (AtLeast.seq (AtLeast.none _)
      (AtLeast.seq (AtLeast.none _) (AtLeast.tab _)))
    rw [Fintype.card_fin]
  · exact (Fintype.card_fin 1) ▸ AtLeast.tab _

theorem read_unit (k d t c u r : ℕ) (hs : s ≤ 1) : AtLeast (unit k d t c u r s hs) s := by
  unfold unit
  split
  · exact read_recast _ (leaf_read k d t c u r)
  · apply AtLeast.weaken (AtLeast.tab _)
    rw [Fintype.card_fin]

theorem read_branch (B : UniformMM.Config) (M : ℕ) (p : Part d t n c u r)
    (hs : s ≤ 2*n) : AtLeast (branch B M p s hs) s := by
  unfold branch
  split
  · apply AtLeast.weaken (AtLeast.tab _)
    rw [Fintype.card_fin]
  · exact read_recast _ (fork_read _)

theorem read_tree (B : UniformMM.Config) (k d t c u r M : ℕ) (hn : Dyad n)
    (hs : s ≤ n) : AtLeast (tree B k d t c u r M n hn s hs) s := by
  refine dyadic (X:=fun n => ∀ (hn : Dyad n) (hs : s ≤ n),
    AtLeast (tree B k d t c u r M n hn s hs) s) ?_ ?_ hn hn hs
  · intro h h'
    rw [tree,bisect_one]
    exact read_unit _ _ _ _ _ _ _
  · intro i hi _ h h'
    rw [tree,bisect_two _ _ hi]
    exact read_branch _ _ _ _

end Rank2.OnlineMerge
