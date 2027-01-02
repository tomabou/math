import NR53.BucketKeep
import NR53.TapeOrder

/-! Implement the descending parent order, with retirement breaking
the sole possible tie. The array key is fetched via the old parent. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

def homeSeat (a : ArmIndex) (i : ℕ) := a.2.2.2 (predOf a i)
def drops (j i : ℕ) := decide (j = i+1)
def ahead (a : ArmIndex) (j i k : ℕ) :=
  earlier (homeSeat a k) (homeSeat a i) ||
    (!earlier (homeSeat a i) (homeSeat a k) && drops j i && !drops j k)

def pr (c : Config V) (t : UMP.HI.State V F) (x : V) := c.rank t (t.parent x)

def ordered (c : Config V) (t : UMP.HI.State V F) (x y : V) :=
  decide (pr c t y < pr c t x) || (pr c t x == pr c t y && (t.retired x || !t.retired y))

omit [Field F] [DecidableEq F] [Fintype V] in
theorem batch_perm (c : Config V) (t : UMP.HI.State V F) (nd : (entrances t f.arms).Nodup) :
    (t.batch c f).Perm (entrances t f.arms) := by
  change ((entrances t f.arms).dedup.mergeSort (ordered c t)).Perm _
  rw [List.dedup_eq_self.mpr nd]
  exact List.mergeSort_perm _ _

omit [Field F] [DecidableEq F] [Fintype V] in
theorem batch_sorted (c : Config V) (t : UMP.HI.State V F) (f : UMP.HI.Fork V) :
    (t.batch c f).Pairwise (fun x y => ordered c t x y = true) := by
  apply List.pairwise_mergeSort
  · intro i j k
    simp only [ordered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq,Bool.not_eq_true']
    grind
  · intro i j
    simp only [ordered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq,Bool.not_eq_true']
    grind

structure SortedKeys (e : V → ℕ) (a : ArmIndex) (j : ℕ) (c : Config V)
    (t : UMP.HI.State V F) (f : UMP.HI.Fork V) : Prop where
  agrees : ∀ x ∈ entrances t f.arms, ∀ y ∈ entrances t f.arms,
    earlier (homeSeat a (e x)) (homeSeat a (e y)) = decide (pr c t x < pr c t y)
  retiring : ∀ x ∈ entrances t f.arms, drops j (e x) = t.retired x
  tie : ∀ x ∈ entrances t f.arms, ∀ y ∈ entrances t f.arms, x ≠ y →
    pr c t x = pr c t y → t.retired x ≠ t.retired y

omit [Field F] [DecidableEq F] [Fintype V] in
theorem SortedKeys.increasing (g : SortedKeys e a j c t f)
    (nd : (entrances t f.arms).Nodup) : Tape.Increasing e (ahead a j) (t.batch c f) := by
  have b := (batch_perm c t nd).nodup_iff.mpr nd
  refine ⟨b,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ ((batch_sorted c t f).and b)
    intro x y hx hy l
    rw [batch_in] at hx hy
    simp only [ahead,g.agrees x hx y hy,g.agrees y hy x hx,g.retiring x hx,g.retiring y hy]
    have tie := g.tie x hx y hy l.2
    have ord := l.1
    simp only [ordered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,
      Bool.not_eq_false',decide_eq_false_iff_not] at ord ⊢
    grind
  · intro x hx
    rw [batch_in] at hx
    simp [ahead,g.agrees x hx x hx]

end NR53.Ordinary.HI
