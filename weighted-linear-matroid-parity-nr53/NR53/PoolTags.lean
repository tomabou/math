import NR53.PoolLift
import NR53.BranchAccess

/-! Two scalar selectors identify the physical procedure, the row subroutine and the column subroutine. Slots inside a subroutine have their own scalar selector. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable [DecidableEq F] {J : Type*} {T : J → ℝ}
variable {X : Type}
open Branch
namespace Requests
variable {U V : Type} {q : Requests F X Y J}
variable {A : Type} {L : Requests F X Y J} {R : Requests F A Y J}
    {E : J → Grid F} {s : ℝ} {N j ht : J → ℕ} {τ : J → Tags}
    {r : J → Request U V}
variable {W Z : Type} {K : Type*} {e : K → Request U V}

structure Link (F X A Y U V W Z : Type) [Field F] [DecidableEq F] where
  arg : Port F U W
  ans : Port F V Z
  left : Plug F X Y W Z
  right : Plug F A Y W Z
  outer : W → Bool
  row : W → Bool
  test : Fixed F outer
  pick : Fixed F row
  main : ∀ u, outer (arg.put u) = true
  onLeft : ∀ (l : Requests F X Y J) (s : ℝ) (h : J → ℕ) (i : l.Side),
    outer (l.side left h s i).arg = false ∧ row (l.side left h s i).arg = true
  onRight : ∀ (l : Requests F A Y J) (s : ℝ) (h : J → ℕ) (i : l.Side),
    outer (l.side right h s i).arg = false ∧ row (l.side right h s i).arg = false

abbrev Args (F X A U : Type) := Blank.Box U (Blank.Box (InSide F X) (InSide F A))
abbrev Values (F Y V : Type) := Blank.Box V (Blank.Box (OutSide F Y) (OutSide F Y))

def tags (x : Blank F X) (a : Blank F A) (y : Blank F Y)
    (u : Blank F U) (v : Blank F V) :
    Link (J:=J) F X A Y U V (Args F X A U) (Values F Y V) := by
  let p := Two.join u ((sideX x).box (sideX a))
  let g := Two.join v ((sideY y).box (sideY y))
  let d := Two.join (sideX x) (sideX a)
  let m := Two.join (sideY y) (sideY y)
  let r := d.through p.r
  let t := m.through g.r
  refine ⟨p.l,g.l,plug x y r.l t.l,plug a y r.r t.r,p.tag,r.tag,p.test,r.test,p.left,?_,?_⟩
  · intro l w h i
    obtain ⟨j,b⟩ := exposed l w h x y r.l t.l i
    rw [b]
    exact ⟨p.right _,r.left _⟩
  · intro l w h i
    obtain ⟨j,b⟩ := exposed l w h a y r.r t.r i
    rw [b]
    exact ⟨p.right _,r.right _⟩

def all (p : Link (J:=J) F X A Y U V W Z) (r : J → Request U V) (e : K → Request U V)
    (L : Requests F X Y J) (R : Requests F A Y J) (s : ℝ) (ht : J → ℕ) :=
  Sum.elim (fun i => p.arg.move p.ans (Sum.elim r e i)) (levels L R s ht p.left p.right)

/-! Recursive recovery on any prepared hierarchy. The closure hypothesis identifies the actual queried child within the same hierarchy and never assumes a program that solves that child. -/
section
variable {f : U → Bool}

section

structure Tree (L : Requests F X Y J) (R : Requests F A Y J) (E : J → Grid F)
    (N j : J → ℕ) (τ : J → Tags) (s : ℝ) (r : J → Request U V) (ht : J → ℕ)
    (T : J → ℝ) (e : K → Request U V) (f : U → Bool) : Prop where
  stage : L.Stage R E N j τ s r ht T
  branch : Fixed F f
  internal : ∀ i, f (r i).arg = true
  external : ∀ k, f (e k).arg = false
  time : Budget fun k => (e k).time
  tip : Paid F (fun k => (e k).arg) (fun k => (e k).val) (fun k => (e k).time)
  emptyL : Fixed F (fun _ : Pool F × X => L.emptyId)
  emptyR : Fixed F (fun _ : Pool F × A => R.emptyId)
  viaL : L.Children (Set.range (Sum.elim r e)) ht
  viaR : R.Children (Set.range (Sum.elim r e)) ht

namespace Tree
variable (t : L.Tree R E N j τ s r ht T e f)
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (p : Link (J:=J) F X A Y U V W Z) {o : Z}
include t prod hs

theorem matrix : System F o (Set.range (all p r e L R s ht))
    (levels L R s ht p.left p.right) := by
  have a : ∀ c, c ∈ Set.range (Sum.elim r e) →
      p.arg.move p.ans c ∈ Set.range (all p r e L R s ht) :=
    fun _ ⟨i,b⟩ => ⟨.inl i,congrArg (p.arg.move p.ans) b⟩
  have g := t.stage.setup
  have l : System F o (Set.range (all p r e L R s ht)) (L.side p.left ht s) :=
    side_system p.left prod hs t.emptyL (fun i => (g i).lt) (fun i => (g i).pos)
      ht (t.viaL.lift p.arg p.ans (fun i => (g i).lt) a) (fun i => ⟨.inr (.inl i),rfl⟩)
  have m : System F o (Set.range (all p r e L R s ht)) (R.side p.right ht s) :=
    side_system p.right prod hs t.emptyR (fun i => (g i).rt)
      (fun i => (g i).pos.trans_eq (g i).dim.symm)
      ht (t.viaR.lift p.arg p.ans (fun i => (g i).rt) a) (fun i => ⟨.inr (.inr i),rfl⟩)
  exact l.split m p.pick (fun i => (p.onLeft L s ht i).2) (fun i => (p.onRight R s ht i).2)

theorem combined : System F o (Set.range (all p r e L R s ht)) (all p r e L R s ht) := by
  let D := Set.range (all p r e L R s ht)
  have a : System F o D (fun i => p.arg.move p.ans (r i)) :=
    t.stage.system prod hs p.arg p.ans p.left p.right
      (fun i => ⟨.inr (.inl i),rfl⟩) (fun i => ⟨.inr (.inr i),rfl⟩)
  have b : System F o D (fun k => p.arg.move p.ans (e k)) :=
    terminals e t.time t.tip p.arg p.ans
  have u : System F o D (fun i => p.arg.move p.ans (Sum.elim r e i)) := by
    have m := a.split b (p.arg.read.seq t.branch)
      (fun i => by rw [Port.move,p.arg.back,t.internal])
      (fun k => by rw [Port.move,p.arg.back,t.external])
    convert m using 1
    funext i
    cases i <;> rfl
  refine u.split (t.matrix prod hs p) p.test (fun i => p.main _) ?_
  rintro (i|i)
  · exact (p.onLeft L s ht i).1
  · exact (p.onRight R s ht i).1

end Tree

end

/-! All internal and terminal requests share a single bounded recursion. No implementation of a descendant is a premise. The entry point is supplied only with its raw argument and a depth allowance. -/
namespace Tree
variable (t : L.Tree R E N j τ s r ht T e f)
    (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)

include t prod hs

theorem budget : Budget fun i => (Sum.elim r e i).time := by
  rintro (i|k)
  · have h : 1 ≤ Batch.load s := le_add_of_nonneg_right
      (mul_nonneg (zero_le_two.trans (Batch.factor_low hs)) (by positivity))
    have a := one_le_mul_of_one_le_of_one_le h (t.stage.budget prod hs i)
    have b (q : Requests F X Y J) : 0 ≤ q.batch.sumFee i := sum_nonneg fun _ _ => q.nn _ _
    have c : 0 ≤ R.batch.sumFee i := sum_nonneg fun _ _ => R.nn _ _
    exact (a.trans (le_add_of_nonneg_right (add_nonneg (b L) c))).trans (t.stage.cap i)
  · exact t.time k

theorem paid (x : Blank F X) (a : Blank F A) (y : Blank F Y)
    (u : Blank F U) (v : Blank F V) {H : Type*} (entry : H → J ⊕ K)
    (fuel : H → ℕ) (h : ∀ i, (Sum.elim r e (entry i)).height < fuel i) :
    Paid F (fun i => ((Sum.elim r e (entry i)).arg,fuel i))
      (fun i => (Sum.elim r e (entry i)).val) (fun i => (Sum.elim r e (entry i)).time) := by
  let p := tags (J:=J) x a y u v
  let o := v.box ((sideY y).box (sideY y))
  have g := t.combined (o:=o.val) prod hs p
  exact g.atPort o.fixed p.arg p.ans (fun i => Sum.elim r e (entry i))
    (fun i => .inl (entry i)) (fun _ => rfl) fuel h ((t.budget prod hs).pull entry)

end Tree

end

end Requests
end Pool

end NR53.Substitute
