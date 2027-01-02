import NR53.MinorProbe
import NR53.ReelMeter

/-! The numerical predicate uses four cell reads, two products, one subtraction, and a single field test. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section

def good (a b : Mem F) (v : Arc) := decide (minor a b v.1 v.2 ≠ 0)

theorem fixed_good {a b : X → Mem F} {v : X → Arc}
    (h : Fixed F a) (g : Fixed F b) (k : Fixed F v) :
    Fixed F (fun i => good (a i) (b i) (v i)) := by
  apply (((((h.get k.fst).mul (g.get k.snd)).sub
    ((h.get k.snd).mul (g.get k.fst))).isZero).neg).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [good,minor]
  exact decide_eq_true_iff.symm

namespace Pair

def test (z : Marked F × ℕ) :=
  good (z.1.1.1 (head (z.1.1.2 z.1.2.1))) (z.1.1.1 z.2) z.1.2

def whichRow (p : Pair F) :=
  p.sample.find? (fun i => test (p.raw,p.s.rc i))

def answer (p : Pair F) : Opt Arc := option (0,0) (edge p.s.rc) p.found

def finish (z : Marked F × Opt ℕ) : Opt Arc :=
  let l := z.1.1.2 z.1.2.1
  if 0 < l.1 && z.2.1 then (true,head l,z.2.2) else (false,0,0)

theorem fixed_finish : Fixed F (finish (F := F)) := by
  let v := Fixed.var (F := F) (X := Marked F × Opt ℕ)
  let l := v.fst.fst.snd.get v.fst.snd.fst
  exact ((((Fixed.num 0).lt l.fst).both v.snd.fst).branch
    ((Fixed.bit true).pair ((fixed_head l).pair v.snd.snd))
    ((Fixed.bit false).pair ((Fixed.num 0).pair (.num 0))))

theorem exact (p : Pair F) :
    finish (p.raw,option 0 p.s.rc p.whichRow) = p.answer := by
  have e (k i : p.s.R) (h : head (p.s.col (p.s.cc p.x)) = p.s.rc k) :
      test (p.raw,p.s.rc i) = decide (minor (p.s.M k) (p.s.M i) p.x p.y ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [test,raw,Sheet.input,h,good,minor,p.s.entry]
    exact decide_eq_true_iff.symm
  unfold finish answer found probe whichRow
  simp only [raw,Sheet.input,p.s.column,length]
  cases h : p.s.D p.x with
  | nil => simp [option]
  | cons k l =>
    have b : (fun i => test ((p.s.input,p.s.cc p.x,p.s.cc p.y),p.s.rc i)) =
        fun i => decide (minor (p.s.M k) (p.s.M i) p.x p.y ≠ 0) :=
      funext fun i => e k i (by simp [p.s.column,h])
    unfold Sheet.input at b
    rw [b]
    simp only [List.head?_cons,List.length_cons,Nat.succ_pos,decide_true,
      Bool.true_and,head_cons]
    change (if (option 0 p.s.rc _).1 then _ else _) =
      option _ _ (Option.map _ (List.find? _ (pool p.s.D p.x p.y)))
    unfold sample
    cases (pool p.s.D p.x p.y).find? (fun i =>
      decide (minor (p.s.M k) (p.s.M i) p.x p.y ≠ 0)) <;> rfl

end Pair

end

/-! A single program for all sparse probes, with a linear bound in the support size of the child. -/
namespace Pair

theorem fixed_test : Fixed F (test (F := F)) := by
  let v := Fixed.var (F := F) (X := Marked F × ℕ)
  exact fixed_good (v.fst.fst.fst.get (fixed_head
    (v.fst.fst.snd.get v.fst.snd.fst))) (v.fst.fst.fst.get v.snd) v.fst.snd

theorem paid_probe : Paid F raw answer (cost (F := F)) := by
  have b (i : Pair F) : (i.sample.length:ℝ) ≤ 2*cost i := by
    have e : i.sample.length ≤ 2*(i.s.D i.x).length + 1 := pool_length _ _ _
    unfold cost
    exact_mod_cast (by omega : i.sample.length ≤ 2*((i.s.D i.x).length+1))
  have low (i : Pair F) : 1 ≤ 2*cost i := by linarith [budget i]
  have w : Paid F raw (fun i => option 0 i.s.rc i.whichRow)
      (fun i : Pair F => 2*cost i) :=
    paid_find (l := sample) (f := fun i => i.s.rc)
      (q := fun i j => test (i.raw,i.s.rc j)) low b
      (paid_sample.mono (fun i => by linarith [budget i]))
      ((Fixed.num 0).paid _ low) fixed_test (fun _ _ _ => rfl)
  exact ((Paid.input.pair (w.grow 2 (U := cost) (by simp))).thenFixed
    fixed_finish budget).congr exact

end Pair

/-! A common potential for both traversals of the oriented forest. Unseen supports are charged to emitted records. -/
section

abbrev Input (F : Type) := Arrays F × Arcs
structure Forest (F : Type) [Field F] where
  s : Sheet F
  es : List (s.C × s.C)
  child : (es.map Prod.fst).Nodup
  cols : List s.C
  cover : ∀ v, v ∈ cols

namespace Forest
variable (g : Forest F)
abbrev Link := g.s.C × g.s.C
def raw : Input F := (g.s.input,edges g.s.cc g.es)
def cost : ℝ := (g.es.length:ℝ) + nnz g.cols g.s.D + 1
def trace (l : List g.Link) := build g.s.M g.s.D l
def work (l : List g.Link) :=
  l.length + nnz (l.map Prod.fst) g.s.D + (g.trace l).2.length

omit [DecidableEq F] in
theorem budget : Budget (cost (F := F)) := by
  intro i
  simp only [cost,le_add_iff_nonneg_left]
  positivity

theorem total : (g.work g.es:ℝ) ≤ (2:ℕ)*g.cost := by
  have c : nnz (g.es.map Prod.fst) g.s.D ≤ nnz g.cols g.s.D := by
    unfold nnz
    rw [← List.sum_toFinset _ g.child]
    exact sum_support _ g.cover _
  have e := build_length g.s.M g.s.D g.es
  have f := sum_support g.s.D g.cover (g.trace g.es).1
  unfold trace at f
  unfold work cost trace
  exact_mod_cast (by omega : g.es.length + nnz (g.es.map Prod.fst) g.s.D +
    (build g.s.M g.s.D g.es).2.length ≤ 2 * (g.es.length + nnz g.cols g.s.D + 1))

abbrev Spot (F : Type) [Field F] := Place (es (F := F))
def atLink (i : Spot F) : Pair F := ⟨i.1.s,(current i).1,(current i).2⟩
def extra (i : Spot F) : ℝ :=
  ((i.1.trace (current i :: back i)).2.length : ℝ) - (i.1.trace (back i)).2.length

theorem amount (i : Spot F) : spent work i = (atLink i).cost + extra i := by
  unfold spent work Pair.cost extra atLink
  simp only [List.length_cons,List.map_cons,nnz,List.sum_cons]
  push_cast
  ring

theorem below (i : Spot F) : (atLink i).cost ≤ spent work i := by
  rw [amount]
  apply le_add_of_nonneg_right
  apply sub_nonneg.mpr
  apply Nat.cast_le.mpr
  rcases h : current i with ⟨x,y⟩
  simp only [trace,build]
  split
  · exact le_rfl
  · simp; omega

theorem low : Budget (spent (l := es (F := F)) work) :=
  fun i => (Pair.budget _).trans (below i)

end Forest

end

end NR53.Transfer
