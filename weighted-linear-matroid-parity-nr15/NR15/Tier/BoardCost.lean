import NR15.Tier.StaticCost

/-! Computing the common principal block and its complement. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53
variable {I : Type*} {T : I → ℝ} {D : I → ℕ} {F : Type} [Field F] [DecidableEq F]
  {x : I → Board F}

structure Fit (x : I → Board F) (D : I → ℕ) (T : I → ℝ) : Prop extends Room D T where
  valid : ∀ i, (x i).Valid
  size : ∀ i, 2*((x i).n + 4*(x i).t + 2) ≤ D i

namespace Fit
variable (r : Fit x D T)
include r

omit [DecidableEq F] in
theorem cols (i : I) : (x i).n ≤ D i := by have := r.size i; omega
omit [DecidableEq F] in
theorem times (i : I) : (x i).t < D i := by have := r.size i; omega
theorem next (i : I) : (x i).width ≤ D i := by
  have := r.size i
  have := (r.valid i).bound
  omega

theorem some (b : Bool) :
    Paid F (fun i => (x i).raw)
      (fun i => someMask (x i).n (x i).t (x i).used (x i).label b) T := by
  let a := fun i => (x i).raw
  let U := fun i => ((x i).t:ℝ)+1
  have u : Budget U := by intro i; unfold U; simp
  let p := Paid.input (F := F) (a := a) (T := T)
  apply Paid.tabulate (n := fun i => (x i).n)
    (f := fun i => someBit (x i).t (x i).used (x i).label b)
    r.budget u 1 (by simpa using fun i => r.rect i (r.cols i) (r.times i))
    p.fst.fst ((Fixed.bit false).paid _ r.budget)
  exact paid_scan Fixed.left.fst.snd (Fixed.bit false)
    (show Fixed F (fun z : ((Raw F × ℕ) × ℕ) × Bool =>
      z.2 || (z.1.1.1.2.2.1 z.1.2 && decide (z.1.1.1.2.2.2 z.1.2 z.1.1.2 = b))) by circuit)
    (fun j : Tick (fun i => (x i).n) => (a j.1,j.2.val))
    (fun j => u j.1) (fun _ => le_add_of_nonneg_right zero_le_one)

theorem fixed :
    Paid F (fun i => (x i).raw) (fun i => (x i).fixed) T := by
  let p := Paid.input (F := F) (a := fun i => (x i).raw) (T := T)
  apply (p.fst.fst.pair ((r.some true).pair (r.some false))).seq
  exact Fixed.payTab Fixed.left (.bit false)
    (show Fixed F (fun x : (ℕ × Mem Bool × Mem Bool) × ℕ =>
      x.1.2.1 x.2 && !x.1.2.2 x.2) by circuit) _ r.budget
    (fun i => r.line _ (r.cols i))

theorem selection :
    Paid F (fun i => (x i).raw) (fun i => (x i).selection) T := by
  let p := Paid.input (F := F) (a := fun i => (x i).raw) (T := T)
  have m := (p.fst.fst.pair (p.snd.fst.pair r.fixed)).seq (r.masked r.cols _ _)
  exact (p.fst.fst.pair m).seq (r.profile (fun i => (r.valid i).pos) r.cols _)

theorem index :
    Paid F (fun i => (x i).raw) (fun i => (x i).next) T := by
  let p := Paid.input (F := F) (a := fun i => (x i).raw) (T := T)
  have le (i) := r.line i (r.cols i)
  have c : Paid F (fun i => (x i).raw) (fun i => (x i).carry) T := by
    apply (p.fst.fst.pair ((r.some true).pair r.selection)).seq
    exact Fixed.payTab Fixed.left (.bit false)
      (show Fixed F (fun x : (ℕ × Mem Bool × Mem Bool) × ℕ =>
        decide (x.2 = 0) || (x.1.2.1 x.2 && !x.1.2.2 x.2)) by circuit) _ r.budget le
  exact (c.pair p.fst.fst).seq (paid_index _ _ r.budget le)

theorem lift :
    Paid F (fun i => (x i).raw) (fun i => (x i).lifted) T := by
  let p := Paid.input (F := F) (a := fun i => (x i).raw) (T := T)
  exact (p.fst.fst.pair (p.snd.fst.pair r.selection)).seq
    (r.solve (fun i => (r.valid i).pos) r.cols _ _ (fun i => by have := r.size i; omega))

theorem shrink :
    Paid F (fun i => (x i).raw) (fun i => (x i).shrunk) T := by
  let p := Paid.input (F := F) (a := fun i => (x i).raw) (T := T)
  exact (p.fst.fst.pair (p.snd.fst.pair r.lift)).seq
    (r.square _ _ _ (fun i => (r.valid i).pos) r.cols)

theorem plan : Paid F (fun i => (x i).raw) (fun i => (x i).plan) T :=
  (r.selection.pair r.index).pair (r.lift.pair r.shrink)

end Fit
end NR15.Tier.Stream
