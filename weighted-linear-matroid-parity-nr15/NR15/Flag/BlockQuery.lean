import NR15.Flag.Scatter

/-! A forward pass of a linear circuit on one external probing row,
followed by the physical projection onto the new hyperplane. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open NR15.Root.Flag Wires
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type} {T : ι → ℝ}

abbrev Choice := Bool × Stack
namespace Choice

def keep (x : Choice) (j : ℕ) := if x.1 then x.2.2 j else j
def keys (x : Choice) := (range x.2.1).image (keep x)
def all (n : ℕ) : Choice := (false,n,fun _ => 0)
def some (s : Stack) : Choice := (true,s)

theorem all_keys (n : ℕ) : keys (all n) = range n := by
  ext i; simp [keys,keep,all]

theorem some_keys (s : Stack) : keys (some s) = support s := rfl

end Choice

abbrev Query (F : Type) := (Schedule F × Choice) × (Mem F × ℕ) × Mem ℕ
namespace Query

variable {x : Query F} {m : Mem F} {i j : ℕ}
def plan (x : Query F) := x.1.1
def list (x : Query F) := x.1.2
def probe (x : Query F) := x.2.1.1
def origin (x : Query F) := x.2.1.2
def target (x : Query F) := x.2.2
def response (x : Query F) (m v : Mem F) (j : ℕ) :=
  let k := (plan x).2 j
  v k - probe x k * m (origin x)
def write (x : Query F) (m v : Mem F) :=
  scatter (list x).2.1 (target x ∘ Choice.keep (list x))
    (response x m v ∘ Choice.keep (list x)) m
def run (x : Query F) (m : Mem F) := write x m (evaluate (plan x).1 m)

theorem off (h : ∀ j ∈ Choice.keys (list x), i ≠ target x j) :
    run x m i = m i :=
  scatter_off fun _ q => h _ (mem_image_of_mem _ (mem_range.mpr q))

theorem read (h : j ∈ Choice.keys (list x)) (d : Set.InjOn (target x) (Choice.keys (list x))) :
    run x m (target x j) =
      response x m (evaluate (plan x).1 m) j := by
  obtain ⟨i,g,rfl⟩ := mem_image.mp h
  refine scatter_on (dest:=target x ∘ Choice.keep (list x))
    (f:=response x m _ ∘ Choice.keep (list x)) (mem_range.mp g) ?_
  intro k q e
  exact congrArg (response x m (evaluate (plan x).1 m)) (d (mem_image_of_mem _ g)
    (mem_image_of_mem _ (mem_range.mpr q)) e).symm

def charge (x : Query F) : ℝ := (plan x).1.1 + ((list x).2.1:ℝ) + 1

theorem floor (x : Query F) : 1 ≤ charge x := by unfold charge; simp; positivity

theorem pay_run {a : ι → Query F × Mem F}
    (v : ∀ i, charge (a i).1 ≤ T i) : Paid F a (fun i => run (a i).1 (a i).2) T := by
  have u : Budget T := fun i => (floor _).trans (v i)
  have q : Paid F a (fun i => evaluate (plan (a i).1).1 (a i).2) T := by
    have z : Fixed F (fun t : Query F × Mem F => ((plan t.1).1,t.2)) := by circuit
    apply (z.paid a u).seq (paid_evaluate u _)
    intro i; refine le_trans ?_ (v i)
    unfold charge; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one
  let w := fun z : (Query F × Mem F) × Mem F => (list z.1.1).2.1
  let f := fun z : ((Query F × Mem F) × Mem F) × ℕ =>
    response z.1.1.1 z.1.1.2 z.1.2 (Choice.keep (list z.1.1.1) z.2)
  let d := fun z : ((Query F × Mem F) × Mem F) × ℕ =>
    target z.1.1.1 (Choice.keep (list z.1.1.1) z.2)
  apply (Paid.input.pair q).seq (pay_scatter (show Fixed F w by unfold w; circuit)
    (show Fixed F d by unfold d; circuit) (show Fixed F f by unfold f; circuit)
    Fixed.var.fst.snd u _)
  intro i; refine le_trans ?_ (v i)
  unfold charge w; dsimp; linarith [Nat.cast_nonneg (α:=ℝ) (plan (a i).1).1.1]

end Query
end NR15.Flag.Numerical
