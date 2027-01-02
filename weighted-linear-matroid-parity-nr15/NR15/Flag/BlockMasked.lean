import NR15.Flag.BlockOutside
import NR15.Flag.OrderedLinear

/-! Filter the pivot coefficients once, after evaluating the raw
probe. Distinct emitted columns have distinct output addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open NR15.Root.Flag Wires
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type*} {T : ι → ℝ}


abbrev Masked (F : Type) := Query F × ℤ × Mem ℤ

namespace Masked
open NR15.Flag.Ordered.TF

variable {x : Masked F} {i j : ℕ} {m : Mem F}
  {e : I → ℕ} {w : Sequence I F} {s : Schedule F}

theorem distinct (h : Wires.Computes e Set.univ Set.univ w s)
    (g : Function.Injective e) (u : LinearIndependent F (emitted w)) :
    Set.InjOn s.2 (range w.length) := by
  intro i mi j mj r
  have a := mem_range.mp mi
  have b := mem_range.mp mj
  have d : emitted w ⟨i,a⟩ = emitted w ⟨j,b⟩ := by
    ext k
    let m := Skew.axis F (e k)
    have t (l : I) (_ : l ∈ Set.univ) : m (e l) = Skew.axis F k l := by
      simp [m,Skew.axis,Pi.single_apply,g.eq_iff]
    have p := h m _ t i a (Set.mem_univ _)
    rw [r,h m _ t j b (Set.mem_univ _),Skew.axis_dot,Skew.axis_dot] at p
    exact p.symm
  exact congrArg Fin.val (u.injective d)

def atWire (x : Masked F) (j : ℕ) := (Query.plan x.1).2 j
def value (x : Masked F) (j : ℕ) :=
  if x.2.2 j ≤ x.2.1 then Query.probe x.1 (atWire x j) else 0
def trim (x : Masked F) :=
  scatter (Query.list x.1).2.1 (atWire x ∘ Choice.keep (Query.list x.1))
    (value x ∘ Choice.keep (Query.list x.1)) (fun _ => 0)
def task (x : Masked F) : Query F :=
  (x.1.1,(trim x,x.1.2.1.2),x.1.2.2)

theorem at_wire (u : j ∈ Choice.keys (Query.list x.1))
    (d : Set.InjOn (atWire x) (Choice.keys (Query.list x.1))) :
    trim x (atWire x j) = value x j := by
  obtain ⟨i,g,rfl⟩ := mem_image.mp u
  refine scatter_on (dest:=atWire x ∘ Choice.keep (Query.list x.1))
    (f:=value x ∘ Choice.keep (Query.list x.1)) (mem_range.mp g) ?_
  intro k q e
  exact congrArg (value x) (d (mem_image_of_mem _ g)
    (mem_image_of_mem _ (mem_range.mpr q)) e).symm

theorem pay_trim {a : ι → Masked F} (t : Budget T)
    (v : ∀ i, ((Query.list (a i).1).2.1:ℝ) ≤ T i) :
    Paid F a (trim ∘ a) T :=
  pay_scatter (show Fixed F (fun z : Masked F => (Query.list z.1).2.1) by circuit)
    (show Fixed F (fun z : Masked F × ℕ =>
      atWire z.1 (Choice.keep (Query.list z.1.1) z.2)) by circuit)
    (show Fixed F (fun z : Masked F × ℕ =>
      value z.1 (Choice.keep (Query.list z.1.1) z.2)) by circuit)
    (show Fixed F (fun _ : Masked F => fun _ : ℕ => (0:F)) by circuit) t v

theorem pay_task {a : ι → Masked F} (t : Budget T)
    (v : ∀ i, ((Query.list (a i).1).2.1:ℝ) ≤ T i) :
    Paid F a (task ∘ a) T :=
  (Paid.input.pair (pay_trim t v)).thenFixed
    (show Fixed F (fun z : Masked F × Mem F =>
      (z.1.1.1,(z.2,z.1.1.2.1.2),z.1.1.2.2)) by circuit) t

end Masked
end NR15.Flag.Numerical
