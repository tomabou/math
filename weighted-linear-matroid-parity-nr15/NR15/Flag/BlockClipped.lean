import NR15.Flag.BlockMasked

/-! The same filtered projection serves the large and small passes.
A single preprocessing step handles all external probes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open NR15.Root.Flag Wires
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type*} {T : ι → ℝ}


abbrev Clipped (F : Type) := Packet F × ℤ × Mem ℤ
namespace Clipped
open NR15.Flag.Ordered.TF

def masked (x : Clipped F) : Masked F := (x.1.launch,x.2)
def query (x : Clipped F) : Query F := Masked.task (masked x)
def cost (x : Clipped F) : ℝ := x.1.2.1.1.1.1 + ((x.1.1.2.2.1):ℝ) + 1

variable {x : Clipped F} {m : Mem F} {j : ℕ}
  {e : I → ℕ} {w : Sequence I F} {f v : I → F} {U : Set I}

theorem at_index (c : Packet.Valid e U w v x.1)
    (b : Function.Injective e) (u : LinearIndependent F (emitted w))
    (len : Choice.keys x.1.1.2 ⊆ range w.length)
    (read : ∀ i ∈ U, m (e i) = f i) (h : j < w.length)
    (t : j ∈ Choice.keys x.1.1.2) :
    Query.run (query x) m (x.1.2.2.2 j) = f ⬝ᵥ w[j].1 -
      (if x.2.2 j ≤ x.2.1 then v ⬝ᵥ w[j].1 else 0) * m x.1.2.2.1 := by
  have d : Set.InjOn x.1.1.1.2 (Choice.keys x.1.1.2) := by
    rw [c.same]
    exact (Masked.distinct c.probe b u).mono len
  refine (Query.read (x:=query x) (m:=m) t c.injective).trans ?_
  change evaluate x.1.1.1.1 m (x.1.1.1.2 j) -
    Masked.trim (masked x) (Masked.atWire (masked x) j) * m x.1.2.2.1 = _
  rw [c.main m f read j h t,Masked.at_wire (x:=masked x) t d,Masked.value]
  change _ - (if x.2.2 j ≤ x.2.1 then
      evaluate x.1.2.1.1.1 x.1.2.1.2 (x.1.1.1.2 j) else 0) * _ = _
  rw [c.same,c.probe _ v (fun i _ => c.row i) j h (Set.mem_univ _)]

theorem pay_query {a : ι → Clipped F} (v : ∀ i, cost (a i) ≤ T i) :
    Paid F a (query ∘ a) T := by
  have t : Budget T := fun i => le_trans (by unfold cost; simp; positivity) (v i)
  let b := fun x : Clipped F => x.1
  have p := Packet.pay_launch (a:=b) (T:=cost) (fun i => by unfold cost; simp; positivity)
    (fun i => le_add_of_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)) zero_le_one)
  have q : Paid F a (fun i => masked (a i)) T :=
    (Paid.input.fst.seq ((p.pull a).mono v)).pair Paid.input.snd
  refine q.seq (Masked.pay_task t ?_)
  intro i
  apply le_trans _ (v i)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)) zero_le_one

end Clipped
end NR15.Flag.Numerical
