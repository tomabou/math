import NR15.Flag.BlockQuery

/-! Apply a restricted or unrestricted linear circuit to exactly
the specified external rows. Preserve all unrelated rows and
all names outside the output set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open NR15.Root.Flag Wires
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type} {T : ι → ℝ}

abbrev Batch (F : Type) := Query F × Stack × Grid F
namespace Batch
variable {x : Batch F} {i j : ℕ}

def run (x : Batch F) : Grid F :=
  Stack.spread x.2.1 x.2.2 (fun i => Query.run x.1 (x.2.2 i))
def charge (x : Batch F) : ℝ := (x.2.1.1:ℝ) * Query.charge x.1 + 1

theorem floor (x : Batch F) : 1 ≤ charge x :=
  le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (Query.floor _)))

theorem on (g : i ∈ support x.2.1) : run x i = Query.run x.1 (x.2.2 i) :=
  Stack.spread_on g

theorem off (g : i ∉ support x.2.1) : run x i = x.2.2 i :=
  Stack.spread_off g

theorem skip (g : ∀ k ∈ Choice.keys (Query.list x.1), j ≠ Query.target x.1 k) :
    run x i j = x.2.2 i j := by
  by_cases h : i ∈ support x.2.1
  · rw [on h]
    exact Query.off g
  rw [off h]

theorem pay_run {a : ι → Batch F} (v : ∀ i, charge (a i) ≤ T i) :
    Paid F a (run ∘ a) T := by
  have t : Budget T := fun i => (floor _).trans (v i)
  let f := fun z : Batch F × ℕ => Query.run z.1.1 (z.1.2.2 z.2)
  apply spread (g:=f) (show Fixed F (fun z : Batch F => z.2.1) by circuit)
    Fixed.var.snd.snd t (U:=fun i => Query.charge (a i).1) (fun i => Query.floor _)
    (fun i => le_trans (le_add_of_nonneg_right zero_le_one) (v i))
  have q : Fixed F (fun z : Batch F × ℕ => (z.1.1,z.1.2.2 z.2)) := by circuit
  exact (q.paid _ (fun i => Query.floor _)).seq (Query.pay_run fun _ => le_rfl)

end Batch

abbrev Packet (F : Type) := (Schedule F × Choice) × (Schedule F × Mem F) × ℕ × Mem ℕ
namespace Packet
def launch (x : Packet F) : Query F :=
  (x.1,(evaluate x.2.1.1.1 x.2.1.2,x.2.2.1),x.2.2.2)

theorem pay_launch {a : ι → Packet F} (t : Budget T)
    (v : ∀ i, ((a i).2.1.1.1.1:ℝ) ≤ T i) :
    Paid F a (launch ∘ a) T := by
  have u : Fixed F (fun z : Packet F => (z.2.1.1.1,z.2.1.2)) := by circuit
  have h := (u.paid a t).seq (paid_evaluate t v)
  exact (Paid.input.pair h).thenFixed
    (show Fixed F (fun z : Packet F × Mem F => (z.1.1,(z.2,z.1.2.2.1),z.1.2.2.2)) by circuit) t

end Packet
end NR15.Flag.Numerical
