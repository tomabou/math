import NR15.Flag.Sight

/-! Evaluation on the masked physical axes realizes exactly the
functional propagated through the hub erasures. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Sight
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}


def read (z : Ids) (a : ℕ) (C : Mem F) (t i : ℕ) :=
  if future z t i < a then (0:F) else C i
def curve (z : Ids) (a : ℕ) (C : Mem F) (N t : ℕ) := Probe.row N (read z a C t)
def curves (N : ℕ) (B : Wave.Bank F) : Wave.Forms F N :=
  fun j t => Probe.row N (Patch.peek B.2 j t)

variable {C : Mem F} {B : Wave.Bank F}

theorem physical (B : Wave.Bank F) (j : ℕ) : Patch.Physical B.2 j N (curves N B j) :=
  fun _ _ => (Probe.axisAt _).symm

theorem later (p : i ≤ z.1) (j : ℕ) : i ≤ future z i j := by
  induction p using Nat.decreasingInduction with
  | self => rw [at_end]
  | of_succ i v ih =>
    rw [recurrence v]
    split <;> omega

theorem reached (p : a ≤ z.1) (φ : Dual F (Fin N → F))
    (g : ∀ i : Fin N, C i.val = φ (axis F i)) :
    curve z a C N a = φ := by
  apply LinearMap.ext
  intro v
  apply Probe.restricted
  intro i _
  rw [read,ite_eq_right (later p _).not_gt]
  exact g i

theorem erase_step {k : Fin N} (p : i < a) (h : a ≤ z.1) (e : z.2 i = k.val) :
    curve z a C N i = Direct.erase k (curve z a C N (i+1)) := by
  apply LinearMap.ext
  intro v
  apply Probe.restricted
  intro j _
  rw [Direct.reads,curve,Probe.axisAt,read,recurrence (p.trans_le h),e]
  by_cases q : j = k
  · simp [q,p]
  rw [ite_eq_right (mt Fin.ext q),ite_eq_right q]
  rfl

theorem no_visit (h : i ≤ z.1) (w : ∀ k < i, z.2 k ≠ j) :
    future z 0 j = future z i j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (by omega) (fun k l => w k (by omega)),recurrence h,
      ite_eq_right (w i (by omega)).symm]

end NR15.Flag.Ordered.Bottom.Pass.Sight
