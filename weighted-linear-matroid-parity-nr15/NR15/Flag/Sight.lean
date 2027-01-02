import NR15.Flag.WaveLaunch

/-! A reverse pass over a level shares each suffix map through
persistent arrays. It records, for each physical pivot, the next
time that this pivot is used. -/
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


abbrev File := Mem ℕ × Grid ℕ
def first (z : Ids) : File := (fun _ => z.1,fun _ _ => z.1)
def tick (z : Ids) (j : ℕ) (y : File) : File :=
  let r := z.1-1-j
  let q := store y.1 (z.2 r) r
  (q,store y.2 r q)
def walk (z : Ids) := scan (first z) (tick z)
def future (z : Ids) := (walk z z.1).2

theorem step (z : Ids) (i : ℕ) : walk z (i+1) = tick z i (walk z i) := rfl

theorem off (d : k ≤ z.1) (h : z.1 ≤ i) : (walk z k).2 i = fun _ => z.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step,tick]
    dsimp only
    rw [store_other _ _ (by omega)]
    exact ih (by omega)

theorem head (h : k ≤ z.1) : (walk z k).2 (z.1-k) = (walk z k).1 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [step,tick]
    dsimp only
    rw [show z.1-(k+1) = z.1-1-k by omega,store_same]

theorem preserved (h : z.1-k ≤ i) (p : k ≤ l) (q : l ≤ z.1) :
    (walk z l).2 i = (walk z k).2 i := by
  induction l, p using Nat.le_induction with
  | base => rfl
  | succ l e ih =>
    rw [step,tick]
    dsimp only
    rw [store_other _ _ (by omega)]
    exact ih (by omega)

theorem at_end (z : Ids) (j : ℕ) : future z z.1 j = z.1 :=
  congrFun (off le_rfl le_rfl) j

theorem recurrence (h : i < z.1) (j : ℕ) :
    future z i j = if j = z.2 i then i else future z (i+1) j := by
  let k := z.1-1-i
  have g : k+1 ≤ z.1 := by unfold k;omega
  have y : z.1 - k = i+1 := by unfold k;omega
  have t : z.1 - 1 - k = i := by unfold k;omega
  rw [future,preserved (k:=k+1) (by omega) g le_rfl,
    preserved (k:=k) (i:=i+1) (by omega) (by omega) le_rfl]
  have m := head (Nat.le_of_succ_le g)
  rw [y] at m
  rw [m,step,tick]
  dsimp only
  rw [t,store_same]
  rfl

end NR15.Flag.Ordered.Bottom.Pass.Sight
