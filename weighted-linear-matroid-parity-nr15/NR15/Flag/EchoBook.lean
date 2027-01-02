import NR15.Flag.EchoStored

/-! Two scans realize a bank of queries through any number
of already solved levels, in both color modes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Echo
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



open Sight
variable {δ : ℝ} {u : Bool}

abbrev Cascade (F : Type) := Input F × Book F
abbrev Layers (F : Type) := Mem (Grid F)
def top (z : Cascade F) := z.1.2.1.2
def enter (z : Cascade F) (k : ℕ) (Y : Layers F) : Input F :=
  (z.1.1,(z.1.2.1.1,k),Y (k+1))
def lower (z : Cascade F) (t : ℕ) (Y : Layers F) :=
  let k := top z - 1 - t
  store Y k (down (enter z k Y))
def descend (z : Cascade F) := scan (fun _ => z.1.2.2) (lower z)
def values (z : Cascade F) := descend z (top z)

def stage (z : Cascade F) (Y : Layers F) (k : ℕ) (V : Grid F) : Back F :=
  (enter z k Y,z.2 k,V)
def ascent (z : Cascade F) (Y : Layers F) :=
  scan (Y 0) (fun k V => up (stage z Y k V))
def climb (z : Cascade F) := ascent z (values z)
def reply (z : Cascade F) := climb z (top z)

def price (δ : ℝ) (p : Params) (ℓ : ℕ) := ((ℓ:ℝ)+1)*cost δ p
def safe (δ : ℝ) (z : Cascade F) :=
  ∀ k < top z, Fits δ (stage z (values z) k (climb z k)) (cost δ z.1.1) ∧
    size (z.1.2.1.1,k) ≤ quota z.1.1.2.1
variable {q : Cascade F}

theorem under (n : ℕ) (z : Cascade F) :
    descend z (n+1) = lower z n (descend z n) := rfl

theorem climbs (n : ℕ) (z : Cascade F) :
    climb z (n+1) = up (stage z (values z) n (climb z n)) := rfl

theorem stays (h : i ≤ j) (limit : j ≤ top q) (bound : top q - i ≤ k) :
    descend q j k = descend q i k := by
  induction h with
  | refl => rfl
  | @step j l ih =>
    have u : top q - 1 - j < top q - i := by
      rw [Nat.sub_sub,Nat.add_comm]
      exact Nat.sub_lt_sub_left (lt_of_le_of_lt l limit) (Nat.lt_succ_of_le l)
    have d : k ≠ top q - 1 - j := (u.trans_le bound).ne'
    rw [under,lower]
    exact (store_other _ _ d).trans (ih (Nat.le_of_succ_le limit))

theorem first (q : Cascade F) : values q (top q) = q.1.2.2 :=
  stays (i:=0) (Nat.zero_le _) le_rfl (by omega)

theorem coherent (h : k < top q) : values q k = down (enter q k (values q)) := by
  let j := top q - 1 - k
  have l : top q - 1 - j = k := by unfold j;omega
  have e : descend q (top q) k = descend q (j+1) k :=
    stays (by unfold j;omega) le_rfl (by unfold j;omega)
  have f : descend q (top q) (k+1) = descend q j (k+1) :=
    stays (by unfold j;omega) le_rfl (by unfold j;omega)
  unfold values
  rw [e,under,lower]
  dsimp only [enter]
  rw [l,store_same,f]

end NR15.Flag.Ordered.Bottom.Pass.Echo
