import NR15.Flag.VaultLabel

/-! One readout supplies the rank, wage and label list of
every physical address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Vault
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

abbrev Receipt := Mem ℕ × Mem ℤ × Mem Ids
def output (x : Addr F) : Receipt := (ranks x,costs x,expose x)
abbrev Pack (F : Type) := Shelf F × ℕ × ℕ
def deliver (x : Pack F) := output (x,index x.1)

theorem paid_output {a : ι → Addr F} (b : Budget T)
    (w : ∀ i, ((a i).1.2.1:ℝ)*((a i).1.2.2+1:ℝ) ≤ T i) :
    Paid F a (output ∘ a) T := by
  have h : ∀ i, ((a i).1.2.1:ℝ) ≤ T i :=
    fun i => (le_mul_of_one_le_right (by positivity) (by simp)).trans (w i)
  have d : Fixed F (fun z : Addr F => z.1.2.1) := by circuit
  have f : Fixed F (fun z : Addr F × ℕ => (entryAt z.1 z.2).1) := by
    unfold entryAt note; circuit
  have g : Fixed F (fun z : Addr F × ℕ => (entryAt z.1 z.2).2.1) := by
    unfold entryAt note; circuit
  exact (d.payTab (Fixed.num 0) f a b h).pair
    ((d.payTab (Fixed.int 0) g a b h).pair (paid_expose b w))

def Fits (x : Pack F) (t : ℝ) :=
  1 ≤ t ∧ (cap x.1 : ℝ)*((x.2.1:ℝ)+1) ≤ t ∧
  (∀ k < cap x.1, Bundle.count (card x.1 k).1 ≤ x.2.1) ∧
  (x.2.1:ℝ)*((x.2.2:ℝ)+1) ≤ t

theorem paid_deliver {a : ι → Pack F} (h : ∀ i, Fits (a i) (T i)) :
    Paid F a (deliver ∘ a) T := by
  have b : Budget T := fun i => (h i).1
  let U := fun i => ((a i).2.1:ℝ)+1
  have u : Budget U := fun i => le_add_of_nonneg_left (by positivity)
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have m := x.fst.seq (paid_index b u (fun i => (h i).2.1)
    (fun i k l => (Nat.cast_le.mpr ((h i).2.2.1 k l)).trans
      (le_add_of_nonneg_right zero_le_one)))
  exact (x.pair m).seq (paid_output b (fun i => (h i).2.2.2))

end NR15.Flag.Ordered.Bottom.Pass.Vault
