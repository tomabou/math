import NR15.Flag.LookAxes
import NR15.Marks.Fees
import NR15.Marks.Counts
import NR15.Marks.Size
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lookahead
open NR53 NR53.Snapshot NR53.Branched NR15.Marks NR15.Root.Solo.Relaunch NR15.Run NR15.Flag.Tail
variable {p T f : ℕ} {x j y z : Mem Bool} {X J Y Z : Selection p}

/-- The threshold test itself, including the first round when `j = x`. -/
def stop (p f T : ℕ) (x j y z : Mem Bool) :=
  decide (eligible p x y z ≤ f * max T (eligible p x j z))

def inspect (p T : ℕ) (x j z : Mem Bool) :=
  if T < eligible p x j z then notify p x j z (fun _ => true) else z

theorem stop_iff (u : oldMark p x = X) (v : oldMark p j = J)
    (w : oldMark p y = Y) (h : oldMark p z = Z) :
    stop p f T x j y z = true ↔ count X Y Z ≤ f * max T (count X J Z) := by
  simp only [stop,decide_eq_true_eq,eligible_eq,u,v,w,h,count]

theorem inspect_eq (s : Stable X J Y)
    (u : oldMark p x = X) (v : oldMark p j = J) (h : oldMark p z = Z) :
    oldMark p (inspect p T x j z) = align Y Z (select T X J Z) := by
  rw [←visible J Y _ _ s.agree]
  unfold inspect select count
  rw [eligible_eq,u,v,h]
  split
  · rw [notified,include_all,u,v,h]
  simp [align,h]

theorem inspect_cost (s : Stable X J Y)
    (u : oldMark p x = X) (v : oldMark p j = J) (h : oldMark p z = Z) :
    volume p z (inspect p T x j z) = if T < count X J Z then count X J Z else 0 := by
  rw [volume_eq,inspect_eq s u v h,h,s.observed]

variable {F I D : Type} [Field F] [DecidableEq F]
  {inp : I → D} {S₁ : I → ℝ} {p₁ f₁ T₁ : I → ℕ}
  {x₁ j₁ y₁ z₁ : I → Mem Bool}

theorem pay_stop (b : Budget S₁) (a : Paid F inp p₁ S₁) (u : ∀ i, (p₁ i:ℝ) ≤ S₁ i)
    (v : Paid F inp f₁ S₁) (t : Paid F inp T₁ S₁) (x : Paid F inp x₁ S₁) (j : Paid F inp j₁ S₁)
    (y : Paid F inp y₁ S₁) (z : Paid F inp z₁ S₁) :
    Paid F inp (fun i => stop (p₁ i) (f₁ i) (T₁ i) (x₁ i) (j₁ i) (y₁ i) (z₁ i)) S₁ := by
  have g : Fixed F (fun s : ℕ × ℕ × ℕ × ℕ => decide (s.1 ≤ s.2.1 * max s.2.2.1 s.2.2.2)) := by
    simp_rw [max_def]
    circuit
  exact ((pay_eligible b a u x y z).pair (v.pair (t.pair (pay_eligible b a u x j z)))).thenFixed g b

theorem pay_inspect (b : Budget S₁) (a : Paid F inp p₁ S₁) (u : ∀ i, (p₁ i:ℝ) ≤ S₁ i)
    (t : Paid F inp T₁ S₁) (x : Paid F inp x₁ S₁) (j : Paid F inp j₁ S₁)
    (z : Paid F inp z₁ S₁) :
    Paid F inp (fun i => inspect (p₁ i) (T₁ i) (x₁ i) (j₁ i) (z₁ i)) S₁ := by
  have m : Paid F inp (fun _ _ => true : I → Mem Bool) S₁ :=
    a.thenFixed (show Fixed F (fun _ : ℕ => (fun _ : ℕ => true)) by circuit) b
  have g : Fixed F (fun s : ℕ × ℕ × Mem Bool × Mem Bool =>
      if s.1 < s.2.1 then s.2.2.1 else s.2.2.2) := by circuit
  exact (t.pair ((pay_eligible b a u x j z).pair
    ((pay_notify b a u x j z m).pair z))).thenFixed g b

end NR15.Flag.Lookahead
