import NR15.Flag.PalettePay
import NR15.Flag.PaleCounter

/-! Assign packet entries to physical names, excluding the hub. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Palette
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {X : Type}
  {x y : Ids} {S V : Finset ℕ} {a b : Mem Bool} {p q : ℕ}



open NR15.Root.DNS.RangeCheck
abbrev Sample := (Ids × ℕ × ℕ) × Bundle.Packet
def series (n : ℕ) : Ids := (n,tab 0 n id)
def aside (x : Ids) (k : ℕ) := Stack.takeIf (fun i => decide (i ≠ k)) x x.1
def flagged (x : Ids) (k : ℕ) := Stack.spread x (fun _ => false) (fun i => decide (i < k))
def input (r : Sample) : Input :=
  ((series (Bundle.count r.2),aside r.1.1 r.1.2.1),Bundle.black r.2,flagged r.1.1 r.1.2.2)
def remap (r : Sample) : Mem ℕ := merge (input r)

theorem listed_series (n : ℕ) : Stack.Lists (series n) (range n) := by
  refine ⟨?_,(card_range _).symm⟩
  ext i
  rw [support,mem_image]
  constructor
  · rintro ⟨j,t,rfl⟩
    exact mem_range.mpr ((tab_in 0 id (mem_range.mp t)).trans_lt (mem_range.mp t))
  intro t
  exact ⟨i,t,tab_in 0 id (mem_range.mp t)⟩

theorem listed_aside (h : Stack.Lists x S) (k : ℕ) : Stack.Lists (aside x k) (S.erase k) := by
  have e : S.filter (fun i => decide (i ≠ k) = true) = S.erase k := by
    ext i; simp [and_comm]
  rw [← e]
  exact Chain.take_lists h _

theorem hue (h : Stack.Lists x S) (m : p ∈ S) (k : ℕ) : flagged x k p = decide (p < k) :=
  Stack.spread_on (h.1.symm ▸ m)

theorem remapped {r : Sample} {f : ℕ → ℕ} (h : Stack.Lists r.1.1 S)
    (e : Coupled (range (Bundle.count r.2)) (S.erase r.1.2.1)
      (Bundle.black r.2) (flagged r.1.1 r.1.2.2) f) :
    Coupled (range (Bundle.count r.2)) (S.erase r.1.2.1)
      (Bundle.black r.2) (flagged r.1.1 r.1.2.2) (remap r) := by
  have u := aligned (listed_series _) (listed_aside h _) e
  have w := fun i m => (agrees (y:=aside r.1.1 r.1.2.1) (b:=flagged r.1.1 r.1.2.2)
    (a:=Bundle.black r.2) (listed_series (Bundle.count r.2)) (p:=i) m)
  refine ⟨u.all.congr (fun i g => (w i g).symm),?_⟩
  exact fun i g => (congrArg _ (w i g)).trans (u.color i g)

end NR15.Flag.Ordered.Palette
