import NR53.FlowPickScan
import NR53.FlowPickSparse

/-! Generate the data cells of an edit by reading exactly once per selected address, plus the scalar evaluation cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Select
open Finset SparseKeys
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {a : I → X} {T : I → ℝ} {n k j m : ℕ} {S : Finset ℕ} {e : Series}
  {b : ℕ → Bool} {f : ℕ → ℕ} {N M : X → ℕ} {g : X × ℕ → Bool} {u : X × ℕ → ℕ}
  {W : I → Finset ℕ} {E : I → Series}
open Held.Online.Flex.Mass
variable {φ : X → Held.Offset F} {ψ : X → Mem Y} {D : X → Alarm.Record}
  {p u₀ : X → Mem ℕ} {z : X → Y}

theorem pay_contents (p : Fixed F z) (q : Fixed F (fun x : X × ℕ => ψ x.1 x.2))
    (h : Budget T) (l : ∀ i, ((E i).1:ℝ) ≤ T i) (r : Paid F a E T) :
    Paid F a (fun i => contents (z (a i)) (E i) (ψ (a i))) T := by
  have v := Fixed.var (F:=F) (X:=X × Series)
  have y := Fixed.var (F:=F) (X:=(X × Series) × ℕ)
  have f := (y.fst.fst.pair (y.fst.snd.snd.get y.snd)).seq q
  exact ((Paid.input (a:=a)).pair r).seq (v.snd.fst.payTab (v.fst.seq p) f _ h l)

end NR53.Phys.Uncut.Timeline.Track.Select
