import NR15.Flag.FoamArms
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

open Wharf Bottom
variable {u : ι → Wharf.Form F}

theorem fixed_take : Fixed F (take (F:=F)) := by
  have p := Fixed.var (F:=F) (X:=Wharf.Input F)
  have b := fixed_cardAt p.snd p.fst.fst
  unfold take
  simpa only [decide_eq_true_eq,sizeOfCard,prior,Bundle.count] using (show Fixed F (fun w : Wharf.Input F => decide (w.2 = center w.1.2)) by circuit).branch
    (.num 0) b.fst.fst.fst

theorem fixed_label : Fixed F (label (F:=F)) := by
  have p := Fixed.var (F:=F) (X:=Wharf.Input F × ℕ)
  have b := fixed_cardAt p.fst.snd p.fst.fst.fst
  exact (((fixed_arm (F:=F)).pair b.fst).pair p.snd).seq
    (show Fixed F (fun w : (ℕ × Bundle.Packet) × ℕ => Mix.tag w.1.1
      (Bundle.black w.1.2 w.2)) by circuit)

theorem paid_side (g : Budget T) (r₀ : ∀ i, (amount (u i):ℝ) ≤ T i) :
    Paid F u (side ∘ u) T := by
  have f : Fixed F (index (F:=F)) := by circuit
  have k : Paid F u (members ∘ u) T :=
    (Flatten.paid (c:=index) (d:=take) (z:=fun _ => false) (e:=label) (v:=fun _ => false)
      f fixed_take (Fixed.bit false) fixed_label (Fixed.bit false) g r₀).fst
  exact k.seq (Mix.classify_paid g fun i =>
    (Nat.cast_le.mpr (show (members (u i)).1 ≤ amount (u i) by rw [amount_eq];omega)).trans (r₀ i))

end NR15.Flag.Aux.Foam
