import NR15.Root.PrintCost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F : Type} [Field F] [DecidableEq F]

def sendJob (F : Type) [Field F] [DecidableEq F] : Job F (Drop F) (Package F) where
  Runs x y n := ∃ b, Printable x b ∧ b ≤ n ∧ y = send x
  pos h := by
    obtain ⟨b,g,t,_⟩ := h
    have := g.length
    omega
  mono w u := by
    obtain ⟨b,h,v,p⟩ := w
    exact ⟨_,h,v.trans u,p⟩
  pay := by
    apply Bill.uniform
    intro I x y t h
    choose m a l using h
    choose n p q r using a
    have k {i j} (d : j ≤ n i) : (j:ℝ) ≤ t i := by
      exact le_trans (by exact_mod_cast d.trans (q i)) (l i)
    have u : Budget t := by
      intro i
      simpa only [Nat.cast_one] using k (i:=i) (j:=1) (by have := (p i).length; omega)
    have b := (Fixed.var (F:=F) (X:=Drop F)).paid x u
    have c := b.fst.fst.fst
    have d := b.snd.fst.fst
    have e := b.snd.fst.snd
    have t₀ (i) := k (p i).out
    have t₁ (i) := k (p i).length
    have t₂ (i) := k ((Nat.le_add_left _ _).trans (p i).length)
    choose w d₁ d₂ using fun i => (p i).paper
    have g := paid_labels c u t₂ b.snd.snd.snd.snd d₁ (fun i => k (d₂ i))
    have v : Paid F x (fun i => limited (x i)) t :=
      paid_prizes c u d t₀ e (fun i => (p i).cold) b.fst.fst.snd.fst b.fst.fst.snd.snd
        b.fst.snd g (fun i => (p i).run) t₁
    have z := paid_enclose v b.snd.snd.snd.fst u (fun i => k (p i).total)
      (fun i => k (p i).restricted) (fun i => k (p i).short) (fun i => k (p i).block)
    have y := paid_formula u d t₀ e (fun i => (p i).cold) b.fst.fst.snd.fst
      b.snd.snd.fst.fst b.snd.snd.fst.snd
    exact (z.pair y).congr (fun i => (r i).symm)

end NR15.Root.Loom
