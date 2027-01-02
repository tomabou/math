import NR15.Root.VaultPlace

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur

variable {F X : Type} [Field F] [DecidableEq F] {s t : X → Stack} {b : X → ℕ}
    {f : X → ℕ → ℕ → F} {g : X → Grid F}

theorem quick_place (u : Fixed F s) (v : Fixed F t)
    (a : Quick F b g)
    (z : Fixed F (fun x : (X × ℕ) × ℕ => f x.1.1 x.1.2 x.2))
    (h : ∀ x, (s x).1 * ((t x).1 + 1) ≤ b x) :
    Quick F b (fun x => place (s x) (t x) (g x) (f x)) := by
  apply quick_scatter (d:=fun x => (t x).1) u a _ h
  exact quick_scatter (d:=fun _ => 0) (Fixed.left.seq v)
    (Quick.fixed _ (by circuit)) (Quick.fixed _ z) (fun _ => by simp)

theorem quick_unfold (u : Fixed F s) (v : Fixed F t)
    (z : Fixed F (fun x : (X × ℕ) × ℕ => f x.1.1 x.1.2 x.2))
    (h : ∀ x, ((s x).1+1) * ((t x).1 + 1) ≤ b x) :
    Quick F b (fun x => unfoldRows (s x) (t x) (f x)) := by
  apply quick_place u v _ z
  · exact fun x => le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (h x)
  apply quick_place v u (Quick.fixed _ (by circuit))
  · have w : Fixed F (fun a : (X × ℕ) × ℕ => f a.1.1 a.2 a.1.2) :=
      (show Fixed F (fun a : (X × ℕ) × ℕ => ((a.1.1,a.2),a.1.2)) by circuit).seq z
    exact w.seq (show Fixed F (fun y : F => -y) by circuit)
  intro x
  rw [Nat.mul_comm]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (h x)

abbrev Place (F : Type) := (Stack × Stack) × Grid F
def expand (F : Type) [Field F] [DecidableEq F] : Job F (Place F) (Grid F) :=
  Job.fast (fun x => (x.1.1.1+1)*(x.1.2.1+1))
    (fun x => unfoldRows x.1.1 x.1.2 x.2)
    (quick_unfold (by circuit) (by circuit) (by circuit) (fun _ => le_rfl))

end NR15.Root.Vault
