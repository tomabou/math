import NR53.PeakProgram
import NR53.BundleRenewPrune

/-! Pointwise reading of the retained parent consults the winning pin for the true stage key. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}
variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}

def stageAt (d : Drawer F) (i : ℕ) :=
  if broadAt d.1 i then (inspect d.1 i).1.1.1 else branchAt d.1 i

def retain (d : Drawer F) (pins : Mem ℕ) (i : ℕ) :=
  if choosePin d pins (stageAt d i) = i then savedAt d i else 0

/-! The complete query can be called on each physical stage key without allocating a table for all coordinates. -/
section
variable {Z₁ : I → Drawer F} {N₁ : I → ℕ} {pins : I → Mem ℕ}

theorem paid_stageAt (a : Paid F r Z₁ T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (Z₁ i).1:ℝ) ≤ T i) :
    Paid F r (fun i => stageAt (Z₁ i) (J i)) T :=
  ((paid_inspect a.fst j e).fst.fst.pair (paid_branchAt a.fst j (query_budget e))).thenFixed
    (Fixed.left.snd.snd.branch Fixed.left.fst Fixed.right) (query_budget e)

theorem paid_retain (a : Paid F r Z₁ T) (b : Paid F r pins T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (Z₁ i).1:ℝ) ≤ T i) :
    Paid F r (fun i => retain (Z₁ i) (pins i) (J i)) T := by
  have w := paid_choosePin a b (paid_stageAt a j e) e
  exact ((w.pair j).pair (paid_savedAt a j e)).thenFixed
    (.by_test (Fixed.left.fst.eq Fixed.left.snd) Fixed.right (.num 0)) (query_budget e)

theorem pair_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F ((Drawer F × Mem ℕ) × ℕ) (ℕ × ℕ)) (C : ℕ), ∀ z l i,
      (p.run ((z,l),i)).1 = (retain z l i,choosePin z l i) ∧
      (p.run ((z,l),i)).2 ≤ C*queryRate z.1 := by
  have a := Paid.input (F:=F) (a:=id (α:=(Drawer F × Mem ℕ) × ℕ))
    (T:=fun z => (queryRate z.1.1.1:ℝ))
  have b := paid_retain a.fst.fst a.fst.snd a.snd (fun _ => le_rfl)
  obtain ⟨p,C,t⟩ := b.pair (paid_choosePin a.fst.fst a.fst.snd a.snd (fun _ => le_rfl))
  exact ⟨p,C,fun z l i => ⟨(t ((z,l),i)).1,by exact_mod_cast
    (show ((p.run ((z,l),i)).2:ℝ) ≤ C*(queryRate z.1:ℝ) from (t ((z,l),i)).2)⟩⟩

end

end NR53.Reserve.Strand
