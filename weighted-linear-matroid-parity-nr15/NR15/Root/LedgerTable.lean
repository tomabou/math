import NR15.Root.LedgerRay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Vault
variable {X Y F : Type} [Field F] [DecidableEq F]

theorem table {b d n : X → ℕ} {g : X → Y} {r : X → ℕ → Y}
    (p : Fixed F n) (u : Fixed F g)
    (h : Quick F (fun x : X × ℕ => d x.1) (fun x => r x.1 x.2))
    (a : ∀ x, n x*(d x+1) ≤ b x) :
    Quick F b (fun x => tab (g x) (n x) (r x)) := by
  let L := (X × ℕ) × Mem Y
  let f (x : L) := store x.2 x.1.2 (r x.1.1 x.1.2)
  apply Quick.loop (s:=fun x i => tab (g x) i (r x)) (r:=f)
    p _ (d:=d) _ (fun _ _ _ => tab_succ ..) a
  · have z : (fun x => tab (g x) 0 (r x)) = fun x _ => g x := by
      ext x i; simp
    rw [z]
    exact Quick.fixed _ (u.seq (show Fixed F (fun x : Y => fun _ : ℕ => x) by circuit))
  have k := h.compose (show Fixed F (fun x : L => x.1) by circuit)
  have q : Fixed F (fun x : L => (x.2,x.1.2)) := by circuit
  exact ((Quick.fixed _ q).pair k).thenFixed
    (show Fixed F (fun x : (Mem Y × ℕ) × Y => store x.1.1 x.1.2 x.2) by circuit)

theorem quick_sum {s : X → Stack} {u : X → Sheet F} {f : X → ℕ → F}
    (p : Fixed F s) (h : Fixed F u)
    (d : Fixed F (fun x : X × ℕ => f x.1 x.2)) :
    Quick F (fun x => (s x).1) (fun x => sumAt (s x) (u x) (f x)) := by
  let L := (X × ℕ) × Mem F
  have m : Fixed F (fun x : L => (x.2,(u x.1.1), (s x.1.1).2 x.1.2,f x.1.1 x.1.2)) :=
    Fixed.right.pair ((Fixed.left.fst.seq h).pair
      (((Fixed.left.fst.seq p).snd.get Fixed.left.snd).pair (Fixed.left.seq d)))
  exact payScan p.fst (show Fixed F (fun _ : X => fun _ : ℕ => (0:F)) by circuit)
    (m.seq (show Fixed F (fun y : Mem F × Sheet F × ℕ × F =>
      addAt (y.2.1.1 y.2.2.1) (y.2.2.2*y.2.1.2 y.2.2.1) y.1) by circuit))
    (Quick.unit _) (fun _ => by simp)

end NR15.Root.Ledger
