import NR15.Root.LedgerMark

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Vault
variable {X Y F : Type} [Field F] [DecidableEq F]

abbrev Wash (F Y : Type) := (Ink F × ℕ) × ℕ × Mem Y

theorem quick_shade {f : X → ℕ → ℕ → Y} {a : X → Ink F} {j n : X → ℕ} {v : X → Mem Y}
    (p : Fixed F a) (k : Fixed F j) (h : Fixed F n) (b : Fixed F v)
    (m : Fixed F (fun x : X × ℕ × ℕ => f x.1 x.2.1 x.2.2)) :
    Quick F n (fun x => shade (a x) (j x) (n x) (f x) (v x)) := by
  let u (x : X) (i : ℕ) := (decide (i < (a x).1.1),front (a x) i, f x (j x) (front (a x) i))
  let z (x : X) := spread (a x) (j x) (f x) (v x) (n x)
  let d (x : X × Mem Y) (i : ℕ) :=
    (decide (i < (a x.1).1.1),back (a x.1) i, f x.1 (j x.1) (back (a x.1) i))
  have p₀ : Fixed F (fun x : X × ℕ => decide (x.2 < (a x.1).1.1)) :=
    ((Fixed.left.seq p).pair Fixed.right).seq
      (show Fixed F (fun z : Ink F × ℕ => decide (z.2 < z.1.1.1)) by circuit)

  have a₀ : Fixed F (fun x : X × ℕ => front (a x.1) x.2) :=
    ((Fixed.left.seq p).pair Fixed.right).seq
      (show Fixed F (fun z : Ink F × ℕ => front z.1 z.2) by circuit)
  have b₀ : Fixed F (fun x : X × ℕ => back (a x.1) x.2) :=
    ((Fixed.left.seq p).pair Fixed.right).seq
      (show Fixed F (fun z : Ink F × ℕ => back z.1 z.2) by circuit)
  have d₀ : Quick F n z := Board.quick_paint (f:=u) h b
    (p₀.pair (a₀.pair ((Fixed.left.pair ((Fixed.left.seq k).pair a₀)).seq m)))
  have r : Fixed F (fun x : X × ℕ => (decide (x.2 < (a x.1).1.1),
      back (a x.1) x.2,f x.1 (j x.1) (back (a x.1) x.2))) :=
    p₀.pair (b₀.pair ((Fixed.left.pair ((Fixed.left.seq k).pair b₀)).seq m))
  exact d₀.step (Board.quick_paint (f:=d) (Fixed.left.seq h) Fixed.right
    ((Fixed.left.fst.pair Fixed.right).seq r))

theorem quick_fill {n : X → ℕ} {q : X → Stack} {w : X → Mem (Ink F)}
    {f : X → ℕ → ℕ → Y} {v : X → Y}
    (p : Fixed F n) (a : Fixed F q) (d : Fixed F w) (k : Fixed F v)
    (g : Fixed F (fun x : X × ℕ × ℕ => f x.1 x.2.1 x.2.2)) :
    Quick F (fun x => (q x).1*(n x+1))
      (fun x => fill (n x) (q x) (w x) (f x) (v x)) := by
  let T := (X × ℕ) × Mem Y
  let b (x : T) := (q x.1.1).2 x.1.2
  let r (x : T) := shade (w x.1.1 (b x)) (b x) (n x.1.1) (f x.1.1) x.2
  have v₀ : Fixed F b := (Fixed.left.fst.seq a).snd.get Fixed.left.snd
  apply Quick.loop (s:=fun x => pass (n x) (q x) (w x) (f x) (fun _ => v x))
    (r:=r) (d:=n) a.fst _ _ (fun _ _ _ => rfl) (fun _ => le_rfl)
  · exact Quick.fixed _ (k.seq (show Fixed F (fun x : Y => fun _ : ℕ => x) by circuit))
  exact quick_shade (f:=fun x => f x.1.1)
    ((Fixed.left.fst.seq d).get v₀) v₀ (Fixed.left.fst.seq p) Fixed.right
    ((Fixed.left.fst.fst.pair Fixed.right).seq g)

end NR15.Root.Ledger
