import NR53.Update
import NR53.UpdateTime

/-! O.3. Uniform implementation and the complete exchange cost, including
the singular case, with the basis labels already supplied. -/
set_option autoImplicit false
namespace NR53.Chart
open Elim Matrix
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

theorem paid_update (P : ProductSpec F (s+1/4) (fun n b => b ≤ n))
    (Q : ProductSpec F s Thin) (hs : 2 ≤ s)
    (m n b : I → ℕ) (X : I → Grid F) (l e : I → Mem ℕ)
    (hb : ∀ i, 0 < b i) (hm : ∀ i, b i ≤ m i) (hn : ∀ i, m i ≤ n i) :
    Paid F (fun i => ((m i,n i,b i),X i,l i,e i))
      (fun i => update (m i) (n i) (b i) (X i) (l i) (e i))
      (fun i => narrowTime s (m i) (b i) (n i)) := by
  let a := fun i => ((m i,n i,b i),X i,l i,e i)
  let T := fun i => narrowTime s (m i) (b i) (n i)
  have mp := fun i => (hb i).trans_le (hm i)
  have np := fun i => (mp i).trans_le (hn i)
  have bn := fun i => (hm i).trans (hn i)
  have B : Budget T := ((Budget.of_nat mp).mul (Budget.of_nat np)).grow
    (fun i => narrow_cover (mp i) hs)
  have cover (i : I) : (m i:ℝ) * n i ≤ T i := narrow_cover (mp i) hs
  have le (i : I) : wideTime (s+1/4) (b i) (n i) ≤ T i :=
    wide_le_narrow (hb i) (hm i) hs
  have src := Paid.input (F := F) (a := a) (T := T)
  have dz := src.fst.snd.snd
  have size := src.fst.snd.fst
  have z := Fixed.var (F := F) (X := Request F)
  have k := z.fst.snd.snd
  have v := Fixed.var (F := F) (X := (Request F × ℕ) × ℕ)
  have u := v.fst.fst.snd
  have r := u.snd.fst.get v.fst.snd
  have c := u.snd.snd.get v.snd
  have entry := (u.fst.get r).get c
  have minorP := Fixed.payRect k k entry a B (fun i =>
    box_le (mp i) (np i) (hm i) (bn i) (cover i))
  let D := fun i => invert (b i) (minor (b i) (X i) (l i) (e i))
  have inv : Paid F a D T := (dz.pair minorP).seq
    ((paid_invert P (by linarith) b _ hb).mono
      (fun i => (pow_le_wide (hb i) (bn i) _).trans (le i)))
  have right := Fixed.payRect k z.fst.snd.fst ((u.fst.get r).get v.snd) a B
    (fun i => box_le (mp i) (np i) (hm i) le_rfl (cover i))
  let small := fun i => ((b i,b i),(D i).2,rightSide (b i) (n i) (X i) (l i))
  have arg : Paid F a (fun i => (small i,n i)) T :=
    ((dz.pair dz).pair (inv.snd.pair right)).pair size
  have y := arg.seq ((P.wide (by linarith) small n hb bn (fun _ => le_rfl)
    (fun _ => le_rfl)).mono le)
  have cell := ((u.fst.get v.fst.snd).get c).sub
    (Fixed.by_test (v.fst.snd.eq (u.snd.fst.get v.snd)) (.lit 1) (.lit 0))
  have diffP := Fixed.payRect z.fst.fst k cell a B (fun i =>
    box_le (mp i) (np i) le_rfl (bn i) (cover i))
  let big := fun i => ((m i,b i),diff (m i) (b i) (X i) (l i) (e i),wide (small i) (n i))
  have bigArg : Paid F a (fun i => (big i,n i)) T :=
    ((src.fst.fst.pair dz).pair (diffP.pair y)).pair size
  have prod := bigArg.seq (Q.narrow hs big n mp hn)
  have d := Fixed.var (F := F) (X := Request F × Grid F)
  have t := Fixed.var (F := F) (X := ((Request F × Grid F) × ℕ) × ℕ)
  have w := t.fst.fst
  have out := ((w.fst.snd.fst.get t.fst.snd).get t.snd).sub
    ((w.snd.get t.fst.snd).get t.snd)
  exact inv.fst.pair ((src.pair prod).seq (Fixed.payRect d.fst.fst.fst
    d.fst.fst.snd.fst out _ B (fun i =>
      box_le (mp i) (np i) le_rfl le_rfl (cover i))))

end NR53.Chart
