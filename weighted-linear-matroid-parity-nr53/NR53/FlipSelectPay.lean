import NR53.FlipNames

/-! A linear scan computes the exact support mask. It pays for both lookup tables and all writes, including unchanged pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
variable {I : Type*} {B : I → ℝ}

theorem paid_bits (F : Type) [Field F] [DecidableEq F] (x : I → Switch) (b : Budget B)
    (qp : ∀ i, ((x i).1.1:ℝ) ≤ B i) (qr : ∀ i, ((x i).1.2.1:ℝ) ≤ B i)
    (qn : ∀ i, ((x i).1.2.2:ℝ) ≤ B i) : Paid F x (fun i => bits (x i)) B := by
  have w := Fixed.var (F:=F) (X:=Switch)
  have z := Fixed.var (F:=F) (X:=Switch × ℕ)
  have l := z.fst.snd.snd.fst
  have u := z.fst.snd.snd.snd
  have v := z.fst.snd.fst
  have d := Fixed.payTab w.fst.fst (.bit false)
    ((l.fst.get z.snd).xor (u.fst.get z.snd)) x b qp
  have e := Fixed.payTab w.fst.snd.fst (.bit false)
    ((l.snd.get z.snd).both (u.snd.get z.snd).neg) x b qr
  have a := Fixed.payTab w.fst.fst (.num 0) (v.snd.fst.get (v.fst.get z.snd)) x b qp
  have i := Paid.input (F:=F) (a:=x) (T:=B)
  have t := ((i.snd.fst.fst.pair d).pair i.fst.fst).seq (paid_scatter _ _ _ b qp)
  have f := ((a.pair d).pair i.fst.fst).seq (paid_scatter _ _ _ b qp)
  have y := ((i.snd.fst.snd.snd.pair e).pair i.fst.snd.fst).seq (paid_scatter _ _ _ b qr)
  let W := ℕ × Mem Bool × Mem Bool × Mem Bool
  have k := Fixed.var (F:=F) (X:=W)
  have g := Fixed.var (F:=F) (X:=W × ℕ)
  have s := g.fst.snd
  have r := ((s.fst.get g.snd).either (s.snd.fst.get g.snd)).either (s.snd.snd.get g.snd)
  exact (i.fst.snd.snd.pair (t.pair (f.pair y))).seq
    (Fixed.payTab k.fst (.bit false) r _ b qn)

end NR53.Branched
