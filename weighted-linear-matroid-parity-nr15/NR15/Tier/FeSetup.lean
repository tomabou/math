import NR15.Tier.FdBuild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]

variable [DecidableEq F] {J : Type*} {U : J → ℝ}

theorem paid_start (x : J → Supply F) (b : Budget U) (l : ∀ j, ((x j).1.1:ℝ) ≤ U j) :
    Paid F x (fun j => start (x j)) U := by
  have v := Fixed.var (X:=Supply F) (F:=F)
  exact (v.snd.snd.fst.paid _ b).pair ((v.snd.snd.snd.fst.paid _ b).pair
    ((v.fst.fst.payTab ((Fixed.bit false).pair ((Fixed.num 0).pair (.num 0)))
      (show Fixed F (fun z : Supply F × ℕ => (false,z.2,0)) by wireStep) x b l).pair
      ((show Fixed F (fun _ : Supply F => (fun _ : ℕ => noPage F)) by wireStep).paid x b)))

abbrev Turn (F : Type) := (Supply F × ℕ) × Rack F

set_option maxHeartbeats 900000 in
theorem paid_put (x : J → Turn F) (b : Budget U) (l : ∀ j, ((x j).1.1.1.1:ℝ) ≤ U j) :
    Paid F x (fun j => put (x j).1.1 (x j).1.2 (x j).2) U := by
  have v := Fixed.var (X:=Turn F) (F:=F)
  have n := v.fst.fst.fst.fst
  have a : Paid F x (fun j => label (x j).1.1 (x j).1.2 (x j).2) U :=
    n.payTab (.num 0) (show Fixed F (fun z : Turn F × ℕ =>
      if active z.1.1.1 z.1.1.2 z.2 then pivot z.1.1.1 z.1.1.2 else z.1.2.1 z.2)
      by wireStep) x b l
  have d : Paid F x (fun j => prices (x j).1.1 (x j).1.2 (x j).2) U :=
    n.payTab (.int 0) (show Fixed F (fun z : Turn F × ℕ =>
      let u := z.1.1.1
      let t := z.1.1.2
      let r := z.1.2
      if active u t z.2 then if pivot u t = z.2 then r.2.1 z.2 + time u t
        else r.2.1 z.2 - time u t
      else r.2.1 z.2) by wireStep) x b l
  have c : Paid F x (fun j => cards (x j).1.1 (x j).1.2 (x j).2) U :=
    n.payTab (show Fixed F (fun _ : Turn F => bare) by wireStep)
      (show Fixed F (fun z : Turn F × ℕ =>
        ((active z.1.1.1 z.1.1.2 z.2,z.1.1.1.2.1 z.2,false),z.1.2.1 z.2,
          z.1.2.2.1 z.2,false,0)) by wireStep) x b l
  have w : Paid F x (fun j => column (x j).1.1 (x j).1.2 (x j).2) U :=
    n.payTab (.lit 0) (show Fixed F (fun z : Turn F × ℕ =>
      if z.1.2.2.1 (pivot z.1.1.1 z.1.1.2) = z.1.2.2.1 z.2
        then z.1.1.1.1.2.2.2 z.1.1.2 z.2 else 0) by wireStep) x b l
  have f : Paid F x (fun j => code (x j).1.1 (x j).1.2 (x j).2) U :=
    n.payTab (.num 0) (show Fixed F (fun z : Turn F × ℕ =>
      if active z.1.1.1 z.1.1.2 z.2 && z.1.1.1.2.1 z.2 then z.1.2.1 z.2 else z.1.1.1.1.1)
        by wireStep) x b l
  have k := ((n.paid x b).pair f).seq (paid_vote _ b l)
  have z : Fixed F (fun y : Turn F × ℕ × Mem Card × Mem F =>
      let u := y.1.1.1
      let t := y.1.1.2
      let r := y.1.2
      (store r.2.2.1 (pivot u t) (true,t,0),
       store r.2.2.2 t (Packing.storeSeed (Packing.seed u.1.1 y.2.1 (pivot u t)
         y.2.2.1 u.2.2.2.2 y.2.2.2 r.2.2.1)))) := by wireStep
  exact a.pair (d.pair ((Paid.input.pair (k.pair (c.pair w))).thenFixed z b))

theorem paid_run (x : J → Supply F) (b : Budget U)
    (l : ∀ j, ((x j).1.1:ℝ) ≤ U j) (q : ∀ j, ((x j).1.2.1:ℝ) * ((x j).1.1+1:ℝ) ≤ U j) :
    Paid F x (fun j => run (x j) (x j).1.2.1) U := by
  apply Paid.loop (s:=fun j => run (x j)) (n:=fun j => (x j).1.2.1) b
    (U:=fun j => ((x j).1.1:ℝ)+1) (fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _)) 1
    (by simpa using q) (Fixed.var.fst.snd.fst.paid x b) (paid_start x b l)
  exact paid_put _ (fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
    (fun _ => le_add_of_nonneg_right zero_le_one)

end NR53.Recovery.Mid.Fir

