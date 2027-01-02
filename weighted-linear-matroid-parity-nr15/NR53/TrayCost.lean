import NR53.Tray
import NR53.PopulationCost

/-! All entries of the expanded ordinary array are written once. -/
set_option autoImplicit false
namespace NR53.Rack
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {r p k : ℕ}
variable [DecidableEq F] {U : Type} {X : Type*} {T : X → ℝ}

theorem fixed_contact {g : U → Grid F} {i j : U → Token}
    (m : Fixed F g) (a : Fixed F i) (b : Fixed F j) :
    Fixed F (fun x => contact (g x) (i x) (j x)) :=
  a.fst.branch (b.fst.branch ((m.get a.snd).get b.snd) (.lit 0))
    (b.fst.branch (.lit 0) (.by_test (a.snd.eq b.snd) (.lit 1) (.lit 0)))

theorem paid_program (x : X → Tray F) (h : Budget T)
    (l : ∀ i, ((x i).1.1:ℝ) ≤ T i ∧ ((2*(x i).1.2.1:ℕ):ℝ) ≤ T i ∧
      ((x i).1.1:ℝ)*(2*(x i).1.2.1:ℕ) ≤ T i) :
    Paid F x (fun i => program (x i)) T := by
  have u := Fixed.var (F := F) (X := Tray F)
  have y := Fixed.var (F := F) (X := Tray F × ℕ)
  have z := Fixed.var (F := F) (X := (Tray F × ℕ) × ℕ)
  have a := z.fst.fst
  have j := z.fst.snd
  have c := fixed_contact a.snd.fst (a.snd.snd.fst.get j) (a.snd.snd.snd.get z.snd)
  have v := Fixed.by_test (z.snd.lt ((Fixed.num 2).times a.fst.snd.snd))
    (Fixed.by_test (j.eq z.snd) (.lit 1) (.lit 0)) c
  have m := u.fst.fst.payRect ((Fixed.num 2).times u.fst.snd.fst) v x h l
  have b := u.fst.snd.fst.payTab (.bit false) (y.snd.lt y.fst.fst.snd.snd) x h
    (fun i => le_trans (Nat.cast_le.mpr (show (x i).1.2.1 ≤ 2*(x i).1.2.1 by omega))
      (l i).2.1)
  have s := u.fst.fst.payTab (.bit false)
    (((Fixed.num 2).times y.fst.fst.snd.snd).leN y.snd) x h (fun i => (l i).1)
  have r := (u.fst.fst.pair u.fst.snd.fst).paid x h
  exact (r.pair (m.pair ((Fixed.int 0).empty.paid _ h))).pair (b.pair s)

end NR53.Rack
