import NR15.Tier.PvWarm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}

variable {D : I → ℕ}


def Good (a : Stage F) (D : ℕ) (x : ℝ) :=
  Bounded a.1.1.1.2 a.width D ∧ cycleTime a.width a.length D ≤ x

namespace Good
variable {a : Stage F} {D : ℕ} {x : ℝ}

theorem large (h : Good a D x) : 1 ≤ x := (cycle_one ..).trans h.2
theorem bound (h : Good a D x) : (a.width:ℝ)+a.length+1 ≤ x :=
  (cycle_bounds ..).1.trans h.2

theorem axis (h : Good a D x) : (a.width:ℝ) ≤ x := by
  linarith [h.bound,(Nat.cast_nonneg (α:=ℝ) a.length)]

theorem both (h : Good a D x) : (a.width:ℝ)+a.length ≤ x :=
  le_trans (le_add_of_nonneg_right zero_le_one) h.bound
end Good

theorem paid_indices (x : I → Stage F) (v : ∀ i, Good (x i) (D i) (T i)) :
    Paid F x (fun i => (x i).indices) T := by
  have b : Budget T := fun i => (v i).large
  let n := fun i => (x i).width
  have a := paid_spot (fun j : Tick n => (x j.1,j.2.val))
  have l (i) : (n i:ℝ) * logTime (x i).length ≤ ↑(1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    exact (cycle_bounds (x i).width (x i).length (D i)).2.1.trans (v i).2
  have u : Paid F x n T := Paid.input.fst.fst.fst.fst.fst.fst
  exact Paid.tabulate (n:=n) (f:=fun i => (x i).spot)
    (base:=fun _ => 0) b (U:=fun i => logTime (x i).length) (fun _ => logTime_one _) 1
    l u ((Fixed.num 0).paid _ b) a

theorem paid_gifts (x : I → Stage F × Mem ℕ) (v : ∀ i, Good (x i).1 (D i) (T i)) :
    Paid F x (fun i => (x i).1.makeValues (x i).2) T := by
  have b : Budget T := fun i => (v i).large
  let n := fun i => (x i).1.width
  have a := Fixed.var (F:=F) (X:=(Stage F × Mem ℕ) × ℕ)
  let y := fun j : Tick n => (x j.1,j.2.val)
  have p := (a.fst.fst.pair (a.snd.pair (a.fst.snd.get a.snd))).paid y
    (show Budget (fun j : Tick n => logTime (D j.1)) from fun _ => logTime_one _)
  have r := p.seq (paid_gift (D:=fun j : Tick n => D j.1)
    (fun j : Tick n => ((x j.1).1,j.2.val,(x j.1).2 j.2.val)) (fun j => (v j.1).1 _ j.2.isLt))
  have l (i) : (n i:ℝ) * logTime (D i) ≤ ↑(1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    exact (cycle_bounds (x i).1.width (x i).1.length (D i)).2.2.trans (v i).2
  have q : Paid F x n T := Paid.input.fst.fst.fst.fst.fst.fst.fst
  have z := Paid.tabulate (n:=n) (f:=fun i j => (x i).1.gift j ((x i).2 j))
    (base:=fun _ => (0:F)) b (U:=fun i => logTime (D i)) (fun _ => logTime_one _) 1
    l q ((Fixed.lit 0).paid x b) r
  have u := Fixed.var (F:=F) (X:=Stage F × Mem ℕ)
  have y := u.fst.fst.fst.fst.fst.fst
  exact ((y.fst.pair y.snd.fst).paid x b).pair (Paid.input.snd.pair
    (((Fixed.lit 0).empty.paid _ b).pair (z.pair ((Fixed.lit 0).empty.paid _ b))))

theorem paid_cuts (x : I → Stage F) (v : ∀ i, Good (x i) (D i) (T i)) :
    Paid F x (fun i => (x i).cuts) T := by
  have b : Budget T := fun i => (v i).large
  have u := Fixed.var (F:=F) (X:=Stage F)
  have y := u.fst.fst.fst.fst.fst
  have z : Fixed F (fun _ : Stage F => bare) := by wireStep
  have c (s : Bool) : Paid F x (fun i => tab bare (x i).width ((x i).card s)) T :=
    y.fst.payTab z (show Fixed F (fun j : Stage F × ℕ => j.1.card s j.2)
      by cases s <;> dsimp only [Stage.card,Stage.raw,Stage.r] <;> wireStep)
      x b (fun i => (v i).axis)
  have e : Fixed F (fun q : Stage F => q.entered) := by
    dsimp only [Stage.entered];wireStep
  have a : Fixed F (fun j : Stage F × ℕ => j.1.finalCard j.2) := by
    dsimp only [Stage.finalCard,Stage.r,Stage.raw,Stage.atTime,Stage.entered,
      Stage.head,Stage.base,prior]
    wireStep
  exact ((y.fst.pair y.snd.fst).paid x b).pair ((e.paid _ b).pair
    ((c false).pair ((c true).pair (y.fst.payTab z a x b (fun i => (v i).axis)))))

end Segments
end Fast
end NR53.Recovery.Mid.Fir
