import NR15.Tier.PwBudget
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


theorem paid_key (x : I → Stage F) (v : ∀ i, Good (x i) (D i) (T i)) :
    Paid F x (fun i => key (x i).raw (x i).base (x i).r) T := by
  have b : Budget T := fun i => (v i).large
  have w := (Fixed.var (F:=F) (X:=Stage F)).fst.fst.fst.fst.fst.fst
  have c : Fixed F (fun y : Stage F × ℕ =>
      if active y.1.raw y.1.base y.2 && y.1.raw.2.1 y.2
        then y.1.r.1 y.2 else y.1.width) := by
    dsimp only [Stage.r,Stage.width,Stage.raw,Stage.base,prior];wireStep
  have u := w.payTab (.num 0) c x b (fun i => (v i).axis)
  exact ((w.paid x b).pair u).seq (paid_vote _ b (fun i => (v i).axis))

theorem paid_selections (x : I → Stage F) (v : ∀ i, Good (x i) (D i) (T i)) :
    Paid F x (fun i => (x i).selections) T := by
  have b : Budget T := fun i => (v i).large
  have w := (Fixed.var (F:=F) (X:=Stage F)).fst.fst.fst.fst.fst.fst
  have c : Fixed F (fun y : Stage F × ℕ =>
      let t := max (y.1.entered y.2) (y.1.base+1)
      (t,2*t)) := by
    dsimp only [Stage.entered,Stage.base,prior]
    wireStep
  exact w.payTab ((Fixed.num 0).pair (Fixed.num 0)) c x b (fun i => (v i).axis)

theorem paid_compile (x : I → Stage F) (v : ∀ i, Good (x i) (D i) (T i)) :
    Paid F x (fun i => compile (x i)) T := by
  have b : Budget T := fun i => (v i).large
  have c := (paid_cuts x v).seq (paid_launch _ b (fun i => (v i).both))
  have f := (Paid.input.pair (paid_indices x v)).seq (paid_gifts _ v)
  exact Paid.input.pair ((paid_key x v).pair ((paid_selections x v).pair
    (c.pair (f.seq (paid_launch _ b (fun i => (v i).both))))))

theorem paid_frame (x : I → Stage F × Recovery.Book F) (v : ∀ i, Good (x i).1 (D i) (T i)) :
    Paid F x (fun i => (x i).1.frame (x i).2) T := by
  have b : Budget T := fun i => (v i).large
  have w := (Fixed.var (F:=F) (X:=Stage F × Recovery.Book F)).fst.fst.fst.fst.fst.fst.fst
  have l : Fixed F (fun y : (Stage F × Recovery.Book F) × ℕ =>
      let q := y.1.1
      if q.entered y.2 ≤ q.last then q.head else q.r.1 y.2) := by
    dsimp only [Stage.entered,Stage.last,Stage.head,Stage.r,Stage.base,prior,Stage.raw]
    wireStep
  have p : Fixed F (fun y : (Stage F × Recovery.Book F) × ℕ =>
      let q := y.1.1
      if q.head = y.2 then q.r.2.1 y.2 + q.spent y.2 else q.r.2.1 y.2 - q.spent y.2) := by
    dsimp only [Stage.head,Stage.spent,spentIn,Stage.r,Stage.base,prior,Stage.raw]
    wireStep
  have a : Fixed F (fun y : Stage F × Recovery.Book F => y.1.writeNames) := by
    dsimp only [Stage.writeNames,Stage.record,Stage.head,Stage.r,Stage.base,prior,
      Stage.last,Stage.raw]
    wireStep
  exact (w.payTab (.num 0) l x b (fun i => (v i).axis)).pair
    ((w.payTab (.int 0) p x b (fun i => (v i).axis)).pair ((a.paid x b).pair Paid.input.snd))

end Segments
end Fast
end NR53.Recovery.Mid.Fir
