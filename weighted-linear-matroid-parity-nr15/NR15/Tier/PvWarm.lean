import NR15.Tier.PuLogs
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


theorem paid_totalStep (a : I → (Map F × ℕ) × Grid ℤ) (b : Budget T)
    (l : ∀ i, ((a i).1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => totalStep (a i).1.1 (a i).1.2 (a i).2) T := by
  have y := Fixed.var (F:=F) (X:=(Map F × ℕ) × Grid ℤ)
  have z : Fixed F (fun x : (Map F × ℕ) × Grid ℤ => x.1.1.2.1.1-(x.1.2+1)) :=
    by wireStep
  have s : Fixed F (fun p : ((Map F × ℕ) × Grid ℤ) × ℕ =>
      let x := p.1
      let c := x.1.1.2.1.1-(x.1.2+1)
      x.2 (c+1) p.2 + spentIn x.1.1 c p.2) := by
    dsimp only [spentIn];wireStep
  have r := Fixed.var (F:=F) (X:=(Grid ℤ × ℕ) × Mem ℤ)
  exact ((Paid.input.snd.pair (z.paid a b)).pair (y.fst.fst.fst.fst.fst.fst.payTab (.int 0) s a b l)).thenFixed (r.fst.fst.put r.fst.snd r.snd) b

theorem paid_detail (x : I → Map F)
    (d : ∀ i, Dimensions (x i).1.1.1.1 (x i).1.1.1.2.1 (x i).2.1.1 (D i) (T i)) :
    Paid F x (fun i => detail (x i)) T := by
  have b : Budget T := fun i => (d i).large
  refine Paid.input.pair ?_
  apply Paid.loop (s:=fun i => totals (x i)) (n:=fun i => (x i).2.1.1)
    b (U:=fun i => cycleTime (x i).1.1.1.1 (x i).1.1.1.2.1 (D i))
    (fun _ => cycle_one ..) 1
    (fun i => by rw [Nat.cast_one,one_mul]; exact (d i).bands) Paid.input.snd.fst.fst
    ((Fixed.int 0).empty.empty.paid _ b)
  apply paid_totalStep _ (fun _ => cycle_one ..)
  intro i
  exact le_trans (by linarith) (cycle_bounds ..).1

theorem paid_spot (x : I → Stage F × ℕ) :
    Paid F x (fun i => (x i).1.spot (x i).2)
      (fun i => logTime (x i).1.length) := by
  have y : Fixed F (fun p : Stage F × ℕ => (p.1.length,p.1.atTime,p.1.target p.2)) := by
    dsimp only [Stage.target,Stage.head,Stage.base,prior,Stage.entered,Stage.r,
      Stage.length,Stage.atTime,Stage.raw]
    wireStep
  exact (y.paid x (fun _ => logTime_one _)).seq (paid_crossing _)

abbrev Lookup (F : Type) := Stage F × ℕ × ℕ

def source (x : Lookup F) (b : Bool) : Front.Pile F × ℤ :=
  let i := x.2.1
  let t := x.2.2
  let s := x.1.1.2 (x.1.2.1+1) i + (x.1.atTime (x.1.last+1)-x.1.atTime (t+1))
  (x.1.1.1.1.2 i,if b then s+spent x.1.raw i t else s)

theorem paid_gift (x : I → Lookup F)
    (v : ∀ i, ((x i).1.1.1.1.2 (x i).2.1).2.1 ≤ D i) :
    Paid F x (fun i => (x i).1.gift (x i).2.1 (x i).2.2)
      (fun i => logTime (D i)) := by
  have b : Budget (fun i => logTime (D i)) := fun _ => logTime_one _
  have s (w : Bool) : Fixed F (fun y : Lookup F => source y w) := by
    cases w <;> dsimp only [source,Stage.raw,Stage.last,Stage.atTime] <;> wireStep
  have p (w : Bool) : Paid F x (fun i =>
      Phys.Reader.Collect.Balance.probe (source (x i) w).1 (source (x i) w).2)
      (fun i => logTime (D i)) :=
    ((s w).paid _ b).seq ((paid_probe _).mono fun i => Nat.cast_le.mpr (logFactor_mono (v i)))
  have z : Fixed F (fun r : Lookup F × F × F =>
      let u := r.1.1.raw
      let i := r.1.2.1
      let t := r.1.2.2
      if pivot u t = i then 1 else if active u t i then r.2.1-r.2.2 else 0) := by
    dsimp only [Stage.raw]
    wireStep
  exact (Paid.input.pair ((p true).pair (p false))).thenFixed z b

end Segments
end Fast
end NR53.Recovery.Mid.Fir
