import NR15.Tier.PyPaid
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


theorem paid_finalRack (x : I → Detailed F)
    (b : ∀ i, Dimensions (x i).1.1.1.1.1 (x i).1.1.1.1.2.1 (x i).1.2.1.1 (D i) (T i))
    (e : ∀ i, Bounded (x i).1.1.2 (x i).1.1.1.1.1 (D i))
    (l : ∀ i, ∀ j < (x i).1.2.1.1, (x i).1.2.1.2 j < (x i).1.1.1.1.2.1) :
    Paid F x (fun i => finalRack (x i)) T := by
  have m : Budget T := fun i => (b i).large
  have v (i) : ((x i).1.1.1.1.1:ℝ) ≤ T i := by
    have a := (cycle_bounds ..).1.trans (b i).cycle
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_trans (le_add_of_nonneg_right zero_le_one) a)
  let n := fun i => (x i).1.2.1.1
  let t := fun i => cycleTime (x i).1.1.1.1.1 (x i).1.1.1.1.2.1 (D i)
  let r := fun i : Tick n => (x i.1,i.2.val,factory (x i.1) i.2.val)
  let y := fun i : Tick n => ((x i.1,i.2.val),factory (x i.1) i.2.val)
  have a := Paid.input (F:=F) (a:=y) (T:=fun i => t i.1)
  have k (i : Tick n) : Good (r i) (D i.1) (t i.1) := ⟨e i.1,le_rfl⟩
  have c (i : Tick n) : Stage.last (r i) < Stage.length (r i) := l i.1 _ i.2.isLt
  have p := (a.fst.fst.pair (a.fst.snd.pair a.snd)).seq
    (paid_finishStage (D:=fun i : Tick n => D i.1) r k c)
  have z := Paid.input (F:=F) (a:=x) (T:=T)
  have q := z.fst.fst.fst.seq (paid_start _ m v)
  have w (i) : (n i:ℝ)*t i ≤ ↑(1:ℕ)*T i := by rw [Nat.cast_one,one_mul];exact (b i).bands
  exact Paid.loop (s:=fun i => factory (x i)) (n:=n)
    m (U:=t) (fun _ => cycle_one ..) 1 w z.fst.snd.fst.fst q p

theorem paid_make (x : I → Opaque F) (D : I → ℕ)
    (v : ∀ i, (ends (x i).1).1 ≤ 4*(shade (x i).1.1.1 (x i).1).card + 2)
    (e : ∀ i, Bounded (x i).2 (x i).1.1.1 (D i)) :
    Paid F x (fun i => make (x i))
      (fun i => batchTime (x i).1.1.1 (x i).1.1.2.1
        (shade (x i).1.1.1 (x i).1).card (D i)) := by
  have a (i) := dims (n:=(x i).1.1.1) (k:=(x i).1.1.2.1) (D:=D i) (v i)
  exact ((paid_prepare x D v).seq (paid_detail (D:=D) _ a)).seq
    (paid_finalRack (D:=D) _ a e (fun i j b => limit (u:=(x i).1) ⟨j,b⟩))

end Segments
end Fast
end NR53.Recovery.Mid.Fir
