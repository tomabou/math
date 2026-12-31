import NR53.RenumberInitial
import NR53.RelayBatchCost

/-! Initialization reads each old price once through the inverse permutation and pays for the entire clock tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Renumber
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}
variable {Q V : Axis} {σ : Mem ℕ} {B : Grid F} {A : I → Drive F}
  {Y : I → X} {J : Jump} {v : Held.Frame F} {g : Routing} {S : I → Mem ℕ}

theorem reindex_paid {x : X → Initial} {s : X → Mem ℕ}
    (f : Fixed F x) (g : Fixed F s) (b : Budget T)
    (e : ∀ i, ((x (Y i)).1.2.1:ℝ) ≤ T i) :
    Paid F Y (fun i => reindex (s (Y i)) (x (Y i))) T := by
  have a := Fixed.var (F:=F) (X:=X × ℕ)
  have w := (a.fst.seq f).snd.snd.get ((a.fst.seq g).get a.snd)
  exact (f.fst.paid _ b).pair ((f.snd.fst.paid _ b).pair
    (f.fst.snd.fst.payTab (.int 0) w Y b e))

theorem ignite_paid {x : I → Initial} {s : I → Mem ℕ}
    (f : Paid F Y x T) (g : Paid F Y s T) (b : Budget T)
    (e : ∀ i, ((x i).1.2.1:ℝ) ≤ T i)
    (l : ∀ i, setupTime (x i).1.1 (x i).1.2.1 ≤ T i) :
    Paid F Y (fun i => (Relay.beginning (reindex (s i) (x i))).1) T := by
  have a := Fixed.var (F:=F) (X:=Initial × Mem ℕ)
  have w := (f.pair g).seq (reindex_paid a.fst a.snd b e)
  have r := w.seq ((boot_paid F _).mono l)
  exact r.fst.pair (((Fixed.num 0).paid _ b).pair r.snd)

end NR53.Alarm.Renumber
