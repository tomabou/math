import NR53.TapeFold
import NR53.Amortized

/-! A fold over an explicit list with a different charged quantity for every index read from it. -/
set_option autoImplicit false
namespace NR53.Tape
open Finset
variable {V : Type} {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

variable {Y X : Type}

def expense (ids : Ids) (u : ℕ → ℕ) := ∑ j ∈ range ids.1, u (ids.2 j)

theorem amortized_fold {a : I → X} {ids : I → Ids} {z : I → Y} {f : I → Y → ℕ → Y}
    {U : I → ℕ → ℕ} (h : Budget T) (g : ∀ i j, 1 ≤ U i j)
    (src : Paid F a ids T) (beginning : Paid F a z T)
    (limit : ∀ i, (expense (ids i) (U i):ℝ) ≤ T i)
    (step : Paid F (fun j : I × Y × ℕ => (a j.1,j.2.1,j.2.2))
      (fun j => f j.1 j.2.1 j.2.2) (fun j => (U j.1 j.2.2:ℝ))) :
    Paid F a (fun i => fold (f i) (z i) (ids i)) T := by
  let n i := (ids i).1
  let s := fun i => scan (z i) (fun k v => f i v ((ids i).2 k))
  let u := fun i j => (U i ((ids i).2 j):ℝ)
  have r i j (_ : j < n i) : 1 ≤ u i j := by unfold u;exact_mod_cast g i ((ids i).2 j)
  have l i : ∑ j ∈ range (n i), u i j ≤ (1:ℕ)*T i := by
    simpa only [u,n,expense,Nat.cast_one,one_mul,Nat.cast_sum] using limit i
  apply (Paid.input.pair src).seq
  apply Paid.amortized (s:=s) (n:=n) (U:=u) h r 1 l
    Paid.input.snd.fst (Paid.input.fst.seq beginning)
  have p := Paid.input (F:=F) (T:=fun j : Tick n => u j.1 j.2.val)
    (a:=fun j : Tick n => (((a j.1,ids j.1),j.2.val),s j.1 j.2.val))
  have cell := (p.fst.fst.snd.snd.pair p.fst.snd).thenFixed
    (Fixed.left.get Fixed.right) (fun j => r _ _ j.2.isLt)
  exact (p.fst.fst.fst.pair (p.snd.pair cell)).seq (step.pull
    (fun j : Tick n => (j.1,s j.1 j.2.val,(ids j.1).2 j.2.val)))

end NR53.Tape
