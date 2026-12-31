import Rank2.OnlineLocal.Guard

/-! Lazy iteration over a fixed ordinal range. The logical suffix
in the dependent type is never constructed. Each step constructs
one index by subtraction and may stop without touching later slots. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online
universe u
variable {I : Type} {n k : ℕ}

def suffix (f : Fin n → I) (k : ℕ) (h : k ≤ n) :=
  List.ofFn fun i : Fin k => f ⟨n-k+i.val,by omega⟩

theorem suffix_zero (f : Fin n → I) (h : 0 ≤ n) : suffix f 0 h = [] := List.ofFn_zero

theorem suffix_next (f : Fin n → I) (h : k+1 ≤ n) :
    suffix f (k+1) h = f ⟨n-(k+1),by omega⟩ :: suffix f k (by omega) := by
  unfold suffix
  rw [List.ofFn_succ]
  congr 2
  funext i
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

theorem suffix_all (f : Fin n → I) : suffix f n le_rfl = List.ofFn f := by
  simp [suffix]

def spanLoop (f : Fin n → I) {P : List I → Type u} (z : Unit → P [])
    (s : ∀ i (l : Guard (List I)), (Unit → P l.spec) → P (i::l.spec)) :
    (k : ℕ) → (h : k ≤ n) → P (suffix f k h)
  | 0,h => by rw [suffix_zero];exact z ()
  | k+1,h => by
    rw [suffix_next]
    let i := f ⟨n-(k+1),by omega⟩
    exact Guard.call (P:=fun l : List I => (Unit → P l) → P (i::l))
      (s i) (suffix f k (by omega)) (fun _ => spanLoop f z s k (by omega))

def rangeLoop (n : ℕ) {P : List (Fin n) → Type u} (z : Unit → P [])
    (s : ∀ i (l : Guard (List (Fin n))), (Unit → P l.spec) → P (i::l.spec)) :
    P (List.finRange n) :=
  Eq.mp (congrArg P (suffix_all id)) (spanLoop id z s n le_rfl)

end Rank2.OnlineLocal
