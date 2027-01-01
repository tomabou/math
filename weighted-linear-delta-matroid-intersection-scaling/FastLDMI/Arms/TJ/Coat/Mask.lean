import FastLDMI.Arms.TJ.Shield.Lock

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Coat

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {G : TF.Book V K n} {u : ℕ → Bool} {Y : Shield.Pins V}
open Shield

/-! # Masked input and output passes

The row belongs to a suspended caller. The edit pass saves each addressed
cell before clearing it. It restores the saved cells after the nested call.
The returned function denotes the row visible to that call. The step list
includes the restoration. The mask at an address is either a stored bit,
or membership in D followed by the stored partner's membership in s.
Each region carries its cached ordered address list.
-/

def clear (D : Finset V) (r : V → K) : List V → Measured (V → K)
  | [] => ⟨r,steps [.read,.jump,.read]⟩
  | i::l =>
    let y := clear D r l
    ⟨if i ∈ D then Function.update y.result i 0 else y.result,
      y.time+steps [
        .read,.jump,.read,.read,.read,.jump,.read,.read,.jump,.read,
        .read,.write,.write,.read,.jump,.read,.write,.read,.jump,.write]⟩

theorem clear_spec (D : Finset V) (r : V → K) (l : List V) :
    (clear D r l).result = drop (l.toFinset ∩ D) r ∧
    (clear D r l).time = 20*l.length+3 := by
  induction l with
  | nil => exact ⟨by ext;simp [clear,drop],rfl⟩
  | cons i l ih =>
    refine ⟨?_,?_⟩
    · ext j
      by_cases b : j = i
      · subst j
        by_cases a : i ∈ D <;> simp [a,clear,drop,ih.1]
      by_cases a : i ∈ D <;> simp [a,b,clear,ih.1,drop]
    change (clear D r l).time + 20 = _
    rw [ih.2,List.length_cons];omega

theorem edit (d : Axis V) (m : D ⊆ s) (r : V → K) :
    (clear D r (Coordinates.order d s)).result = drop D r ∧
    (clear D r (Coordinates.order d s)).time = 20*s.card+3 := by
  simpa [inter_eq_right.mpr m] using clear_spec D r (Coordinates.order d s)

def revise (f : ℕ → K → Measured K) : List K → ℕ → Measured (List K)
  | [],_ => ⟨[],steps [.read,.jump,.write]⟩
  | x::l,i =>
    let y := f i x
    let z := revise f l (i+1)
    ⟨y.result :: z.result,y.time+z.time+steps [
      .read,.jump,.read,.read,.jump,.read,.add,.jump,.read,.read,.write,.write]⟩

theorem revise_time {f : ℕ → K → Measured K} (e : ∀ i x, (f i x).time ≤ c)
    (l : List K) (i : ℕ) :
    (revise f l i).time ≤ (c+12)*l.length+3 := by
  induction l generalizing i with
  | nil => simp [revise,steps]
  | cons x l ih =>
    specialize ih (i+1)
    specialize e i x
    change (f i x).time + (revise f l (i+1)).time + 12 ≤ _
    rw [List.length_cons,Nat.mul_add,Nat.mul_one];omega

theorem revised (f : ℕ → K → Measured K) (l : List K) (i : ℕ) :
    (revise f l i).result = List.ofFn (fun j : Fin l.length =>
      (f (i+j.val) (l.get j)).result) := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [revise,List.ofFn_succ]
    dsimp only
    rw [ih]
    congr 1
    apply congrArg List.ofFn
    ext j
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem revise_fn (f : ℕ → K → Measured K) (x : Fin n → K) :
    (revise f (List.ofFn x) 0).result = List.ofFn (fun i => (f i.val (x i)).result) := by
  rw [revised]
  apply List.ext_get
  · simp
  intro i h l
  simp

end Coat

end
end FastLDMI.Arms.TJ
