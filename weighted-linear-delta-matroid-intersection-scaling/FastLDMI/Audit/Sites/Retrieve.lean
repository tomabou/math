import FastLDMI.Audit.Sites.Peel
import FastLDMI.Audit.Sites.Coat

/-!
Recover one list position by a paid traversal. The recovered label is
bound once, so reuse of its fields does not rescan the list. Copying
a child result onto the tail is the same scalar list loop used during
the large-star draft. Both charges coincide with `TF.emitCost`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF
variable {A : Type}

def seekList (k : ℕ) : List A → Measured (Option A)
  | [] => ⟨none,steps [.read,.jump]⟩
  | x::xs =>
    let y := seekList (k-1) xs
    ⟨if k = 0 then some x else y.result,y.time+steps [.read,.jump,.read,.add,.jump]⟩

theorem seekList_exact (k : ℕ) (l : List A) :
    seekList k l = ⟨l[k]?,emitCost l⟩ := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    rw [seekList,ih]
    cases k <;> simp [emitCost,steps,Nat.add_comm]

theorem seekList_at {k : ℕ} {l : List A} {x : A} :
    (seekList k l).result = some x ↔ ∃ i : Fin l.length, i.val = k ∧ l.get i = x := by
  rw [seekList_exact]
  change l[k]? = some x ↔ _
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨h,t⟩; exact ⟨⟨k,h⟩,rfl,t⟩
  rintro ⟨i,rfl,t⟩; exact ⟨i.isLt,t⟩

inductive Children (w : Finset (Fin n)) :
    ℕ → List (Entry V K) → List V → ℕ → Prop
  | nil {l} : Children w l [] [] (steps [.read,.jump,.write])
  | skip {l t q u U b} :
      b = seek w l u.api.width u.api.width →
      b.result = none → Children w (l+(u.api.width+1)) U q t →
      Children w l (u::U) q (b.time+steps [.read,.jump,.read,.read,.add,.add,.jump,.read,.jump,
        .read,.jump]+t)
  | take {l t q u U i a b y z} :
      y = seek w l u.api.width u.api.width →
      y.result = some i → u.api.fetch i a b →
      Children w (l+(u.api.width+1)) U q t →
      z = copy q a →
      Children w l (u::U) z.result (y.time+steps [.read,.jump,.read,.read,.add,.add,.jump,
        .read,.jump,.read,.jump]+t+steps [.read,.jump,.read,.jump]+b+z.time)

variable {w : Finset (Fin n)} {U : List (Entry V K)} {q : List V}

omit [DecidableEq V] [Field K] in
theorem children_iff : Children w k U q m ↔ Collect w k U q m := by
  constructor
  · intro v
    induction v with
    | nil => exact .nil
    | skip e b _ ih =>
      subst_vars
      exact .skip b ih
    | take e p b _ h ih =>
      subst_vars
      rw [copy_exact]
      exact .take p b ih
  intro v
  induction v with
  | nil => exact .nil
  | skip b _ ih => exact .skip rfl b ih
  | take p b _ ih => exact .take rfl p b ih (copy_exact _ _).symm

end FastLDMI.Audit.Sites
