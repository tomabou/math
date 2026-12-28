import GMP.Panels.Queue

/-!
# The ledger and the disabled set after processing a path
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n h i : ℕ} {q : Directory S}
  {u v : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b c : Book} {r : Groups} {o : Owners n} {x : Fin n} {xs : List (Fin n)}
  {w : Policy} {a a' : Ledger} {X : Finset (Fin n)} {order : Order n}
  {buf : Buffer} {z : Positions (Fin n)}

def logs (b : Book) (w : Policy) : Ledger → List (Fin n) → Ledger
  | a, [] => a
  | a, x::xs => logs b w (record a w (b.info x.val) x.val) xs

def exclusions (b : Book) (w : Policy) (o : Owners n) (order : Order n) :
    Ledger → List (Fin n) → Finset (Fin n)
  | _, [] => ∅
  | a, x::xs => adopted o a w b x (order x) ∪
      exclusions b w o order (record a w (b.info x.val) x.val) xs

def paperwork (b : Book) : List (Fin n) → ℕ
  | [] => 1
  | x::xs => disableCost b x + 40 + paperwork b xs

def Admitted (b : Book) (order : Order n) (r : Groups) (o : Owners n)
    (a : Ledger) (xs : List (Fin n)) : Prop :=
  ∀ x ∈ xs, Registered b x (order x) r o a

theorem Admitted.tail (g : Admitted b order r o a (x::xs))
    (same : Restricted u v b c X) (size : a'.size = a.size) :
    Admitted c order r o a' xs :=
  fun i hi => (g i (List.mem_cons_of_mem _ hi)).keep same size

theorem Restricted.logs (same : Restricted u v b c X) (w : Policy)
    (a : Ledger) (xs : List (Fin n)) : Commit.logs c w a xs = Commit.logs b w a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [Commit.logs,Commit.logs,same.info,ih]

theorem Restricted.exclusions (same : Restricted u v b c X) (w : Policy) (o : Owners n)
    (order : Order n) (a : Ledger) (xs : List (Fin n)) :
    Commit.exclusions c w o order a xs = Commit.exclusions b w o order a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [Commit.exclusions,Commit.exclusions,same.info,ih]
    simp only [adopted,same.orbit,same.info]

theorem Restricted.paperwork (same : Restricted u v b c X) (xs : List (Fin n)) :
    Commit.paperwork c xs = Commit.paperwork b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Commit.paperwork,Commit.paperwork,same.cost,ih]

def Processed (C : Catalog q n) (o : Owners n) (order : Order n) (u : Front (Fin n))
    (w : Policy) (a : Ledger) (r : Groups) (b : Book) (s : Desk S)
    (xs : List (Fin n)) (buf : Buffer) (z : Run (Buffer × Docket S)) (cap : ℕ) : Prop :=
  z.1.1 = buf ∧ Filed C o u w a r b s (logs b w a xs) (exclusions b w o order a xs)
    (z.1.2,z.2) cap

end GMP.Panels.Commit
