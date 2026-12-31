import Rank2.Internal.BankTree
import Mathlib.SetTheory.Cardinal.NatCard

/-! Page trees represent arbitrary tables, including tables of handles.
For each finite type the correspondence with addresses is fixed once
for the entire program. No indexing operation searches for a label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank

def slot {I : Type} [Finite I] (i : I) : ℕ := (Finite.equivFin I i).val

theorem slot_lt {I : Type} [Finite I] (i : I) : slot i < 2^(Nat.card I).size :=
  ((Finite.equivFin I i).isLt).trans (Nat.lt_size_self _)

theorem slot_inj {I : Type} [Finite I] : Function.Injective (slot (I := I)) :=
  fun _ _ h => (Finite.equivFin I).injective (Fin.ext h)

structure Array (I A : Type) where
  finite : Finite I
  root : Page A (Nat.card I).size
  full : letI := finite; ∀ i : I, (root.get (slot i)).val.isSome = true

namespace Array
variable {A I : Type}

def read (v : Array I A) (i : I) : Run A :=
  letI := v.finite
  let p := v.root.get (slot i)
  ⟨p.val.get (v.full i), p.work, p.peak⟩

theorem get_read (v : Array I A) (i : I) :
    letI := v.finite
    (v.root.get (slot i)).val = some (v.read i).val := by
  let := v.finite
  exact (Option.some_get (v.full i)).symm

theorem read_cost (v : Array I A) (i : I) :
    (v.read i).work = 5*(Nat.card I).size+1 ∧ (v.read i).peak = 0 :=
  letI := v.finite
  Page.get_cost _ _

def write (v : Array I A) (i : I) (x : A) : Run (Array I A) :=
  letI := v.finite
  let p := v.root.set (slot i) x
  ⟨⟨v.finite,p.val,by
    intro j
    rw [Page.get_set _ _ _ _ (slot_lt i) (slot_lt j)]
    split
    · rfl
    · exact v.full j⟩, p.work, p.peak⟩

theorem read_write [DecidableEq I] (v : Array I A) (i j : I) (x : A) :
    ((v.write i x).val.read j).val = if j = i then x else (v.read j).val := by
  let := v.finite
  apply Option.some.inj
  rw [← get_read]
  change ((v.root.set (slot i) x).val.get (slot j)).val = _
  rw [Page.get_set _ _ _ _ (slot_lt i) (slot_lt j),get_read]
  by_cases h : j = i <;> simp [slot_inj.eq_iff,h]

theorem write_cost (v : Array I A) (i : I) (x : A) :
    (v.write i x).work = 8*(Nat.card I).size+2 ∧ (v.write i x).peak = 0 :=
  letI := v.finite
  Page.set_cost _ _ _

variable [Fintype I]

def lay (f : I → Run A) : List I → Run (Page A (Nat.card I).size)
  | [] => Page.empty _
  | i :: l => (lay f l).bind fun r =>
    (Run.step i).bind fun j => (f j).bind fun a => r.set (slot j) a

theorem lay_full (f : I → Run A) (l : List I) (i : I) (hi : i ∈ l) :
    ((lay f l).val.get (slot i)).val = some (f i).val := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    simp only [lay,Run.bind_val,Run.step]
    rw [Page.get_set _ _ _ _ (slot_lt a) (slot_lt i)]
    by_cases h : i = a
    · simp [h]
    · simpa [slot_inj.eq_iff,h] using ih (by simpa [h] using hi)

def create (f : I → Run A) : Run (Array I A) :=
  let p := lay f Finset.univ.toList
  ⟨⟨inferInstance,p.val,fun i => by
    rw [lay_full f _ _ (by simp)]
    rfl⟩,p.work,p.peak⟩

theorem read_create (f : I → Run A) (i : I) : ((create f).val.read i).val = (f i).val := by
  apply Option.some.inj
  rw [← get_read]
  exact lay_full f _ i (by simp)

end Array
end Rank2.Bank
