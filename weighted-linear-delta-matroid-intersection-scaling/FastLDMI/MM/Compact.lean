import FastLDMI.MM.Bank
import Mathlib.Data.List.Nodup

/-! Materializing a compact index array from a Boolean mask. The
intermediate list stores its length. Even a separate traversal from the
front for every array cell has quadratic total cost. -/

namespace FastLDMI.MM

theorem visits_le {n : ℕ} (cost : Fin n → ℕ) (is : List (Fin n)) {T : ℕ}
    (h : ∀ i, cost i ≤ T) :
    visits cost is ≤ 1 + is.length * (T + 3) := by
  induction is with
  | nil => simp [visits]
  | cons i rest ih =>
    rw [visits,List.length_cons,Nat.succ_mul]
    have := h i
    omega

theorem tabulate_spec {A : Type} {n : ℕ} (b : Bound n) (f : Fin n → Result A) {T : ℕ}
    (h : ∀ i, (f i).cost ≤ T) :
    (tabulate b f).value = (fun i => (f i).value) ∧
    (tabulate b f).cost ≤ loopCost n T := by
  rw [b.eq_given]
  have hv := visits_le _ (List.finRange n) h
  rw [List.length_finRange] at hv
  simp only [tabulate,vec_get,loopCost]
  exact ⟨trivial,by omega⟩

namespace Schur
open Finset

structure Chosen {m k : ℕ} (b : Flags m) (f : Fin k → Fin m) : Prop where
  injective : Function.Injective f
  range : ∀ i, i ∈ mask b ↔ ∃ j, f j = i

variable {m k : ℕ} {b : Flags m} {f : Fin k → Fin m}

theorem Chosen.card (h : Chosen b f) : k = (mask b).card := by
  have e : mask b = univ.image f := by ext i; rw [h.range]; simp
  rw [e,card_image_of_injective _ h.injective,card_univ,Fintype.card_fin]

theorem Chosen.le (h : Chosen b f) : k ≤ m := by
  simpa using Fintype.card_le_of_injective f h.injective

structure Bucket (m : ℕ) where
  items : List (Fin m)
  count : Bound items.length

structure Selection (m : ℕ) where
  size : ℕ
  index : Fin size → Fin m

/-- Loop over scalar indices. On return, read the flag and both fields,
compute a list with one more cell and its new count, package both words,
then select between the two buckets. -/
def gather (b : Flags m) : List (Fin m) → Result (Bucket m)
  | [] => ⟨⟨[],⟨0,rfl⟩⟩,1+1+1+2⟩
  | i :: rest =>
    let u := gather b rest
    let bit := (Code.read (F := ℕ)).run (b,i)
    let pushed : Bucket m := ⟨i :: u.value.items,
      ⟨u.value.count.length+1, by rw [u.value.count.correct,List.length_cons]⟩⟩
    ⟨if bit.value then pushed else u.value,
      1+1+1+u.cost+1+bit.cost+2+2+1+2+1+1⟩

theorem gather_spec (b : Flags m) (xs : List (Fin m)) :
    (gather b xs).value.items = xs.filter b ∧ (gather b xs).cost = 5 + 14*xs.length := by
  induction xs with
  | nil => simp [gather]
  | cons i xs ih =>
    simp only [gather,Code.run_eq,Code.work,ih.2,List.length_cons,List.filter_cons]
    cases b i <;> simp [ih.1] <;> omega

/-- A linked-list read. Each skipped position requires a test, branch,
tail read, decrement and recursive call. -/
def fetch : (xs : List (Fin m)) → Fin xs.length → Result (Fin m)
  | x::_, ⟨0,_⟩ => ⟨x,1+1+1⟩
  | _::xs, ⟨i+1,hi⟩ =>
    let z := fetch xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    ⟨z.value,1+1+1+1+1+z.cost⟩

theorem fetch_spec (xs : List (Fin m)) (i : Fin xs.length) :
    (fetch xs i).value = xs.get i ∧ (fetch xs i).cost ≤ 3+5*xs.length := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨_|j,hj⟩ := i
    · simp [fetch]
    · have h := ih ⟨j,Nat.lt_of_succ_lt_succ hj⟩
      simp only [fetch,List.get_cons_succ,List.length_cons,h.1]
      exact ⟨trivial,by omega⟩

def freeze (u : Bucket m) : Result (Selection m) :=
  let z := tabulate u.count (fetch u.items)
  ⟨⟨u.count.length, fun i => z.value (Fin.cast u.count.correct i)⟩,2+z.cost+2⟩

theorem freeze_spec (u : Bucket m) :
    (freeze u).value = ⟨u.items.length,u.items.get⟩ ∧
    (freeze u).cost ≤ 4 + loopCost u.items.length (3+5*u.items.length) := by
  obtain ⟨xs,d⟩ := u
  rw [d.eq_given]
  obtain ⟨hv,hc⟩ := tabulate_spec (Bound.given xs.length) (fetch xs)
    (T := 3+5*xs.length) (fun i => (fetch_spec xs i).2)
  simp only [freeze,hv,fun i => (fetch_spec xs i).1]
  exact ⟨rfl,by omega⟩

/-- The index range is the enumeration of the loop, as in `tabulate`. -/
def compact (b : Flags m) : Result (Selection m) :=
  let u := gather b (List.finRange m)
  let z := freeze u.value
  ⟨z.value,1+1+u.cost+1+z.cost⟩

theorem compact_chosen (b : Flags m) : Chosen b (compact b).value.index := by
  have h := (freeze_spec (gather b (List.finRange m)).value).1
  change (compact b).value = _ at h
  rw [h]
  change Chosen b (gather b (List.finRange m)).value.items.get
  rw [(gather_spec _ _).1]
  constructor
  · exact List.nodup_iff_injective_get.mp ((List.nodup_finRange m).filter _)
  · intro i
    rw [← List.mem_iff_get]
    simp

theorem compact_cost (b : Flags m) : (compact b).cost ≤ 20*(m+1)^2 := by
  have e := (gather_spec b (List.finRange m)).2
  rw [List.length_finRange] at e
  have c := (freeze_spec (gather b (List.finRange m)).value).2
  let k := (gather b (List.finRange m)).value.items.length
  have hk : k ≤ m := by
    have := (compact_chosen b).le
    simpa only [compact,(freeze_spec _).1] using this
  change _ ≤ 4 + loopCost k (3+5*k) at c
  have cp : k^2 ≤ m^2 := Nat.pow_le_pow_left hk _
  unfold loopCost at c
  simp only [compact,e]
  ring_nf at c ⊢
  omega

end Schur
end FastLDMI.MM
