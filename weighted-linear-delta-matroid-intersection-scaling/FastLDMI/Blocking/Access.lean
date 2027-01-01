import FastLDMI.Blocking.Trie
import FastLDMI.Blocking.Choice

/-!
The extensional interface to binary tries. A table is represented
by a single root pointer. Relative to any such representation the
elapsed time and value of a read or update are exactly those of the
path-copy implementation. Thus all versions remain readable.
-/

namespace FastLDMI.Blocking.Sparse
open MM

variable {n : ℕ} {A K : Type}

def lookup (t : Fin n → A) (i : Fin n) : Result A :=
  ⟨t i, 1 + (heightRun n).cost + (2 + 9*levels n)⟩

def edit (t : Fin n → A) (i : Fin n) (x : A) : Result (Fin n → A) :=
  ⟨Function.update t i x, 1 + (heightRun n).cost + (3 + 12*levels n)⟩

theorem lookup_exact (t : Trie A (levels n)) (i : Fin n) :
    lookup t.data i =
    let h := heightRun n
    let r := t.get i.val
    ⟨r.value,1+h.cost+r.cost⟩ := by
  simp only [lookup,Trie.data,Trie.get_cost]

theorem edit_exact (t : Trie A (levels n)) (i : Fin n) (x : A) :
    edit t.data i x =
    let h := heightRun n
    let r := t.put i.val x
    ⟨r.value.data,1+h.cost+r.cost⟩ := by
  simp only [edit,Trie.data_put,Trie.put_cost]

theorem represent (t : Fin n → A) (v : A) : ∃ a : Trie A (levels n), a.data = t := by
  have e (s : Finset (Fin n)) : ∃ a : Trie A (levels n), ∀ i ∈ s, a.data i = t i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.flat v,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a,h⟩ := ih
      refine ⟨(a.put i.val (t i)).value,?_⟩
      intro j hj
      rw [Trie.data_put]
      rcases Finset.mem_insert.mp hj with rfl|w
      · rw [Function.update_self]
      have ne : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne ne,h _ w]
  obtain ⟨a,h⟩ := e Finset.univ
  exact ⟨a,funext fun i => h i (Finset.mem_univ _)⟩

theorem levels_pos (n : ℕ) : 0 < levels n := Nat.succ_pos _

def price (n : ℕ) := 64 * levels n ^ 2

theorem price_le (n : ℕ) : 32*levels n ≤ price n := by
  have h := levels_pos n
  unfold price
  nlinarith

theorem price_pos (n : ℕ) : 32 ≤ price n :=
  le_trans (Nat.le_mul_of_pos_right _ (levels_pos n)) (price_le _)

theorem lookup_le (t : Fin n → A) (i : Fin n) : (lookup t i).cost ≤ 15*levels n := by
  have h := (height_exact n).2
  have l := levels_pos n
  unfold lookup
  simp only []
  omega

theorem edit_le (t : Fin n → A) (i : Fin n) (x : A) : (edit t i x).cost ≤ price n := by
  have h := (height_exact n).2
  have l := levels_pos n
  have p := price_le n
  simp only [edit]
  omega

variable [Field K]

/-- Read a cell and inspect its link. With a parent, fetch two fields,
recurse at its index, multiply one coefficient and create a pair. With
no parent, inspect the frozen bit, select a scalar and create a pair. -/
def climb (T : Store (Fin n) K) : ℕ → Fin n → Result (Fin n × K)
  | 0,x => ⟨(x,0),1+1+1+2⟩
  | k+1,x =>
    let r := lookup T x
    match r.value.2.2 with
    | none => ⟨(x,if r.value.2.1 then 0 else 1),2+r.cost+2+2+2+2+2⟩
    | some (y,b) =>
      let a := climb T k y
      ⟨(a.value.1,b*a.value.2),2+r.cost+2+2+2+1+a.cost+2+1+2⟩

def resolve (T : Store (Fin n) K) (x : Fin n) : Result (Fin n × K) :=
  let h := heightRun n
  let a := climb T h.value x
  ⟨a.value,1+h.cost+1+a.cost⟩

theorem climb_spec (T : Store (Fin n) K) (k : ℕ) (x : Fin n) :
    (climb T k x).value = find T k x ∧ (climb T k x).cost ≤ 5+32*levels n*k := by
  induction k generalizing x with
  | zero => exact ⟨rfl,by simp [climb]⟩
  | succ k ih =>
    have h := lookup_le T x
    have l := levels_pos n
    rw [climb,find]
    cases u : (T x).2.2 with
    | none =>
      have z : (lookup T x).value.2.2 = none := u
      simp only [z,mul_add,mul_one]
      exact ⟨rfl,by omega⟩
    | some p =>
      obtain ⟨y,b⟩ := p
      have z : (lookup T x).value.2.2 = some (y,b) := u
      obtain ⟨eq,le⟩ := ih y
      simp only [z,mul_add,mul_one,eq]
      exact ⟨trivial,by omega⟩

theorem resolve_spec (T : Store (Fin n) K) (x : Fin n) :
    (resolve T x).value = representative n T x ∧ (resolve T x).cost ≤ price n := by
  obtain ⟨a,b⟩ := height_exact n
  have p := levels_pos n
  obtain ⟨eq,le⟩ := climb_spec T (levels n) x
  simp only [resolve,a,eq,price]
  exact ⟨rfl,by nlinarith⟩

end FastLDMI.Blocking.Sparse
