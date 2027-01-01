import UIx

/-!
# Tabulation and early exit

Tabulation uses an array, so indexing the result does not replay earlier
iterations. A search visits each candidate at most once, in decreasing
address order. It stops as soon as an answer is available.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
variable {I J α F : Type} {n : ℕ}

namespace Job

/-- Array append is a single loop transition on the result buffer. -/
def save {k : ℕ} (xs : Vector α k) (a : α) : Job (Vector α (k+1)) :=
  .advance (fun _ => .ret (xs.push a))

def forwardBuild (f : Fin n → Job α) :
    (k : ℕ) → {i : ℕ} → Vector α i → i + k = n → Job (Vector α n)
  | 0, _, xs, e => pure (e ▸ xs)
  | k+1, i, xs, h => do
    let _ ← visit
    let a ← f ⟨i, by omega⟩
    let ys ← save xs a
    forwardBuild f k ys (by omega)

def build (f : Fin n → Job α) (k : ℕ) (h : k ≤ n) : Job (Vector α k) :=
  forwardBuild (fun i => f ⟨i.val,lt_of_lt_of_le i.isLt h⟩) k
    (Vector.emptyWithCapacity n) (Nat.zero_add _)

def tab [Ix I] (f : I → Job α) : Job (I → α) := do
  let data ← build (fun i => f (Ix.equiv.symm i)) (Ix.size I) le_rfl
  return fun i => data[(Ix.equiv i).val]

def matrix [Ix I] [Ix J] (f : I → J → Job Slot) : Job (Matrix I J Slot) := do
  let cells ← tab (fun ij : I × J => f ij.1 ij.2)
  return Matrix.of fun i j => cells (i,j)

def search (f : Fin n → Job (Option α)) : (k : ℕ) → k ≤ n → Job (Option α)
  | 0, _ => pure none
  | k+1, h => do
    let _ ← visit
    let r ← f ⟨k,h⟩
    match r with
    | some a => return some a
    | none => search f k (Nat.le_of_succ_le h)

def scan [Ix I] (f : I → Job (Option α)) : Job (Option α) :=
  search (fun i => f (Ix.equiv.symm i)) (Ix.size I) le_rfl

def scanList (l : List I) (f : I → Job (Option α)) : Job (Option α) :=
  match l with
  | [] => pure none
  | i :: is => do
    let _ ← visit
    let r ← f i
    match r with
    | some a => return some a
    | none => scanList is f

def every [Ix I] (f : I → Job Bool) : Job Bool := do
  let bad ← scan (fun i => do
    let ok ← f i
    return if ok then none else some ())
  return bad.isNone
end Job

variable [Field F] [Height F] [DecidableEq F] {s : Tape F} {c H b : ℕ}
namespace Checks

theorem save {k : ℕ} (s : Tape F) (H : ℕ) (xs : Vector α k) (a : α) :
    Checks s (Job.save xs a) 4 H (fun _ v => v = xs.push a) :=
  ⟨⟨trivial,trivial⟩,le_rfl,Nat.zero_le _,rfl⟩

theorem forwardBuild {f : Fin n → Job α} {P : Fin n → Tape F → α → Prop}
    (keep : ∀ i t u, t ≤ u → ∀ a, P i t a → P i u a)
    (step : ∀ i t, s ≤ t → Checks t (f i) c H (P i))
    (k : ℕ) {i : ℕ} (xs : Vector α i) (h : i+k = n)
    (pref : ∀ j : Fin n, ∀ hj : j.val < i, P j s xs[j.val]) :
    Checks s (Job.forwardBuild f k xs h) (k*(c+12)+2) H
      (fun t v => ∀ j : Fin n, P j t v[j.val]) := by
  induction k generalizing s i with
  | zero =>
    rw [Job.forwardBuild]
    simp only [Nat.add_zero] at h
    subst i
    exact .done (fun j => pref j j.isLt)
  | succ k ih =>
    rw [Job.forwardBuild, Nat.succ_mul]
    refine (visit s H).bind' (d := c + (4 + (k*(c+12)+2))) (by omega) le_rfl ?_
    intro t st _ _
    refine (step ⟨i, by omega⟩ t st).bind' (d := 4 + (k*(c+12)+2)) le_rfl le_rfl ?_
    intro u tu a pa
    refine (save u H xs a).bind' (d := k*(c+12)+2) le_rfl le_rfl ?_
    rintro w uw _ rfl
    refine ih (s := w) (fun j v wv => step j v (((st.trans tu).trans uw).trans wv)) _ _ ?_
    have hi : i < n := by omega
    intro j hj
    by_cases hji : j.val < i
    · rw [Vector.getElem_push_lt hji]
      exact keep _ _ _ ((st.trans tu).trans uw) _ (pref j hji)
    · have e : j = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
      subst j
      rw [Vector.getElem_push_eq]
      exact keep _ _ _ uw _ pa

theorem build {f : Fin n → Job α} {P : Fin n → Tape F → α → Prop}
    (keep : ∀ i t u, t ≤ u → ∀ a, P i t a → P i u a)
    (step : ∀ i t, s ≤ t → Checks t (f i) c H (P i)) (k : ℕ) (h : k ≤ n) :
    Checks s (Job.build f k h) (k * (c+12)+2) H
      (fun t v => ∀ i : ℕ, ∀ hi : i < k, P ⟨i,lt_of_lt_of_le hi h⟩ t v[i]) := by
  unfold Job.build
  have aux := forwardBuild (n := k)
    (f := fun i => f ⟨i.val,lt_of_lt_of_le i.isLt h⟩)
    (P := fun i => P ⟨i.val,lt_of_lt_of_le i.isLt h⟩)
    (fun _ => keep _) (fun _ => step _) k (Vector.emptyWithCapacity n)
    (Nat.zero_add _) (fun _ e => (Nat.not_lt_zero _ e).elim)
  exact aux.map fun _ _ _ all i hi => all ⟨i,hi⟩

theorem tab [Ix I] [Fintype I] {P : I → Tape F → α → Prop} {f : I → Job α}
    (keep : ∀ i t u, t ≤ u → ∀ a, P i t a → P i u a)
    (step : ∀ i t, s ≤ t → Checks t (f i) c H (P i)) :
    Checks s (Job.tab f) (card I * (c+12)+2) H (fun t v => ∀ i, P i t (v i)) := by
  unfold Job.tab
  have aux := build (f := fun i => f (Ix.equiv.symm i)) (P := fun i => P (Ix.equiv.symm i))
    (fun _ => keep _) (fun _ => step _) (Ix.size I) le_rfl
  refine aux.bind' (d := 0) (by rw [Ix.size_eq]) le_rfl ?_
  intro t _ data all
  refine .done ?_
  intro i
  have h := all (Ix.equiv i).val (Ix.equiv i).isLt
  simpa only [Fin.eta,Equiv.symm_apply_apply] using h

theorem vec [Ix I] [Fintype I] {v : I → F} {f : I → Job Slot}
    (step : ∀ i t, s ≤ t → Checks t (f i) c H (fun u a => u.Val a (v i) b)) :
    Checks s (Job.tab f) (card I * (c+12)+2) H (fun t a => t.Vec a v b) :=
  tab (P := fun i u a => u.Val a (v i) b) (fun _ _ _ h _ a => a.use h) step

theorem mat [Ix I] [Ix J] [Fintype I] [Fintype J]
    {v : Matrix I J F} {f : I → J → Job Slot}
    (step : ∀ i j t, s ≤ t → Checks t (f i j) c H (fun u a => u.Val a (v i j) b)) :
    Checks s (Job.matrix f) (card I * card J * (c+12)+2) H (fun t a => t.Mat a v b) := by
  unfold Job.matrix
  rw [← Fintype.card_prod]
  refine (vec (v := fun ij : I × J => v ij.1 ij.2) (f := fun ij => f ij.1 ij.2)
    (b := b) (fun ij => step _ _)).bind' (d := 0) le_rfl le_rfl ?_
  exact fun _ _ _ hv => .done (fun i j => hv (i,j))

theorem search {f : Fin n → Job (Option α)} {P : Tape F → α → Prop} {fail : Fin n → Prop}
    (step : ∀ i t, s ≤ t → Checks t (f i) c H (fun u r =>
      match r with | some a => P u a | none => fail i)) (k : ℕ) (h : k ≤ n) :
    Checks s (Job.search f k h) (k*(c+12)+2) H (fun u r =>
      match r with | some a => P u a | none => ∀ i : Fin n, i.val < k → fail i) := by
  induction k generalizing s with
  | zero =>
    rw [Job.search]
    exact .done (fun _ h => (Nat.not_lt_zero _ h).elim)
  | succ k ih =>
    rw [Job.search,Nat.succ_mul]
    refine (visit s H).bind' (d := c + (k*(c+12)+2)) (by omega) le_rfl ?_
    intro t st _ _
    refine (step ⟨k,h⟩ _ st).bind' (d := k*(c+12)+2) le_rfl le_rfl ?_
    rintro u tu (_|a) res
    · refine (ih (s := u) (fun i v uv => step i v (st.trans (tu.trans uv)))
        (Nat.le_of_succ_le h)).map ?_
      rintro v _ (_|a) rest
      · intro i hi
        by_cases e : i.val = k
        · exact (show i = ⟨k,h⟩ from Fin.ext e).symm ▸ (show fail ⟨k,h⟩ from res)
        exact rest i (by omega)
      · exact rest
    · exact .done res

theorem scan [Ix I] [Fintype I] {f : I → Job (Option α)} {P : Tape F → α → Prop}
    {fail : I → Prop}
    (step : ∀ i t, s ≤ t → Checks t (f i) c H (fun u r =>
      match r with | some a => P u a | none => fail i)) :
    Checks s (Job.scan f) (card I*(c+12)+2) H (fun u r =>
      match r with | some a => P u a | none => ∀ i, fail i) := by
  unfold Job.scan
  rw [← Ix.size_eq I]
  refine (search (P := P) (fail := fun i => fail (Ix.equiv.symm i))
    (f := fun i => f (Ix.equiv.symm i)) (fun _ => step _) _ le_rfl).map ?_
  rintro t _ (_|a) res
  · intro i
    simpa only [Equiv.symm_apply_apply] using res (Ix.equiv i) (Ix.equiv i).isLt
  · exact res

theorem scanList (l : List I) {f : I → Job (Option α)} {P : Tape F → α → Prop}
    {fail : I → Prop}
    (step : ∀ i, i ∈ l → ∀ t, s ≤ t → Checks t (f i) c H (fun u r =>
      match r with | some a => P u a | none => fail i)) :
    Checks s (Job.scanList l f) (l.length*(c+12)+2) H (fun u r =>
      match r with | some a => P u a | none => ∀ i ∈ l, fail i) := by
  induction l generalizing s with
  | nil => rw [Job.scanList]; exact .done (by simp)
  | cons i l ih =>
    rw [Job.scanList,List.length_cons,Nat.succ_mul]
    refine (visit s H).bind' (d := c + (l.length*(c+12)+2)) (by omega) le_rfl ?_
    intro t st _ _
    refine (step i List.mem_cons_self _ st).bind' (d := l.length*(c+12)+2) le_rfl le_rfl ?_
    rintro u tu (_|a) res
    · refine (ih (s := u) (fun j m v uv =>
        step j (List.mem_cons_of_mem _ m) v (st.trans (tu.trans uv)))).map ?_
      rintro v _ (_|a) rest
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|m
        · exact res
        · exact rest _ m
      · exact rest
    · exact .done res

theorem every [Ix I] [Fintype I] {P : I → Prop} {f : I → Job Bool}
    (step : ∀ i t, s ≤ t → Checks t (f i) c H (fun _ r => r = true ↔ P i)) :
    Checks s (Job.every f) (card I*(c+12)+2) H (fun _ r => r = true ↔ ∀ i, P i) := by
  unfold Job.every
  refine (scan (I := I) (α := Unit) (s := s) (c := c) (H := H)
    (P := fun _ _ => ¬ ∀ i, P i) (fail := P) ?_).bind' (d := 0) le_rfl le_rfl ?_
  · intro i t st
    refine (step i t st).bind' (d := 0) le_rfl le_rfl ?_
    rintro u _ (_|_) e
    · exact .done (fun h => Bool.false_ne_true (e.mpr (h i)))
    · exact .done (e.mp rfl)
  · rintro t _ (_|a) e
    · exact .done (iff_of_true rfl e)
    · exact .done (iff_of_false Bool.false_ne_true e)
end Checks
end SymbolicRank.Uniform
