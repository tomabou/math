import GMP.Panels.RegistryRead

/-!
# Issuing the initial insertions in address order
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors

variable {S : Type} (p : Listener S)

def enroll (z : ℕ × Store × S) : Run (Store × S) :=
  Cost.bind (read z.2.1.1 z.1 (false,0,0)) fun e =>
  branch (ret e.1)
    (fun _ => frame p (z.2.1,z.2.2,true,z.1,e.2.1))
    (fun _ => ret z.2)

def populate := Commit.bounded (enroll p)

theorem enroll_checked (h : Checked Bit p) : Checked Bit (enroll p) := by
  certify_cost [Checked.frame (W := Store) h]

theorem populate_checked (h : Checked Bit p) : Checked Bit (populate p) :=
  Commit.bounded_checked (enroll_checked p h)

variable {p} {R : Model S} {s : S} {a : Store} {n m c k : ℕ} {u : Front (Fin n)}

def prior (u : Front (Fin n)) (m : ℕ) : Front (Fin n) :=
  ⟨fun i => u.keep i && decide (i.val < m),u.tint⟩

theorem prior_empty (u : Front (Fin n)) : rows (prior u 0) = 0 := by
  simp [rows,keys,prior]

theorem prior_all (u : Front (Fin n)) : prior u n = u := by
  simp [prior]

theorem prior_dead {i : Fin n} (e : u.keep i = false) :
    prior u (i.val+1) = prior u i.val := by
  unfold prior
  congr 1
  funext j
  by_cases h : j = i
  · simp [h,e]
  have ne := Fin.val_injective.ne h
  simp only [show (j.val < i.val + 1) ↔ (j.val < i.val) by omega]

theorem prior_active {i : Fin n} (e : u.keep i = true) :
    rows (prior u (i.val+1)) = row u i ::ₘ rows (prior u i.val) := by
  have eq : (prior u (i.val+1)).erase i = prior u i.val := by
    unfold Front.erase prior
    congr 1
    funext j
    by_cases h : j = i
    · simp [h]
    have ne := Fin.val_injective.ne h
    simp only [h,ite_false,show (j.val < i.val + 1) ↔ (j.val < i.val) by omega]
  rw [rows_erase (u := prior u (i.val+1)) (i := i) (by simp [prior,e]),eq]
  rfl

theorem enroll_spec (h : Funded p (Legal n) R c) (rep : Rep u a)
    (i : Fin n) (act : R s (rows (prior u i.val)) k) :
    let z := enroll p (i.val,a,s)
    z.1.1 = a ∧ ∃ j, R z.1.2 (rows (prior u (i.val+1))) j ∧ z.2+j ≤ k+(c+3) := by
  simp only [enroll,Cost.bind,(rep.read i).1,(rep.read i).2]
  cases e : u.keep i with
  | false =>
    rw [prior_dead e]
    exact ⟨rfl,k,act,by change 1+1+1+k ≤ _; omega⟩
  | true =>
    let cmd : Command Row := (true,row u i)
    obtain ⟨j,next,pay⟩ := h.change (c := cmd) act (legal _)
      (legal (prior u (i.val+1))) (prior_active e)
    exact ⟨rfl,j,next,by change 1+(0+(p (s,cmd)).2+1)+1+j ≤ _; omega⟩

theorem populate_prior (h : Funded p (Legal n) R c) (rep : Rep u a)
    (empty : R s 0 k) (le : m ≤ n) :
    let z := populate p (m,a,s)
    z.1.1 = a ∧ ∃ j, R z.1.2 (rows (prior u m)) j ∧ z.2+j ≤ k+(c+5)*m+1 := by
  unfold populate Commit.bounded
  induction m with
  | zero =>
    rw [prior_empty]
    exact ⟨rfl,k,empty,by change 1+k ≤ _; omega⟩
  | succ m ih =>
    let i : Fin n := ⟨m,le⟩
    obtain ⟨same,t,act,pay⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨stored,j,next,cost⟩ := enroll_spec h rep i act
    rw [loop_succ,Nat.mul_succ]
    dsimp only
    have map : (loop m (fun i s => enroll p (i,s)) (a,s)).1 =
        (a,(loop m (fun i s => enroll p (i,s)) (a,s)).1.2) := Prod.ext same rfl
    rw [map]
    refine ⟨stored,j,next,?_⟩
    simp only [i] at cost
    dsimp only at pay
    omega

theorem populate_spec (h : Funded p (Legal n) R c) (rep : Rep u a) (empty : R s 0 k) :
    let z := populate p (n,a,s)
    z.1.1 = a ∧ ∃ j, R z.1.2 (rows u) j ∧ z.2+j ≤ k+(c+5)*n+1 := by
  simpa only [prior_all] using populate_prior h rep empty (m := n) le_rfl

end GMP.Panels.Registry
