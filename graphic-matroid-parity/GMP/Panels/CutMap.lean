import GMP.Panels.CutFamily

/-!
# Constructing the inverse Euler table of raw unit names

Only unit copies are entered. An entry stores the first global id,
so both its even and odd slots can be removed by the filtering pass.
-/

namespace GMP.Panels.Cuts.Inverse

open GMP.Cost GMP.Shell Ancestry

abbrev Data := Array Meta × Array RawAt

def active (w : Data) (x : ℕ) := (Meta.readAt w.1 (2*x)).kind = 3
def rank (w : Data) (x : ℕ) := (w.2[x]?.getD RawAt.blank).rank

structure Input (w : Data) (n L : ℕ) : Prop where
  address : ∀ x < w.2.size, active w x → 0 < x ∧ 2*x+1 < n
  bound : ∀ x < w.2.size, rank w x < L
  inj : ∀ x < w.2.size, ∀ y < w.2.size, rank w x = rank w y → x = y

def point (z : ℕ × Data × Array ℕ) : Run (Data × Array ℕ) :=
  Cost.bind (Cost.mul 2 z.1) fun x =>
  Cost.bind (Cost.read z.2.1.1 x Meta.blank) fun m =>
  branch (Cost.eq m.kind 3) (fun _ =>
    Cost.bind (Cost.read z.2.1.2 z.1 RawAt.blank) fun t =>
    edit z.2 t.rank x) (fun _ => ret z.2)

def create (z : Data × ℕ) : Run (Data × Array ℕ) :=
  Cost.bind (Cost.size z.1.2) fun count =>
  Cost.bind (extend (z,count) z.2 0) fun r =>
  Commit.bounded point (r.1.2,r.1.1.1,r.2)

theorem point_checked : Checked Bit point := by certify_cost

theorem create_checked : Checked Bit create := by
  certify_cost [Commit.bounded_checked point_checked]

variable {w : Data} {n L k x i : ℕ} {a : Array ℕ}

theorem skip (h : ¬ active w x) (a : Array ℕ) :
    point (x,w,a) = ((w,a),6) := by
  unfold active Meta.readAt at h
  simp [point,Cost.bind,Cost.mul,Cost.read,Cost.eq,branch,h,ret]

theorem write (h : active w x) (a : Array ℕ) :
    point (x,w,a) = ((w,a.setIfInBounds (rank w x) (2*x)),9) := by
  unfold active Meta.readAt at h
  simp [point,Cost.bind,Cost.mul,Cost.read,Cost.eq,branch,h,edit,Cost.write,rank]

structure Prefix (w : Data) (L k : ℕ) (a : Array ℕ) : Prop where
  size : a.size = L
  set : ∀ i < k, active w i → Cuts.read a (rank w i) = 2*i
  source : ∀ j, Cuts.read a j ≠ 0 → ∃ i < k, active w i ∧ j = rank w i

theorem Prefix.zero (w : Data) (L : ℕ) : Prefix w L 0 (Array.replicate L 0) :=
  ⟨Array.size_replicate,by simp,fun j h => False.elim (h
    (GMP.Reduction.ArrayCode.load_replicate _ _))⟩

theorem Prefix.skip (h : Prefix w L k a) (off : ¬ active w k) : Prefix w L (k+1) a := by
  refine ⟨h.size,?_,?_⟩
  · intro i hi live
    have ne : i ≠ k := fun e => off (e ▸ live)
    exact h.set _ (by omega) live
  intro j pos
  obtain ⟨i,lt,live,e⟩ := h.source _ pos
  exact ⟨i,Nat.lt_succ_of_lt lt,live,e⟩

theorem Prefix.put (valid : Input w n L) (h : Prefix w L k a) (lt : k < w.2.size)
    (on : active w k) :
    Prefix w L (k+1) (a.setIfInBounds (rank w k) (2*k)) := by
  have rk : rank w k < a.size := (valid.bound k lt).trans_eq h.size.symm
  refine ⟨Array.size_setIfInBounds.trans h.size,?_,?_⟩
  · intro i hi live
    by_cases e : i = k
    · subst i
      simp [Cuts.read,rk]
    · have ne : rank w k ≠ rank w i :=
        fun same => e (valid.inj _ (by omega) _ lt same.symm)
      simp only [Cuts.read,Array.getElem?_setIfInBounds,rk,ite_true,ne,ite_false]
      exact h.set i (by omega) live
  intro j pos
  by_cases e : rank w k = j
  · exact ⟨k,Nat.lt_succ_self k,on,e.symm⟩
  simp only [Cuts.read,Array.getElem?_setIfInBounds,rk,ite_true,e,ite_false] at pos
  obtain ⟨i,hi,live,r⟩ := h.source j pos
  exact ⟨i,Nat.lt_succ_of_lt hi,live,r⟩

def run (w : Data) (L k : ℕ) :=
  Cost.loop k (fun i z => point (i,z)) (w,Array.replicate L 0)

theorem Input.run (valid : Input w n L) (le : k ≤ w.2.size) :
    ∃ a c, Inverse.run w L k = ((w,a),c) ∧ Prefix w L k a ∧ c ≤ 11*k+1 := by
  induction k with
  | zero => exact ⟨_,1,rfl,Prefix.zero _ _,le_rfl⟩
  | succ k ih =>
    obtain ⟨a,c,e,h,pay⟩ := ih (Nat.le_of_succ_le le)
    unfold Inverse.run at e ⊢
    rw [loop_succ,e]
    dsimp only
    by_cases on : active w k
    · rw [write on]
      exact ⟨_,_,rfl,h.put valid le on,by omega⟩
    · rw [skip on]
      exact ⟨_,_,rfl,h.skip on,by omega⟩

end GMP.Panels.Cuts.Inverse
