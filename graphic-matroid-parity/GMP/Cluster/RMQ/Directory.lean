import GMP.Cluster.RMQ.Spec

/-!
# A linear precomputation of the largest admissible block

Entry c is computed from entry ⌊c/2⌋ by a single doubling of the
block size and a single increment of the sparse-table level.
-/

namespace GMP.Cluster.RMQ

open GMP.Cost GMP.Reduction.ArrayCode

def double (stride : ℕ) (l : Rows) (c : ℕ) : Run Interval :=
  branch (Cost.eq c 1) (fun _ => ret (1,0)) fun _ =>
  Cost.bind (Cost.div c 2) fun half =>
  Cost.bind (Cost.read l half (0,0)) fun d =>
  Cost.bind (Cost.mul 2 d.1) fun p =>
  Cost.bind (Cost.add d.2 stride) fun b =>
  ret (p,b)

def enter (stride j : ℕ) (l : Rows) :=
  Cost.bind (Cost.add j 1) fun c =>
  Cost.bind (double stride l c) fun d =>
  Cost.write l c d

def directory (K : ℕ) :=
  Cost.bind (Cost.add K 1) fun stride =>
  Cost.bind (alloc stride (0,0)) fun l =>
  loop K (enter stride) l

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem editRowsKeep {X E : Type} {e : X → E} {t : X → Rows} {i : X → ℕ} {v : X → Interval}
    (a : Move F (fun x => (e x,t x))) (j : View F i) (w : View F v) :
    Checked F (fun x => keep (e x) (Cost.write (t x) (i x) (v x))) :=
  Checked.update (.pair .index .index) a j w

theorem checkedEnter : Checked F (fun z : ℕ × (ℕ × ℕ) × Rows =>
    keep z.2.1 (enter z.2.1.2 z.1 z.2.2)) := by
  unfold enter
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  exact editRowsKeep (.comp .fst (.comp .fst .snd))
    (.snd (.fst .arg)) (.snd .arg)

theorem checkedDirectory : Checked F (fun K => keep K (directory K)) := by
  have init := Checked.extend (F := F) (X := ℕ × ℕ)
    (.pair .index .index) (.snd .arg) (by certify_cost : View F (fun _ => ((0,0) : Interval)))
  have work := checkedLoop (body := fun i z => enter z.2 i) (n := fun z : ℕ × ℕ => z.1)
    (.fst .arg) (checkedEnter (F := F))
  unfold directory
  apply letKeep
  · certify_cost
  exact .output (.pipe init work) (.split .fst .arg)

end Syntax

variable {K c j i : ℕ} {l : Rows} {d : Interval}

theorem Floor.double (h : Floor K (c/2) d) :
    Floor K c (2*d.1,d.2+(K+1)) := by
  have low := h.small
  have high := h.large
  obtain ⟨j,p,b⟩ := h.level
  refine ⟨⟨j+1,?_,?_⟩,by change 2*d.1 ≤ c; omega,by change c < 2*(2*d.1); omega⟩
  · exact (congrArg (2*·) p).trans (pow_succ' _ _).symm
  change d.2+(K+1) = offset K (j+1)
  rw [b,offset,offset,Nat.succ_mul]

def Current (K j : ℕ) (l : Rows) :=
  l.size = K+1 ∧ ∀ c, Valid j c → Floor K c (cell l c)

theorem Current.next (h : Current K j l) :
    Floor K (j+1) (double (K+1) l (j+1)).1 ∧ (double (K+1) l (j+1)).2 ≤ 10 := by
  by_cases eq : j+1 = 1
  · rw [eq]
    simp only [double,branch,Cost.eq,decide_true,ite_true,ret]
    exact ⟨⟨⟨0,rfl,by simp [offset]⟩,le_rfl,by decide⟩,by decide⟩
  have prev := h.2 ((j+1)/2) ⟨by omega,by omega⟩
  simp only [double,branch,Cost.eq,eq,decide_false,Bool.false_eq_true,ite_false,
    Cost.bind,Cost.div,read_eq,Cost.add,Cost.mul,ret]
  exact ⟨prev.double,le_rfl⟩

theorem cell_write (l : Rows) (h : i < l.size) (v : Interval) (j : ℕ) :
    cell (l.setIfInBounds i v) j = if i = j then v else cell l j := by
  simp only [cell,Array.getElem?_setIfInBounds,h,ite_true]
  split <;> rfl

theorem Current.advance (h : Current K j l) (lt : j < K) :
    Current K (j+1) (enter (K+1) j l).1 ∧ (enter (K+1) j l).2 ≤ 14 := by
  obtain ⟨entry,price⟩ := h.next
  have fit : j+1 < l.size := by rw [h.1]; omega
  simp only [enter,Cost.bind,Cost.add,Cost.write]
  refine ⟨⟨Array.size_setIfInBounds.trans h.1,?_⟩,by omega⟩
  intro i hi
  rw [cell_write _ fit]
  rcases hi.2.eq_or_lt with eq|before
  · subst i
    rw [ite_eq_left rfl]
    exact entry
  rw [ite_eq_right before.ne']
  exact h.2 i ⟨hi.1,Nat.le_of_lt_succ before⟩

theorem directory_spec (K : ℕ) :
    Directory K (directory K).1 ∧ (directory K).2 ≤ 8+19*K := by
  have initial : Current K 0 (Array.replicate (K+1) (0,0)) :=
    ⟨Array.size_replicate,fun _ v => (Nat.not_succ_le_zero _ (v.1.trans v.2)).elim⟩
  obtain ⟨final,price⟩ := loop_bound (Current K) initial (fun _ lt _ h => h.advance lt)
  simp only [directory,Cost.bind,Cost.add,alloc]
  exact ⟨final.2,by omega⟩

end GMP.Cluster.RMQ
