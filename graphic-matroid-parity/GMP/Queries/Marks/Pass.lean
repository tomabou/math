import GMP.Queries.Marks.Projection
import GMP.Queries.Marks.Replay

/-!
# Passing representative changes to the next structure

The receiving structure is called once for a head record, twice for
a record from the rest of the layers. The two calls have distinct
addresses even when both values and all their coordinates agree.
-/

namespace GMP.Queries.Marks

open GMP.Cost GMP.Structures.Mutations Keys.Index

variable {A S : Type} {u : Handler (Row A) S} {c M K : ℕ}
  {R : Account (Row A) S}

def headCmd (x : Head A) : Row A := (2*x.1,x.2.2.2)
def leftCmd (x : Pair A) : Row A := (4*x.1+1,x.2.1)
def rightCmd (x : Pair A) : Row A := (4*x.1+3,x.2.2)

def immediate (u : Handler (Row A) S) : Handler (Head A) S :=
  fun z =>
  Cost.bind (Cost.mul 2 z.2.2.1) fun k =>
  u (z.1,z.2.1,k,z.2.2.2.2.2)

def two (u : Handler (Row A) S) (z : ((Command (Row A)) × S) × Command (Row A)) :
    Run S :=
  Cost.bind (frame u (z.1.1,z.1.2,z.2)) fun t => u (t.2,t.1)

def delayed (u : Handler (Row A) S) : Handler (Pair A) S :=
  fun z =>
  Cost.bind (Cost.mul 4 z.2.2.1) fun v =>
  Cost.bind (Cost.add v 1) fun i =>
  Cost.bind (Cost.add v 3) fun j =>
  two u (((z.2.1,j,z.2.2.2.2),z.1),z.2.1,i,z.2.2.2.1)

theorem immediate_checked (a : Scalar Keys.Bit A) (k : Checked Keys.Bit u) :
    Checked Keys.Bit (immediate u) := by certify_cost

theorem delayed_checked (a : Scalar Keys.Bit A) (k : Checked Keys.Bit u) :
    Checked Keys.Bit (delayed u) := by certify_cost

variable {s : Multiset (Head A)} {t : Multiset (Pair A)}

theorem head_cons (x : Head A) : join (x ::ₘ s) t = headCmd x ::ₘ join s t := by
  simp [join,upper,headCmd]

theorem pair_cons (x : Pair A) :
    join s (x ::ₘ t) = leftCmd x ::ₘ rightCmd x ::ₘ join s t := by
  simp [join,lower,leftCmd,rightCmd]
  rw [Multiset.cons_swap]

theorem immediate_spec (h : Funded u (Legal (2*M+4*K)) R c) (l : Legal K t) :
    Funded (immediate u) (Legal M) (fun r x => R r (join x t)) (c+2) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro r x y ⟨b,v⟩ k old a d e
  have z : Toggle (b,headCmd v) (join x t) (join y t) := by
    cases b
    · change x = v ::ₘ y at e
      exact e.symm ▸ head_cons v
    · change y = v ::ₘ x at e
      exact e.symm ▸ head_cons v
  obtain ⟨i,done₁,b₁⟩ := h.change old (join_legal a l) (join_legal d l) z
  refine ⟨i,done₁,?_⟩
  change 1 + (u (r,b,headCmd v)).2 + 1 + i ≤ _
  omega

theorem delayed_spec (h : Funded u (Legal (2*M+4*K)) R c) (l : Legal M s) :
    Funded (delayed u) (Legal K) (fun r x => R r (join s x)) (c+c+7) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro r x y ⟨b,v⟩ k old a d e
  have z : ∃ m, Toggle (b,leftCmd v) (join s x) m ∧
      Toggle (b,rightCmd v) m (join s y) ∧ Legal (2*M+4*K) m := by
    cases b
    · change x = v ::ₘ y at e
      have p : join s x = leftCmd v ::ₘ rightCmd v ::ₘ join s y := by rw [e,pair_cons]
      refine ⟨_,p,rfl,(join_legal l a).shrink ?_⟩
      rw [p]; exact Multiset.le_cons_self _ _
    · change y = v ::ₘ x at e
      have p : join s y = rightCmd v ::ₘ leftCmd v ::ₘ join s x := by
        rw [e,pair_cons,Multiset.cons_swap]
      refine ⟨_,rfl,p,(join_legal l d).shrink ?_⟩
      rw [p]; exact Multiset.le_cons_self _ _
  obtain ⟨m,j,tgl,bounded⟩ := z
  obtain ⟨i,done₁,b₁⟩ := h.change old (join_legal l a) bounded j
  obtain ⟨j,done₂,b₂⟩ := h.change done₁ bounded (join_legal l d) tgl
  refine ⟨j,done₂,?_⟩
  let z := u (r,b,leftCmd v)
  change 1+(1+(1+(z.2+(u (z.1,b,rightCmd v)).2+1)+1)+1)+1+j ≤ _
  have pa : z.2+i ≤ c+k := b₁
  have qa : (u (z.1,b,rightCmd v)).2+j ≤ c+i := b₂
  omega

end GMP.Queries.Marks
