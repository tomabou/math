import GMP.Tour.Points
import GMP.Tour.Pieces

/-!
# Prefix lengths along a circuit

A single checked loop records the offset of each current piece at the
address of that piece. The same loop constructs the initial token ranks
by taking every piece to have length one.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

abbrev Cursor := (ℕ × ℕ) × Points

def advance (read : Generator Tile) (_ : ℕ) (s : Cursor) :=
  Cost.bind (read s.1.1) fun t =>
  Cost.bind (Cost.add s.1.2 t.2.1) fun q =>
  Cost.edit ((t.2.2,q),s.2) s.1.1 (t.1,s.1.2)

def scan (read : Generator Tile) (k origin : ℕ) :=
  Cost.bind (alloc k (0,0)) fun a =>
  Cost.bind (loop k (advance read) ((origin,0),a)) fun z => ret z.2

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {read : E → Generator Tile}
    {k origin : E → ℕ}

theorem checkedAdvance (hr : Reads F read) :
    Checked F (fun z : ℕ × E × Cursor => keep z.2.1 (advance (read z.2.1) z.1 z.2.2)) := by
  unfold advance
  apply letKeep
  · exact .input (.pair (.fst (.snd .arg)) (.fst (.fst (.snd (.snd .arg))))) hr
  apply letKeep
  · certify_cost
  have move : Move F (fun z : ((ℕ × E × Cursor) × Tile) × ℕ =>
      ((z.1.1.2.1,z.1.2.2.2,z.2),z.1.1.2.2.2)) := by certify_cost
  exact .output (.update (.pair .index .index) move (by certify_cost) (by certify_cost)) .assoc

theorem checkedScan (hr : Reads F read) (hk : View F k) (ho : View F origin) :
    Checked F (fun z => keep z (scan (read z) (k z) (origin z))) := by
  have body := checkedLoop (body := fun i z => advance (read z) i) hk (checkedAdvance hr)
  have start : Move F (fun z : E × Points => (z.1,(origin z.1,0),z.2)) :=
    .comp (.split (.save (.pair .index .index) (.pair ho (.lit .index 0))) .arg) .assoc
  have sc : Scalar F (ℕ × ℕ) := .pair .index .index
  exact .pipe (.extend sc hk (.lit sc (0,0)))
    (.pipe (.input start body) (.value (.split .arg .snd)))

end Syntax

def Scanned (k : ℕ) (b r : ℕ → ℕ) (p : Points) :=
  p.size = k ∧ ∀ i < k, point p false i = (b i,r i)

variable {k o c : ℕ} {b len step r : ℕ → ℕ} {read : Generator Tile}

structure CircuitData (k o c : ℕ) (b len step r : ℕ → ℕ) (read : Generator Tile) : Prop where
  cycle : Cycle k step
  origin : o < k
  zero : r o = 0
  shift : ∀ i < k, step i ≠ o → r (step i) = r i + len i
  data : ∀ i < k, (read i).1 = (b i,len i,step i)
  cost : ∀ i < k, (read i).2 ≤ c

namespace CircuitData

def Good (k o : ℕ) (b step r : ℕ → ℕ) (t : ℕ) (s : Cursor) :=
  s.2.size = k ∧ s.1.1 = visit step o t ∧
    (t < k → s.1.2 = r (visit step o t)) ∧
    ∀ j < t, let i := visit step o j
             s.2[i]? = some (b i,r i)

theorem tick (d : CircuitData k o c b len step r read) (t : ℕ)
    (ht : t < k) (s : Cursor) (ok : Good k o b step r t s) :
    Good k o b step r (t+1) (advance read t s).1 ∧ (advance read t s).2 ≤ c+4 := by
  obtain ⟨sz,cur,offset,prev⟩ := ok
  have hi := d.cycle.inside d.origin t
  specialize offset ht
  simp only [advance,Cost.bind,Cost.add,Cost.edit,Cost.write,cur,offset,d.data _ hi]
  refine ⟨⟨Array.size_setIfInBounds.trans sz,rfl,?_,?_⟩,by have := d.cost _ hi; omega⟩
  · intro more
    have ne : step (visit step o t) ≠ o := by
      intro eq
      have same := d.cycle.inj d.origin more d.cycle.pos (show
        visit step o (t+1) = visit step o 0 from eq)
      omega
    exact (d.shift _ hi ne).symm
  · intro j hj
    dsimp only
    rw [Array.getElem?_setIfInBounds]
    by_cases eq : visit step o t = visit step o j
    · have same := d.cycle.inj d.origin ht (show j < k by omega) eq
      subst j
      simp [sz,hi]
    simp only [eq,ite_false]
    exact prev j (by
      by_contra bad
      exact eq (by rw [show j = t by omega]))

theorem run (d : CircuitData k o c b len step r read) :
    Scanned k b r (scan read k o).1 ∧ (scan read k o).2 ≤ 4+k*(c+9) := by
  have init : Good k o b step r 0 ((o,0),Array.replicate k (0,0)) :=
    ⟨Array.size_replicate,rfl,fun _ => d.zero.symm,by simp⟩
  obtain ⟨ok,cost⟩ := loop_bound _ init d.tick
  refine ⟨⟨ok.1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := d.cycle.onto d.origin hi
    simp only [scan,Cost.bind,alloc,ret,point,ok.2.2.2 _ ht]
    rfl
  simp only [scan,Cost.bind,alloc,ret]
  rw [show c+9 = c+4+2+3 by omega,Nat.mul_add k (c+4+2)]
  omega

end CircuitData

end GMP.Tour
