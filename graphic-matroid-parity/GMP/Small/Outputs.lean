import GMP.Small.Scan

/-!
# One final climb per vertex

Materialize the color array. Simultaneously issue the gates writing
the potential slots, reusing the same traversal for both purposes.
-/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy

abbrev Printed := ((ℕ × ℕ) × Array ℕ) × Array ℕ × Tape

def output (j : ℕ) (q : Printed) : Run Printed :=
  Cost.bind (add q.1.1.2 q.1.1.1) fun k =>
  Cost.bind (add k j) fun b =>
  Cost.bind (frame emit (q.2.1,((q.1.1.1,q.1.1.2,b),q.1.2),j,q.2.2)) fun z =>
  Cost.bind (frame appendCell ((z.2.1.1,z.2.1.2,z.2.2.2),z.1,z.2.2.1)) fun y =>
  ret ((((y.1.1.1,y.1.1.2.1),y.1.2.1),y.2,y.1.2.2))

def printAll (s : Printed) := loop s.1.1.1 output s

theorem print_checked : Checked Bit printAll := by
  certify_cost [emit_checked,Checked.appendCell (F := Bit) (.scalar .index)]

variable {n e : ℕ} {g : Graph n e} {q : Buffers} {c : Color n}
  {S : Finset (Fin e)} {v : Fin n} {u : Printed}

def Emitted (g : Graph n e) (c : Color n) (S : Finset (Fin e))
    (d : Cells) (t : Tape) (k : ℕ) :=
  ∀ z, ∃ p : Fin n → Bit,
    Links d e p (forward t (inject 0 z)) ∧ Pinned c p ∧ Correct g S z p ∧
    ∀ v : Fin n, outputs t z v = if v.val < k then p v else 0

structure Sent (g : Graph n e) (q : Buffers) (c : Color n) (S : Finset (Fin e))
    (k : ℕ) (s : Printed) : Prop where
  header : s.1 = ((n,e),q.1.1)
  colors_size : s.2.1.size = k
  colors : ∀ v : Fin n, v.val < k → s.2.1[v.val]? = some (c v).val
  fits : Fits (capacity n e) s.2.2
  len : s.2.2.size ≤ q.2.2.size + k*Time.width n
  all : Emitted g c S q.1 s.2.2 k

def outPos (e : ℕ) (v : Fin n) := e+n+v.val

theorem outAway (e : ℕ) (v : Fin n) : Away n e (outPos e v) := by
  unfold Away outPos capacity
  exact ⟨by omega,fun _ => by omega⟩

theorem Emitted.step {d : Cells} {t u : Tape} (h : Emitted g c S d t v.val)
    (ad : Adds d c e (outPos e v) v t u) :
    Emitted g c S d u (v.val+1) := by
  intro z
  obtain ⟨p,l,r,ok,out⟩ := h z
  refine ⟨p,ad.links (outAway e v) r l,r,ok,?_⟩
  intro j
  unfold outputs at out ⊢
  rw [ad p _ r l,out]
  by_cases eq : v = j
  · subst j
    simp [outPos]
  have ne : v.val ≠ j.val := mt Fin.ext eq
  simp only [outPos,Nat.add_right_inj,ite_eq_right ne,add_zero,
    show j.val < v.val+1 ↔ j.val < v.val by omega]

theorem Sent.step (r : Sent g q c S v.val u) (h : Valid c q.1) :
    Sent g q c S (v.val+1) (output v.val u).1 ∧ (output v.val u).2 ≤ 20*Time.width n+10 := by
  obtain ⟨a,b,cost,len,fit,ad⟩ := emit_spec h (outAway e v) r.fits v
  have ok := r.all.step ad
  simp only [route,outPos] at a b cost len fit ok
  simp only [output,r.header,Cost.bind,frame,appendCell,add,ret,a,b]
  refine ⟨⟨rfl,by rw [Array.size_push,r.colors_size],?_,fit,?_,ok⟩,by omega⟩
  · intro j hj
    rw [Array.getElem?_push,r.colors_size]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with s|s
    · rw [ite_eq_right s.ne,r.colors _ s]
    rw [ite_eq_left s,show j = v from Fin.ext s]
  dsimp only
  rw [Nat.succ_mul]
  have := r.len
  omega

def initial (n e : ℕ) (q : Buffers) : Printed := (((n,e),q.1.1),#[],q.2.2)

theorem Ready.print (r : Ready g e q c S) :
    let z := printAll (initial n e q)
    Sent g q c S n z.1 ∧ z.2 ≤ 1+n*(20*Time.width n+12) := by
  have first : Sent g q c S 0 (initial n e q) := by
    refine ⟨rfl,rfl,by simp,r.fit,by simp [initial],?_⟩
    intro z
    obtain ⟨p,a⟩ := r.all z
    exact ⟨p,a.offsets,a.pinned,a.edge,fun v => by simp [initial,outputs,a.clear]⟩
  have progress (i) (hi : i < n) (u : Printed) (old : Sent g q c S i u) :=
    old.step (v := ⟨i,hi⟩) r.valid
  obtain ⟨ok,cost⟩ := loop_bound (Sent g q c S) first progress
  rw [show 20*Time.width n+10+2 = 20*Time.width n + 12 by omega] at cost
  exact ⟨ok,cost⟩

end GMP.Small
