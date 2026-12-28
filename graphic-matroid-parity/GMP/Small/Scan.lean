import GMP.Small.Accept

/-! # Scanning all labeled edges in increasing order -/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy

abbrev Context := (ℕ × ℕ) × Edges
abbrev Scan := Context × Buffers

def start (n : ℕ) : Run Buffers :=
  Cost.bind (Greedy.start n) fun d =>
  Cost.bind (newArray (Y := Bool) ()) fun mask =>
  Cost.bind (newArray (Y := Gate) ()) fun tape =>
  ret (d,mask,tape)

def step (i : ℕ) (s : Scan) : Run Scan :=
  Cost.bind (Cost.read s.1.2 i (0,0)) fun g =>
  frame offer (s.1,((s.1.1.1,s.1.1.2,i),g),s.2)

def scan (s : Scan) := loop s.1.1.2 step s

def build (q : ℕ × Edges) :=
  Cost.bind (size q.2) fun e =>
  Cost.bind (start q.1) fun d => scan (((q.1,e),q.2),d)

theorem start_checked : Checked Bit start := by
  have d : Checked Bit Greedy.start :=
    .output (checkedStart (n := fun i : ℕ => i) .arg) .snd
  have su : Scalar Bit Unit := .unit
  change Checked Bit start
  certify_cost [Checked.newArray (F := Bit) (.scalar .bit),
    Checked.newArray (F := Bit) (.scalar (.pair .index .index))]

theorem scan_checked : Checked Bit scan := by certify_cost [offer_checked]

theorem build_checked : Checked Bit build := by certify_cost [start_checked,scan_checked]

variable {n e : ℕ} {g : Graph n e} {a : Edges}

theorem start_spec (g : Graph n e) :
    Ready g 0 (start n).1 id ∅ ∧ (start n).2 ≤ 15+10*n := by
  obtain ⟨valid,cost⟩ := Greedy.start_spec n
  simp only [start,Cost.bind,newArray,ret]
  refine ⟨⟨valid,rfl,by simp,by simp,by simp,fun _ _ _ => rfl,?_,by simp,?_⟩,by omega⟩
  · simp [Fits]
  intro z
  refine ⟨fun _ => 0,fun _ => rfl,by simp [Correct],?_,?_,?_⟩
  · intro v _ _
    exact (inject_zero 0 z _ (.inr (by omega))).trans (add_zero 0).symm
  · intro i _
    change inject 0 z i.val = _
    simpa using inject_at 0 z i
  intro v
  exact inject_zero 0 z _ (.inr (by omega))

theorem build_spec (h : EdgesOf g a) :
    let z := build (n,a)
    z.1.1 = ((n,e),a) ∧ (∃ c S, Ready g e z.1.2 c S) ∧
      z.2 ≤ 19+10*n+e*(54*Time.width n+45) := by
  let P (i : ℕ) (x : Scan) := x.1 = ((n,e),a) ∧ ∃ c S, Ready g i x.2 c S
  obtain ⟨base,tm⟩ := start_spec g
  have init : P 0 (((n,e),a),(start n).1) := ⟨rfl,_,_,base⟩
  have progress (j) (hj : j < e) (x : Scan) (old : P j x) :
      P (j+1) (step j x).1 ∧ (step j x).2 ≤ 54*Time.width n+43 := by
    obtain ⟨same,c,S,r⟩ := old
    let i : Fin e := ⟨j,hj⟩
    obtain ⟨ok,cost⟩ := r.offer (i := i)
    have eq : Cost.read a j (0,0) = (edgeIndex (g i),1) :=
      Prod.ext (by simp only [Cost.read,show a[j]? = _ from h.2 i]; rfl) rfl
    simp only [step,same,Cost.bind,eq,frame]
    have b : ((n,e,j),edgeIndex (g i)) = trial g i := rfl
    rw [b]
    exact ⟨⟨rfl,ok⟩,by omega⟩
  obtain ⟨⟨same,ok⟩,time⟩ := loop_bound P init progress
  simp only [build,Cost.bind,size,h.1,scan]
  rw [show 54*Time.width n+43+2 = 54*Time.width n+45 by omega] at time
  exact ⟨same,ok,by omega⟩

end GMP.Small
