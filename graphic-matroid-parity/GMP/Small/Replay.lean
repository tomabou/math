import GMP.Small.Network

/-! # Executing each binary addition with two reads and one write -/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Registers := Array Bit
abbrev Device := Tape × Registers
abbrev Access := Tape × ℕ → Run Gate

def getForward (q : Tape × ℕ) := Cost.read q.1 q.2 (0,0)

def getBackward (q : Tape × ℕ) :=
  Cost.bind (size q.1) fun n =>
  Cost.bind (add q.2 1) fun i =>
  Cost.bind (sub n i) fun j =>
  Cost.bind (Cost.read q.1 j (0,0)) fun g => ret (g.2,g.1)

def tick (f : Access) (i : ℕ) (d : Device) : Run Device :=
  Cost.bind (f (d.1,i)) fun g =>
  Cost.bind (Cost.read d.2 g.1 0) fun a =>
  Cost.bind (Cost.read d.2 g.2 0) fun b =>
  Cost.bind (fadd b a) fun v =>
  edit d g.2 v

def replay (f : Access) (d : Device) :=
  Cost.bind (size d.1) fun len => loop len (tick f) d

theorem getForward_checked : Expr Bit getForward := by certify_cost
theorem getBackward_checked : Expr Bit getBackward := by certify_cost

variable {w : ℕ} {t : Tape} {f : Access} {a : Registers} {x : Values}

theorem replay_checked (hf : Expr Bit f) : Checked Bit (replay f) := by
  have kernel : Checked Bit (fun z : ℕ × Device => tick f z.1 z.2) := by certify_cost
  have step : Move Bit (fun z : ℕ × ℕ × Device => (z.2.1,z.1,z.2.2)) := by certify_cost
  have work := checkedLoop (n := fun i : ℕ => i) (body := fun i _ => tick f i)
    .arg (.input step (.frame kernel))
  exact .bind (.size (.fst .arg)) (.input .swap (.output work .snd))

def Holds (a : Registers) (w : ℕ) (x : Values) :=
  a.size = w ∧ ∀ i < w, a[i]? = some (x i)

theorem Holds.tick {i : ℕ} {g : Gate} (h : Holds a w x)
    (r : (f (t,i)).1 = g) (u : (f (t,i)).2 ≤ 8) (b : g.1 < w) (c : g.2 < w) :
    let z := Small.tick f i (t,a)
    z.1.1 = t ∧ Holds z.1.2 w (update g x) ∧ z.2 ≤ 16 := by
  simp only [Small.tick,Cost.bind,r,Cost.read,h.2 _ b,h.2 _ c,Option.getD_some,fadd,
    edit,Cost.write]
  refine ⟨trivial,⟨Array.size_setIfInBounds.trans h.1,?_⟩,by omega⟩
  intro j hj
  simp only [Array.getElem?_setIfInBounds,h.1,c,ite_true,h.2 _ hj,update]
  by_cases eq : g.2 = j
  · subst j
    simp
  simp [eq]

theorem Holds.replay (h : Holds a w x) (l : List Gate) (len : l.length = t.size)
    (read : ∀ i (hi : i < l.length), (f (t,i)).1 = l[i] ∧ (f (t,i)).2 ≤ 8)
    (fits : ∀ g ∈ l, g.1 < w ∧ g.2 < w) :
    let z := Small.replay f (t,a)
    z.1.1 = t ∧ Holds z.1.2 w (l.foldl (fun y g => update g y) x) ∧ z.2 ≤ 3+18*t.size := by
  let P (i : ℕ) (d : Device) :=
    d.1 = t ∧ Holds d.2 w ((l.take i).foldl (fun y g => update g y) x)
  have base : P 0 (t,a) := ⟨rfl,h⟩
  have step (i : ℕ) (hi : i < t.size) (d : Device) (old : P i d) :
      P (i+1) (Small.tick f i d).1 ∧ (Small.tick f i d).2 ≤ 16 := by
    obtain ⟨s,y⟩ := d
    obtain ⟨rfl,r⟩ := old
    have v : i < l.length := by omega
    obtain ⟨a,b⟩ := fits _ (List.getElem_mem v)
    obtain ⟨eq,count⟩ := read i v
    obtain ⟨same,ok,bound⟩ := r.tick eq count a b
    exact ⟨⟨same,by simpa only [List.take_add_one,List.getElem?_eq_getElem v,
      Option.toList_some,List.foldl_append,List.foldl_cons,List.foldl_nil] using ok⟩,bound⟩
  obtain ⟨⟨same,ok⟩,bound⟩ := loop_bound P base step
  rw [List.take_of_length_le len.le] at ok
  simp only [Small.replay,Cost.bind,size]
  exact ⟨same,ok,by omega⟩

theorem Holds.forward (h : Holds a w x) (fit : Fits w t) :
    let z := Small.replay getForward (t,a)
    z.1.1 = t ∧ Holds z.1.2 w (Small.forward t x) ∧ z.2 ≤ 3+18*t.size := by
  apply h.replay t.toList (by simp)
  · intro i hi
    simp [getForward,Cost.read,show i < t.size by simpa using hi]
  exact fun g hg => fit g (by simpa using hg)

theorem Holds.reverse (h : Holds a w x) (fit : Fits w t) :
    let z := Small.replay getBackward (t,a)
    z.1.1 = t ∧ Holds z.1.2 w (Small.reverse t x) ∧ z.2 ≤ 3+18*t.size := by
  let l := t.toList.reverse.map Prod.swap
  have eq : Small.reverse t x = l.foldl (fun y g => update g y) x := by
    simp only [Small.reverse,l,List.foldl_map,List.foldl_reverse]
  simp only [eq]
  apply h.replay l (by simp [l])
  · intro i hi
    have hi' : i < t.size := by simpa [l] using hi
    have e : t.size - (i+1) < t.size := by omega
    simp [l,List.getElem_reverse,getBackward,Cost.bind,ret,size,Cost.read,sub,add,e,
      show t.size-1-i = t.size-(i+1) by omega,Prod.swap]
  intro g hg
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
  exact (fit k (by simpa using hk)).symm

end GMP.Small
