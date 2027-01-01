import FastLDMI.Blocking.BandRun

/-! Copy a rectangular block, or the square centre. No zero or
symmetry tests are needed during any of the copies. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset MM Emit

variable {K : Type} [Field K] {N n m k d : ℕ}
    {G : Records (Fin N) K} {S : Finset (Fin N)}
    {s : Shape n} {a : s.Tape (Fin N)} {w : Web K s} {f : Fin m → Fin N}
variable {u : Data K N} {b : Fin n → Fin N}

def readPair (u : Data K N) (b : Fin n → Fin N) (f : Fin m → Fin N)
    (hi : Bool) (i : Fin n) (j : Fin m) : Result K :=
  let x := b i
  let y := f j
  if hi then ⟨u.A x (u.mate y),1+1+1+1+1+1+2⟩
  else ⟨u.A x y,1+1+1+1+2⟩

def copyBlock (u : Data K N) (b : Fin n → Fin N) (f : Fin m → Fin N)
    (hi : Bool) :=
  tabulate (.given n) fun i => tabulate (.given m) (readPair u b f hi i)

omit [Field K] in
theorem copyBlock_spec (u : Data K N) (b : Fin n → Fin N) (f : Fin m → Fin N)
    (hi : Bool) :
    (copyBlock u b f hi).value =
      (fun i j => u.A (b i) (if hi then u.mate (f j) else f j)) ∧
    (copyBlock u b f hi).cost ≤ 11*(n+1)*(m+1) := by
  have h (i : Fin n) (j : Fin m) : (readPair u b f hi i j).cost ≤ 8 := by
    cases hi <;> exact of_decide_eq_true rfl
  have r (i : Fin n) := tabulate_spec (.given m) (readPair u b f hi i) (h i)
  obtain ⟨v,c⟩ := tabulate_spec (.given n)
    (fun i => tabulate (.given m) (readPair u b f hi i)) (fun i => (r i).2)
  simp only [copyBlock,v,fun i => (r i).1]
  refine ⟨?_,c.trans (by unfold loopCost; nlinarith)⟩
  cases hi <;> rfl

theorem high_spec (h : Exact G S u) (b : Fin n → Fin N) (f : Fin m → Fin N) :
    (copyBlock u b f true).value = tile G b f ∧
    (copyBlock u b f true).cost ≤ 11*(n+1)*(m+1) := by
  obtain ⟨v,c⟩ := copyBlock_spec u b f true
  rw [h.mat,h.mate] at v
  exact ⟨v,c⟩

theorem centre_spec (h : Exact G S u) (b : Fin n → Fin N) :
    (copyBlock u b b false).value = middle G b ∧
    (copyBlock u b b false).cost ≤ 11*(n+1)*(n+1) := by
  obtain ⟨v,c⟩ := copyBlock_spec u b b false
  rw [h.mat] at v
  exact ⟨v,c⟩

structure Script (K : Type) (N : ℕ) where
  n : ℕ
  shape : Shape n
  tape : shape.Tape (Fin N)
  web : Web K shape

def Script.OK (G : Records (Fin N) K) (S : Finset (Fin N)) (d k : ℕ) (y : Script K N) :=
  ∃ P, Laid G S d k y.tape y.web P

variable {y : Script K N}

theorem Script.OK.size (v : y.OK G S d k) : y.shape.size ≤ N+(k+1) := by
  obtain ⟨P,q⟩ := v
  rw [q.info.size]
  simpa using Nat.add_le_add_right (card_le_univ (region G S k)) (k+1)

theorem Script.OK.width (v : y.OK G S d k) : y.n ≤ N := by
  obtain ⟨P,q⟩ := v
  rw [← q.info.cap.count]
  simpa using card_le_univ (band G S k)

def firstBand (K : Type) (p : Page N) :=
  let r := tabulate (.given p.1) (fun _ => (⟨true,1⟩ : Result Bool))
  (⟨⟨p.1,.base p.1,p.2,r.value⟩,2+1+r.cost+2+4⟩ : Result (Script K N))

theorem firstBand_spec (p : Page N) (h : Names p.2 (band G S 0)) (g : Frame G S d) :
    let r := firstBand K p
    r.value.OK G S d 0 ∧ r.cost ≤ 12+4*p.1 ∧ r.value.shape.size = p.1+1 := by
  obtain ⟨v,c⟩ := tabulate_spec (T:=1) (.given p.1) (fun _ => (⟨true,1⟩ : Result Bool))
    (fun _ => le_rfl)
  simp only [firstBand,v]
  refine ⟨⟨_,Laid.base g h⟩,?_,rfl⟩
  unfold loopCost at c
  omega

def addBand (u : Data K N) (y : Script K N) (p : Page N) :=
  let b := y.shape.lastKey y.tape
  let t := copyBlock u b p.2 true
  (⟨⟨p.1,y.shape.step p.1,(y.tape,p.2),(y.web,t.value)⟩,2+2+1+4+t.cost+3+3+2+2+4⟩ :
    Result (Script K N))

theorem addBand_spec (p : Page N) (v : y.OK G S d k) (e : Exact G S u)
    (h : Names p.2 (band G S (k+1))) (l : k < d) :
    let r := addBand u y p
    r.value.OK G S d (k+1) ∧ r.cost ≤ 23+11*(N+1)*(p.1+1) ∧
      r.value.shape.size = y.shape.size+(p.1+1) := by
  obtain ⟨q,c⟩ := high_spec e (y.shape.lastKey y.tape) p.2
  have w := v.width
  obtain ⟨P,a⟩ := v
  simp only [addBand,q]
  refine ⟨⟨_,a.step l h⟩,?_,rfl⟩
  nlinarith

end FastLDMI.Blocking.Root
