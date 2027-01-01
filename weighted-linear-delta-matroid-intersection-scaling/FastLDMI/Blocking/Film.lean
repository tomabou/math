import FastLDMI.Blocking.RootTiles

/-! Charged construction of the full rectangular tower. Its size is at
most the number of addresses plus the number of grades visited. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset MM Emit

variable {K : Type} [Field K] {N n m k d : ℕ}
    {G : Records (Fin N) K} {S : Finset (Fin N)}
    {s : Shape n} {a : s.Tape (Fin N)} {w : Web K s} {f : Fin m → Fin N}
variable {u : Data K N} {b : Fin n → Fin N}

def roll (u : Data K N) : ℕ → Result (Script K N)
  | 0 =>
    let p := page u 0
    let y := firstBand K p.value
    ⟨y.value,1+1+2+p.cost+1+y.cost⟩
  | k+1 =>
    let t := roll u k
    let p := page u (k+1)
    let y := addBand u t.value p.value
    ⟨y.value,1+2+t.cost+2+p.cost+3+y.cost⟩

theorem roll_spec (h : Exact G S u) (g : Frame G S d) (k : ℕ) (l : k ≤ d) :
    let v := roll u k
    v.value.OK G S d k ∧ v.cost ≤ 100*(N+1)*v.value.shape.size := by
  induction k with
  | zero =>
    obtain ⟨a,c⟩ := page_spec h 0
    obtain ⟨q,t,r⟩ := firstBand_spec _ a g
    rw [roll]
    exact ⟨q,by rw [r]; nlinarith⟩
  | succ k ih =>
    obtain ⟨t,j⟩ := ih (by omega)
    obtain ⟨a,c⟩ := page_spec h (k+1)
    obtain ⟨q,y,r⟩ := addBand_spec _ t h a l
    rw [roll]
    exact ⟨q,by rw [r]; nlinarith⟩

structure Film (K : Type) (N : ℕ) where
  n : ℕ
  shape : Shape n
  tape : shape.Tape (Fin N)
  board : Board K shape

structure Film.OK (G : Records (Fin N) K) (S : Finset (Fin N)) (d : ℕ)
    (v : Film K N) : Prop where
  shown : Displayed G S d v.tape v.board
  bound : v.shape.size ≤ N+(d+1)

def recordBoard (u : Data K N) (y : Script K N) :=
  let b := y.shape.lastKey y.tape
  let t := copyBlock u b b false
  (⟨⟨y.n,y.shape,y.tape,y.web,t.value⟩,2+2+1+4+t.cost+4+2+4⟩ : Result (Film K N))

theorem record_spec (h : Exact G S u) {y : Script K N} (r : y.OK G S d d) :
    (recordBoard u y).value.OK G S d ∧
    (recordBoard u y).cost ≤ 19+11*(N+1)*(N+1) := by
  obtain ⟨v,c⟩ := centre_spec h (y.shape.lastKey y.tape)
  have w := r.width
  have q := r.size
  obtain ⟨P,t⟩ := r
  simp only [recordBoard,v]
  exact ⟨⟨t.finish,q⟩,by nlinarith⟩

def film (u : Data K N) (d : ℕ) :=
  let y := roll u d
  let z := recordBoard u y.value
  (⟨z.value,2+y.cost+2+z.cost⟩ : Result (Film K N))

theorem film_spec (h : Exact G S u) (g : Frame G S d) :
    (film u d).value.OK G S d ∧ (film u d).cost ≤ 140*(N+1)*(N+(d+1)) := by
  obtain ⟨v,c⟩ := roll_spec h g d le_rfl
  obtain ⟨b,z⟩ := record_spec h v
  have := v.size
  exact ⟨b,by simp only [film]; nlinarith⟩

end FastLDMI.Blocking.Root
