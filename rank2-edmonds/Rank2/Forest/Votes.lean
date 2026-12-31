import Rank2.Forest.Frontier

/-! Collecting positive answers gives the two lists of requests
used by a simultaneous batch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Reserve
open Internal Circuit Space
open scoped Classical

variable {m p d w h t k : ℕ} {K I J : Type} [Field K]
    {Y O : Memory m p} {C C₀ : Mid m K} {R R₀ : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A Y}
    {H : Tracks O Y} {a : Archive O} {F : Matrix J (Line m) K}
    {U : Matrix I (Line m) K} {r : Y.nodes → Shelf A m}

def positive [Fintype I] (f : I → Option J) := Finset.univ.filter fun i => (f i).isSome

def receive [Fintype I] (f : I → Option J) (i : ↥(positive f)) :=
  (f i.val).get (Finset.mem_filter.mp i.property).2

theorem received [Fintype I] {f : I → Option J} (i : ↥(positive f)) :
    f i.val = some (receive f i) := (Option.some_get _).symm

theorem declined [Fintype I] {f : I → Option J} {i : I} (hi : i ∉ positive f) :
    f i = none := by
  cases he : f i
  · rfl
  · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [he]⟩)).elim

def vote (Y : Memory m p) (f : Fin m → Option (Entrance m p))
    (l : Y.nodes → Option (Ray m p)) : Ballot Y :=
  ⟨positive f,receive f,positive l,receive l⟩

theorem counted {f : Fin m → Option (Entrance m p)} {l : Y.nodes → Option (Ray m p)}
    (hf : ∀ i, Secondary Y C R v u i (f i))
    (hl : ∀ i, Response Y C R v u k i (l i)) :
    (vote Y f l).Valid k C R v u := by
  have hh (i : ↥(positive l)) : i.val ∈ Ballot.targets Y k ∧
      (receive l i).Valid Y.forest.active (Y.forest.set i.val) C R v u := by
    have hb := hl i.val
    rw [received i] at hb
    exact hb
  refine ⟨?_,?_,fun i hi => (hh ⟨i,hi⟩).1,fun i => (hh i).2,?_⟩
  · intro i
    have he := hf i.val
    rw [received (f := f) i] at he
    exact he
  · intro i hi hn
    have he := hf i
    rw [declined (f := f) hn] at he
    exact he hi
  · intro i hi hn
    have he := hl i.val
    rw [declined (f := l) hn] at he
    exact he i.property hi

variable [Fintype I] [DecidableEq I] [DecidableEq K]
    {z : Bank A (Line m) I} {b : Bank A (Line m) Unit}

def pollOn (H : Tracks O Y) (a : Archive O) (s : Sight A Y)
    (e : I → Line m) (b : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (r : Y.nodes → Shelf A m) (U : Finset Y.nodes) : Select A (Ballot Y) :=
  (starts s a e z).bind fun f =>
  (frontsOn H a s e b z r U).bind fun l => .label (vote Y f l)

def poll (H : Tracks O Y) (a : Archive O) (s : Sight A Y)
    (e : I → Line m) (b : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (r : Y.nodes → Shelf A m) (k : ℕ) : Select A (Ballot Y) :=
  pollOn H a s e b z r (Ballot.targets Y k)

def pollCost (m w d n : ℕ) :=
  m*Archive.secondPrice m w d n + frontCost m w d n

def pollPeak (h t : ℕ) :=
  max (max t (Sight.peak h)) (max (4*t+7) (Sight.peak h))

theorem polled (hr : Reserve H a C₀ R₀ C R v u F U e)
    (hs : s.Ready g x C R v u w h) (hb : Delivers g b x (R*v) d t)
    (hz : Delivers g z x ((C*Y.forest.Q C (R*v)).submatrix id e) d t)
    (hf : Equipped Y g x r (C*Y.forest.Q C (R*v)) e U k d t) :
    Selects g (poll H a s e b z r k) x (fun y => y.Valid k C R v u)
      (pollCost m w d (Fintype.card I)) (pollPeak h t) := by
  unfold poll pollOn pollCost pollPeak
  refine (hr.started hs hz).bind ?_
  intro f hF
  exact (hr.collected hs hb hz hf).map fun l hL => counted hF hL

end Rank2.Forest.Reserve

