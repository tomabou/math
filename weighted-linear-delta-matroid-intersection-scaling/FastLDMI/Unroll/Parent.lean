import FastLDMI.Unroll.Height

/-!
# A tree on the physical branch events

Each proper vertex is indexed by its event. Index k is the common root.
The first enclosing event can be computed without transitive closure.
-/
open Finset LDMI
namespace FastLDMI.Unroll
open Arbor
variable {V K : Type} [DecidableEq V] {k : ℕ}
  {P : Input V K} {D : Finset V} {s : Fin k → Event V K} {a b : Fin k} {i : V}

def names (s : Fin k → Event V K) (t : ℕ) (i : V) :=
  univ.filter fun a : Fin k => t ≤ a.val ∧ i ∈ (s a).scope

def startAt (s : Fin k → Event V K) (t : ℕ) (i : V) : Fin (k+1) :=
  if h : (names s t i).Nonempty then ((names s t i).min' h).castSucc else Fin.last k

def parent (s : Fin k → Event V K) (a : Fin k) :=
  startAt s (a.val+1) (s a).hub

def place (s : Fin k → Event V K) (i : V) := startAt s 0 i

def Below (s : Fin k → Event V K) (a : Fin k) (x : Fin (k+1)) :=
  ∃ b : Fin k, x = b.castSucc ∧ b ≤ a ∧ (s b).hub ∈ (s a).scope

@[simp] theorem mem_names (t : ℕ) :
    a ∈ names s t i ↔ t ≤ a.val ∧ i ∈ (s a).scope := by simp [names]

theorem parent_grows (s : Fin k → Event V K) (a : Fin k) : a.castSucc < parent s a := by
  unfold parent startAt
  split
  next h => exact (mem_names _).mp (min'_mem _ h) |>.1
  exact a.isLt

theorem Below.first {t : ℕ} (x : Below s a (startAt s t i)) :
    ∃ b : Fin k, t ≤ b.val ∧ b ≤ a ∧ i ∈ (s b).scope ∧ (s b).hub ∈ (s a).scope := by
  obtain ⟨b,l,h,u⟩ := x
  unfold startAt at l
  split at l
  next p =>
    have e := Fin.castSucc_injective _ l
    subst b
    obtain ⟨q,z⟩ := (mem_names _).mp (min'_mem _ p)
    exact ⟨_,q,h,z,u⟩
  have e := congrArg Fin.val l
  simp only [Fin.val_last,Fin.val_castSucc] at e
  omega

omit [DecidableEq V] in
@[simp] theorem Below.top (s : Fin k → Event V K) (a : Fin k) :
    ¬ Below s a (Fin.last k) := by
  rintro ⟨b,u,_⟩
  have e := congrArg Fin.val u
  simp only [Fin.val_last,Fin.val_castSucc] at e
  omega

variable [Fintype V] [Field K] (w : Path P D s)
include w

theorem Path.ancestor {a b : Fin k} (l : b ≤ a) (h : (s b).hub ∈ (s a).scope) :
    (s b).scope ⊆ (s a).scope := w.laminar l (w.step b).hub h

theorem Path.startAt_iff (a : Fin k) (i : V) (t : ℕ) :
    Below s a (startAt s t i) ↔ t ≤ a.val ∧ i ∈ (s a).scope := by
  constructor
  · intro h
    obtain ⟨b,q,l,m,u⟩ := h.first
    exact ⟨q.trans l,w.ancestor l u m⟩
  rintro ⟨l,m⟩
  have u : a ∈ names s t i := (mem_names _).mpr ⟨l,m⟩
  have h : (names s t i).Nonempty := ⟨a,u⟩
  rw [startAt,dif_pos h]
  have r := min'_le _ a u
  have q := (mem_names _).mp (min'_mem _ h)
  exact ⟨_,rfl,r,w.laminar r q.2 m (w.step _).hub⟩

theorem Path.place_iff (a : Fin k) (i : V) :
    Below s a (place s i) ↔ i ∈ (s a).scope := by
  rw [place,w.startAt_iff,and_iff_right (Nat.zero_le _)]

theorem Path.parent_iff (a b : Fin k) :
    Below s a (parent s b) ↔ b < a ∧ (s b).hub ∈ (s a).scope :=
  w.startAt_iff a _ _

theorem Path.edge (a b : Fin k) :
    Below s a b.castSucc ↔ b = a ∨ Below s a (parent s b) := by
  rw [w.parent_iff]
  constructor
  · rintro ⟨j,e,l,v⟩
    have t : b = j := Fin.castSucc_injective _ e
    subst j
    rcases l.eq_or_lt with h|h
    · exact Or.inl h
    exact Or.inr ⟨h,v⟩
  rintro (rfl|⟨l,h⟩)
  · exact ⟨_,rfl,le_rfl,(w.step _).hub⟩
  exact ⟨_,rfl,l.le,h⟩

end FastLDMI.Unroll
