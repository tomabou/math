import FastLDMI.HI.Initial

/-!
# Bank allocation and bounds on the labels
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {z : Schedule T I R} {a b : Finset R} {j : R}

def Prefix (z : Schedule T I R) (a : Finset R) := ∀ j, j ∈ a ↔ z.time j < a.card

def Allocation (z : Schedule T I R) (a b : Finset R) :=
  b = a ∨ ∃ j, z.time j = a.card ∧ b = insert j a

def Schedule.take (z : Schedule T I R) (a : Finset R) : Option R :=
  z.reserve.indices[a.card]?

omit [DecidableEq T] [DecidableEq I] in
theorem Prefix.more [Fintype R] (pre : Prefix z a) (size : a.card < Fintype.card R) :
    ∃ j ∉ a, z.take a = some j ∧ z.time j = a.card := by
  have m : a.card < z.reserve.indices.length := by rw [← z.reserve.length_eq] at size; exact size
  have hit : z.time z.reserve.indices[a.card] = a.card :=
    z.reserve.nodup.idxOf_getElem _ m
  exact ⟨_,fun no => (pre _ |>.mp no).ne hit,List.getElem?_eq_getElem m,hit⟩

omit [DecidableEq T] [DecidableEq I] in
theorem Prefix.extend (pre : Prefix z a) (ext : Allocation z a b) : Prefix z b := by
  rcases ext with rfl|⟨j,hit,rfl⟩
  · exact pre
  have new : j ∉ a := fun h => (pre _ |>.mp h).ne hit
  intro i
  rw [mem_insert,pre i,card_insert_of_notMem new,← (orderOf_inj z.reserve).eq_iff]
  change z.time i = z.time j ∨ _ ↔ _
  omega

omit [DecidableEq T] [DecidableEq I] in
theorem Prefix.later {B C : Board T I R K}
    (pre : Prefix z B.used) : Later B C z.time := by
  intro i hi j _ n
  exact ((pre i).mp hi).trans_le (le_of_not_gt (mt (pre j).mpr n))

variable [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ} {u : V T I R}

def Positive (B : Board T I R K) :=
  ∀ i ∈ B.seen, 0 < B.level (fst i) ∧ 0 < B.level (snd i)

theorem Forest.bounded (f : Forest B d) (m : u ∈ B.assigned) : B.level u ≤ d := by
  by_contra! bad
  obtain ⟨_,_,_,_,p⟩ := f.high _ m (by omega)
  omega

variable [Fintype I] [Fintype R] {H : Finset (V T I R)} {e x : V T I R}

theorem Event.positive (s : Event B d C H e x) (h : Canopy B d) (p : Positive B) :
    Positive C := by
  intro i m
  by_cases n : i ∈ B.seen
  · obtain ⟨left,right⟩ := h.real_live n
    rw [s.advance.level _ left,s.advance.level _ right]
    exact p i n
  cases s with
  | merge | tie => exact False.elim (n m)
  | @discover k c g u j v f =>
    obtain rfl := (mem_insert.mp m).resolve_right n
    have sides : fst i ∈ ({g,u} : Finset (V T I R)) ∧ snd i ∈ ({g,u} : Finset (V T I R)) := by
      rcases v.side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    rw [v.double_step sides.1,v.double_step sides.2]
    exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩

end FastLDMI.HI
