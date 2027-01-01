import FastLDMI.Window.Warm.Begin

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}

/-! # The information retained between two scans -/

def family (m : V → V) (i : V) := (univ : Finset V).filter fun j => m j = i
abbrev Contact (V : Type) := Option (V × Option V)
structure Record (V : Type) where
  cut : ℕ
  hit : Contact V

def reset (V : Type) : Record V := ⟨0,none⟩

structure Interval (D : Data V K) (s : State V K) (g : V → ℕ)
    (h : V) (w : Record V) : Prop where
  end_le : w.cut ≤ s.last
  before : ∀ j ∈ family D.hub h, 0 < s.stamp j → w.cut < s.stamp j
  best : Gold s.rank w.cut (Roster.now s D) (family D.hub h) g w.hit

def Archive (E D : Data V K) (F : Roster V K) (g : V → ℕ) (w : V → Record V) :=
  ∀ h, E.hub h = h → 0 < (w h).cut →
    F.active h ∧ D.c h = 0 ∧ F.before h (w h).cut ∧
      Gold F.rank (w h).cut (F.past D) (family E.hub h) g (w h).hit

/-- A heavy child is given by its new physical name. Marking a retained
root also permits retaining its old interval. -/
structure Compass (C : Clerk V K) (z : Trace V) (E D : Data V K)
    (g : V → ℕ) (keep : V → Bool) : Prop where
  inj : Function.Injective g
  suffix : ∀ j, D.hub j = j → keep j = true →
    Gliding.suffix g (family E.hub (E.hub j)) (family D.hub j)
  anchored : ∀ j, D.hub j = j → keep j = true → z.on (E.hub j) →
    Priority g (family D.hub j) (E.hub j) ((C.plan z E).read (E.hub j))

theorem family_mem {m : V → V} : i ∈ family m h ↔ m i = h := by
  simp [family]

namespace Interval

theorem initial (s : State V K) (D : Data V K) (g : V → ℕ) (h : V) :
    Interval D s g h (reset V) :=
  ⟨Nat.zero_le _,fun _ _ x => x,.miss fun _ _ _ x => x.1.1.not_ge x.1.2⟩

variable {w : Record V}

theorem extend (r : Interval D s g h w) (v : s.Valid M) (k : Persists s t) :
    Interval D t g h w := by
  have e (a : Option V) : Present t.rank w.cut a ↔ Present s.rank w.cut a := by
    constructor
    · intro m
      have y := (k.cutoff v m.1).mp (m.2.trans r.end_le)
      exact ⟨y,by rw [← (k.known y).2]; exact m.2⟩
    intro m
    exact ⟨(k.known m.1).1,by rw [(k.known m.1).2]; exact m.2⟩
  have d (j : V) (a : Option V) (p : Present s.rank w.cut a) :
      Roster.now t D j a = Roster.now s D j a := by
    cases a
    · rfl
    simp only [Roster.now,State.row,k.vector _ p.1]
  have x (j : V) (a : Option V) : Touch t.rank w.cut (Roster.now t D j) a ↔
      Touch s.rank w.cut (Roster.now s D j) a := by
    simp only [Touch,e]
    exact and_congr_right fun y => by rw [d _ _ y]
  refine ⟨r.end_le.trans k.last,?_,?_⟩
  · intro j m p
    by_cases u : 0 < s.stamp j
    · rw [k.stamp _ u]; exact r.before _ m u
    exact lt_of_le_of_lt r.end_le (k.fresh _ p u)
  have old := r.best
  generalize w.hit = b at old ⊢
  cases old with
  | miss a => exact .miss fun i y b z => a _ y b ((x _ _).mp z)
  | hit y l m =>
    refine .hit y ⟨(x _ _).mpr l.contact,?_⟩ fun i y a z => m _ y a ((x _ _).mp z)
    intro j z
    have b := (x _ _).mp z
    rw [(k.known l.contact.1.1).2,(k.known b.1.1).2]
    exact l.early _ b

end Interval

end
end FastLDMI.Gliding
