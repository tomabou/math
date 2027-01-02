import NR53.AlarmEvent
import NR53.StackFold

/-! Extract in order until the earliest strictly positive blocking time, or the supplied limit. At equality consumption continues even for zeros. A return action collects exactly the ties at the stopping time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}

abbrev Record := ℕ × Mem Addr
abbrev Result := ℤ × Banks × Record

def nil : Record := (0,fun _ => (false,0,0))
def push (t : Record) (a : Addr) : Record := (t.1+1,store t.2 t.1 a)
def listed (t : Record) (a : Addr) := ∃ i < t.1, t.2 i = a
def distinct (t : Record) := ∀ i < t.1, ∀ j < t.1, t.2 i = t.2 j → i = j

def test (D : ℤ) (a : Ticket) : Bool :=
  if a.1 then decide (a.2.1 ≤ D) else false
def tighten (D v : ℤ) (g : Bool) : ℤ := if v ≤ 0 then D else if g then v else D
def report (v : ℤ) (x : Addr) (f : Result) : Result :=
  (f.1,f.2.1,if v = f.1 then push f.2.2 x else f.2.2)

def limit (u : Plan) (z : Banks) (D : ℤ) (r : Addr → Bool) :=
  tighten D (winning u z).2.1 (r (point u z))

inductive Walk (u : Plan) (r : Addr → Bool) : Banks → ℤ → Result → ℕ → Prop
  | stop {z : Banks} {D : ℤ} (l : test D (winning u z) = false) : Walk u r z D (D,z,nil) 0
  | take {z : Banks} {D : ℤ} {f : Result} {k : ℕ} (l : test D (winning u z) = true)
      (t : Walk u r (discard u z (point u z)) (limit u z D r) f k) :
      Walk u r z D (report (winning u z).2.1 (point u z) f) (k+1)

theorem test_iff {a : Ticket} :
    test D a = true ↔ a.1 = true ∧ a.2.1 ≤ D := by simp [test]

theorem Both.step (v : Both u P K z) (m : Room u P h) (w : D ≤ 2*(h:ℤ))
    (g : test D (winning u z) = true) :
    registered u P K (point u z) ∧ alarm u P K (point u z) = (winning u z).2.1 :=
  v.real m (due_iff.mpr ⟨(test_iff.mp g).1,(test_iff.mp g).2.trans w⟩)

theorem limit_le (g : test D (winning u z) = true) : limit u z D r₀ ≤ D := by
  have t := (test_iff.mp g).2
  unfold limit tighten
  split_ifs <;> omega

/-! Every sequence of extractions is finite, including runs with no blocking entry. Eliminate exactly one positive key at every continuation. -/
section
variable {f : Result} {a₀ : Record} {L : Keys}

theorem Both.run {K : Keys} {z : Banks} {D : ℤ} (v : Both u P K z) (m : Room u P h) (w : D ≤ 2*(h:ℤ))
    (r : Addr → Bool) : ∃ f k, Walk u r z D f k := by
  cases l : test D (winning u z) with
  | false => exact ⟨_,_,.stop l⟩
  | true =>
    have e := (v.step m w l).1
    have c := v.discard (registered_iff.mp e).1
    obtain ⟨f,k,g⟩ := c.run m ((limit_le (r₀:=r) l).trans w) r
    exact ⟨_,_,.take l g⟩
termination_by (stock u K).card
decreasing_by
  exact Nat.lt_of_succ_le e.drop.le

theorem Walk.account (a : Walk u r₀ z D f k) (v : Both u P K z)
    (m : Room u P h) (w : D ≤ 2*(h:ℤ)) :
    ∃ L, Both u P L f.2.1 ∧ (stock u L).card + k = (stock u K).card := by
  induction a generalizing K with
  | stop => exact ⟨K,v,rfl⟩
  | take l _ ih =>
    have e := (v.step m w l).1
    obtain ⟨L,c,g⟩ := ih (v.discard (registered_iff.mp e).1) ((limit_le l).trans w)
    exact ⟨L,c,(congrArg Nat.succ g).trans e.drop⟩

theorem Walk.bound (a : Walk u r₀ z D f k) (v : Both u P K z)
    (m : Room u P h) (w : D ≤ 2*(h:ℤ)) (s : Sized u) :
    k ≤ capacity u := by
  obtain ⟨L,_,e⟩ := a.account v m w
  exact (Nat.le_add_left k (stock u L).card).trans (e.trans_le (stock_bound s))

end

end NR53.Alarm
