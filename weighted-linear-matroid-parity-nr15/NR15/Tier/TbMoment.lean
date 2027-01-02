import NR15.Tier.TaRoute
/-! The starting record for one arm of the common component.
A source obstruction is terminal for the current pivot. An ordinary
record announces the sole possible nonzero coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR15.Solo
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}
variable {A : ArrayIn F} {s : State F} {r₁ : Arc F} {m : Mode F} {n : ℕ}
variable {V L : Type} [Fintype V] {D' : Family F I V} {R' : Hubs D' L}
  {p' : I → ℤ} {α' : ℤ} {s' : State F}
variable {u₀ t₀ : ℕ}

abbrev Moment (F : Type) := ℕ × Bool × ℤ × F

def contactTime (u : Moment F) := u.1 + u.2.2.1.toNat/2
def scheduled (u : Moment F) := u.2.2.2 ≠ 0 ∧ 0 ≤ u.2.2.1 ∧ u.2.2.1%2 = 0
def signal (u : Moment F) (t : ℕ) := scheduled u ∧ contactTime u = t
def blocked (u : Moment F) (t : ℕ) := u.2.1 = true ∧ signal u t
def payment (u : Moment F) (t : ℕ) :=
  if u.2.1 = false ∧ signal u t then u.2.2.2 else 0
def used (u : Moment F) (t : ℕ) :=
  if u.2.1 = false ∧ scheduled u ∧ contactTime u < t then u.2.2.2 else 0

def credit (u : Moment F) (t : ℕ) := u.2.2.1 + 2*u.1 - 2*t
def current (u : Moment F) (t : ℕ) := u.2.2.2 - used u t

variable {u : Moment F}

theorem begin (a : signal u t₀) : u.1 ≤ t₀ := by
  rw [← a.2]
  exact Nat.le_add_right ..

theorem announcement (a : u.1 ≤ t₀) :
    signal u t₀ ↔ current u t₀ ≠ 0 ∧ credit u t₀ = 0 := by
  unfold signal scheduled current credit used contactTime scheduled
  split
  · next x =>
      simp only [sub_self,ne_eq,not_true_eq_false,false_and]
      exact iff_of_false (fun p => (ne_of_lt x.2.2) p.2) id
  rw [sub_zero]
  constructor
  · rintro ⟨⟨d,l,q⟩,p⟩
    exact ⟨d,by omega⟩
  rintro ⟨d,p⟩
  exact ⟨⟨d,by omega,by omega⟩,by omega⟩

theorem used_initial (u : Moment F) : used u u.1 = 0 := by
  unfold used contactTime
  exact ite_eq_right (fun e => (Nat.le_add_right _ _).not_gt e.2.2)

theorem current_next (t : ℕ) (u : Moment F) :
    current u t = u.2.2.2 - used u t := rfl

theorem pending (m : u.1 ≤ t₀) (p : 0 < d₀)
    (e : current u t₀ ≠ 0 → credit u t₀ ≠ 0 → 2*d₀ ≤ credit u t₀) :
    used u (t₀+d₀) = used u t₀ + payment u t₀ := by
  by_cases q : signal u t₀
  · rw [payment,used,used]
    rcases q with ⟨q,r⟩
    unfold signal
    simp [q,r,p]
  rw [payment,ite_eq_right (fun y => q y.2),add_zero]
  have x : u.2.1 = false ∧ scheduled u ∧ contactTime u < t₀+d₀ ↔
      u.2.1 = false ∧ scheduled u ∧ contactTime u < t₀ := by
    refine ⟨?_,fun y => ⟨y.1,y.2.1,by omega⟩⟩
    rintro ⟨b,y,c⟩
    refine ⟨b,y,?_⟩
    by_contra w
    have l : current u t₀ ≠ 0 := by rw [current,used,ite_eq_right (fun x => w x.2.2),sub_zero];exact y.1
    have r := e l (fun z => q ((announcement m).mpr ⟨l,z⟩))
    unfold credit at r
    unfold contactTime at c
    have := y.2.1
    omega
  rw [used,used,if_congr x rfl rfl]

end NR15.Petal
