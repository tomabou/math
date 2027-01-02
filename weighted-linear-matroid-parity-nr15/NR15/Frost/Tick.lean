import NR15.Frost.Leap

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}

abbrev Pack (F : Type) := Dawn.Pack F × Cache F

def aim (p : Pack F) := (Front.climb p.1.1.1,p.2)

def tick (p : Pack F) : Pack F :=
  (((copy (renewed (aim p)),p.1.1.2),Dawn.reduce p.1.1.1 p.1.2),renew (aim p))

def go (p : Pack F) := Dawn.more p.1

def Sees (p : Dawn.Pack F) (a : Pack F) :=
  Guard p.1.1 a.1.1.1 a.2 ∧ p.1.2 = a.1.1.2 ∧ p.2 = a.1.2

structure Permit (z : Cabinet F) (p : Pack F) (t : ℝ) : Prop where
  validate : Guard z p.1.1.1 p.2
  live : 0 < leftTime z
  valid : Tide.Valid z p.1.1.2
  safe : Tide.Safe (hopBack z).1.1.1.1 p.1.1.2
  proper : Dawn.Justified z
  expense : t = Dawn.fee z p.1.1.2

def Step : Run.Row (Pack F) (Pack F) := fun x y t =>
  y = tick x ∧ ∃ z, Permit z x t

variable {u₀' u₁' : Dawn.Pack F} {p₀ p₁ : Pack F}

theorem Sees.observed (e : Sees u₀' p₀) : Dawn.more u₀' = go p₀ := by
  unfold go Dawn.more leftTime
  rw [e.1.pair.front]

theorem Permit.room (e : Permit z p₀ t₀) :
    (Tide.price z p₀.1.1.2 : ℝ) ≤ t₀ ∧
    (Tide.price (hopBack z) p₀.1.1.2 : ℝ) ≤ t₀ ∧
    (cost (aim p₀):ℝ) ≤ t₀ ∧ ((Repair.printed p₀.1.1.1).1.1:ℝ) ≤ t₀ ∧ 1 ≤ t₀ := by
  rw [e.expense]
  have q : (Repair.printed p₀.1.1.1).1.1 = (Repair.printed z).1.1 := by
    unfold Repair.printed;rw [e.validate.pair.front]
  rw [q]
  have g := Dawn.base z p₀.1.1.2
  exact ⟨Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    Nat.cast_le.mpr (e.validate.invoice _),Nat.cast_le.mpr (by omega),Nat.one_le_cast.mpr (by omega)⟩

theorem Step.ready (e : Step p₀ p₁ t₀) : go p₀ = true ∧ 1 ≤ t₀ := by
  obtain ⟨_,z,k⟩ := e
  have h := k.live
  unfold leftTime at h
  rw [k.validate.pair.front] at h
  exact ⟨decide_eq_true h,k.room.2.2.2.2⟩

theorem Sees.step (e : Sees u₀' p₀) (h : Dawn.Step u₀' u₁' t₀) :
    Step p₀ (tick p₀) t₀ ∧ Sees u₁' (tick p₀) := by
  obtain ⟨rfl,t,g,v,w,z⟩ := h
  have a : Permit u₀'.1.1 p₀ t₀ := by
    refine ⟨e.1,g,?_,?_,z,?_⟩ <;> rw [← e.2.1] <;> assumption
  refine ⟨⟨rfl,_,a⟩,(e.1.next z a.safe a.room.2.1).1,e.2.1,?_⟩
  exact (e.1.pair.reduce u₀'.2).trans (congrArg (Dawn.reduce p₀.1.1.1) e.2.2)


end NR15.Frost
