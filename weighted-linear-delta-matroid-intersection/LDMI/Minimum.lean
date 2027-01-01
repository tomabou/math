import LDMI.Search

/-! Scalar minimum scans with an explicit empty case. Using thresholds
avoids arbitrary sentinels and separates the scan from the four kinds
of admissible update widths. -/
open Finset
namespace LDMI
variable {V W : Type*} [LinearOrder W] {p q : Option W} {x y : W}
set_option linter.unusedSectionVars false

def lowerOpt (p q : Option W) : Option W :=
  match p,q with
  | none, _ => q
  | some _, none => p
  | some a,some b => if a ≤ b then p else q

def LeSome (p : Option W) (x : W) := ∃ y, p = some y ∧ y ≤ x
@[simp] theorem le_none : ¬ LeSome none x := by simp [LeSome]
@[simp] theorem le_some : LeSome (some y) x ↔ y ≤ x := by simp [LeSome]

@[simp] theorem le_lower : LeSome (lowerOpt p q) x ↔ LeSome p x ∨ LeSome q x := by
  cases p <;> cases q <;> simp [lowerOpt]
  split <;> simp <;> grind

@[simp] theorem le_guard {p : Prop} [Decidable p] :
    LeSome (if p then some y else none) x ↔ p ∧ y ≤ x := by
  by_cases e : p <;> simp [e]

def Sweep.minimum (w : Sweep V) (cost : V → Option W) :=
  w.seq.foldl (fun a i => lowerOpt a (cost i)) none

theorem Sweep.le_fold (l : List V) (cost : V → Option W) (p : Option W) (x : W) :
    LeSome (l.foldl (fun a i => lowerOpt a (cost i)) p) x ↔
    LeSome p x ∨ ∃ i ∈ l, LeSome (cost i) x := by
  induction l generalizing p with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons,ih,le_lower]
    simp only [List.mem_cons]
    grind

@[simp] theorem Sweep.le_minimum (w : Sweep V) (cost : V → Option W) (x : W) :
    LeSome (w.minimum cost) x ↔ ∃ i, LeSome (cost i) x := by
  simp [Sweep.minimum,Sweep.le_fold,w.all]

variable {K : Type*} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
  [Field W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {z : Site V} {w : Sweep V} {δ : W}

def parentLimit (z : Site V) (d : Dual V W) :=
  match z with
  | .all => none
  | .inner h => some (d.q h)

def pairLimit (f : Frame V) (r : State V K W) (z : Site V) (t : Wood V)
    (i j : V) : Option W :=
  lowerOpt
    (if i ∈ t.active ∧ j ∈ z.room r f ∧ ¬t.visited r.d j ∧ r.A i j ≠ 0 then
      some (r.d.slack i j) else none)
    (if i ∈ t.active ∧ j ∈ t.active ∧ t.own i ≠ t.own j ∧ r.A i j ≠ 0 then
      some (r.d.slack i j / 2) else none)

def Sweep.width (w : Sweep V) (f : Frame V) (z : Site V) (r : State V K W) (t : Wood V) :=
  lowerOpt (parentLimit z r.d) (w.minimum fun i =>
    lowerOpt (if i ∈ t.rev then some (r.d.q i) else none)
      (w.minimum fun j => pairLimit f r z t i j))

theorem Sweep.le_width (w : Sweep V) (I : Problem V K W) (z : Site V)
    (r : State V K W) (t : Wood V) (x : W) :
    LeSome (w.width I.f z r t) x ↔ ∃ y, Limit I r z t y ∧ y ≤ x := by
  simp only [width,le_lower,le_minimum,le_guard,pairLimit]
  constructor
  · rintro (p|⟨i,⟨m,q⟩|⟨j,⟨⟨a,b,c,e⟩,l⟩|⟨⟨a,b,c,e⟩,l⟩⟩⟩)
    · cases z with
      | all => exact False.elim (le_none p)
      | inner h => exact ⟨_,.inner rfl,le_some.mp p⟩
    · exact ⟨_,.reverse m,q⟩
    · exact ⟨_,.one a b c e,l⟩
    · exact ⟨_,.two a b c e,l⟩
  rintro ⟨y,m,l⟩
  cases m with
  | inner e => subst z; exact Or.inl (le_some.mpr l)
  | reverse m => exact Or.inr ⟨_,Or.inl ⟨m,l⟩⟩
  | one a b c e => exact Or.inr ⟨_,Or.inr ⟨_,Or.inl ⟨⟨a,b,c,e⟩,l⟩⟩⟩
  | two a b c e => exact Or.inr ⟨_,Or.inr ⟨_,Or.inr ⟨⟨a,b,c,e⟩,l⟩⟩⟩

theorem Sweep.none_width (e : w.width I.f z r t = none) : ∀ δ, ¬Limit I r z t δ := by
  intro δ h
  have p := (w.le_width I z r t δ).mpr ⟨_,h,le_rfl⟩
  rw [e] at p; exact le_none p

theorem Halt.step (f : Halt I r z t) (e : w.width I.f z r t = some δ) :
    Width I r z t δ ∧ Limit I r z t δ := by
  have eq : ∀ x, δ ≤ x ↔ ∃ y, Limit I r z t y ∧ y ≤ x := by
    intro x; rw [← w.le_width,e,le_some]
  have bound : ∀ y, Limit I r z t y → δ ≤ y :=
    fun y h => (eq y).mpr ⟨y,h,le_rfl⟩
  obtain ⟨y,m,l⟩ := (eq δ).mp le_rfl
  have h : Limit I r z t δ := le_antisymm l (bound y m) ▸ m
  exact ⟨⟨f.positive_width h,bound⟩,h⟩

end LDMI
