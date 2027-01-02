import NR15.Tier.Principal
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
The paired-column encoding of O1.  Rows are e, d, and one extra row.
When the trial is white, the extra row forces the trial pair. When
it is black, that row is the trial coordinate itself.  The ambient
white coordinates include one spare index used only by a white trial.
-/
set_option autoImplicit false
namespace NR15.Tier.Ordinary
open Sum Set
variable {B W Y : Type}

abbrev Rows (B : Type) := (B ⊕ B) ⊕ Unit
abbrev Axes (B W : Type) := Rows B ⊕ Option W
abbrev Sel (U : Set B) (q : Prop) (Y : Type) :=
  ((↥U × Bool) ⊕ ({_u : Unit // q} × Bool) ⊕ Y)

def eRow (b : B) : Rows B := inl (inl b)
def dRow (b : B) : Rows B := inl (inr b)
def extra (B : Type) : Rows B := inr ()

def entry (w : Bool) : Axes B W := if w then inr none else inl (extra B)

def raw : B ⊕ W → Axes B W
  | inl b => inl (dRow b)
  | inr i => inr (some i)

def real : B ⊕ W → Axes B W
  | inl b => inl (eRow b)
  | inr i => inr (some i)

def original (w : Bool) : Option (B ⊕ W) → Axes B W
  | none => entry w
  | some a => real a

def label (w : Bool) (leg : Y → B ⊕ W) := original w ∘ Option.map leg

def tag (U : Set B) (q : Prop) (leg : Y → B ⊕ W) : Sel U q Y → Axes B W
  | inl (i,false) => inl (eRow i.val)
  | inl (i,true) => inl (dRow i.val)
  | inr (inl (_,false)) => inl (extra B)
  | inr (inl (_,true)) => inr none
  | inr (inr y) => raw (leg y)

theorem row_count [Fintype B] : Fintype.card (Rows B) = 2 * Fintype.card B + 1 := by
  simp [Rows, two_mul]

theorem original_inj (w : Bool) : Function.Injective (original (B := B) (W := W) w) := by
  rintro (_ | (b|j)) (_ | (c|k)) h <;> cases w <;>
    simp [original, entry, real, eRow, extra] at h ⊢ <;> assumption

theorem label_inj (w : Bool) {leg : Y → B ⊕ W} (inj : Function.Injective leg) :
    Function.Injective (label w leg) :=
  (original_inj w).comp (Option.map_injective inj)

theorem raw_inj : Function.Injective (raw (B := B) (W := W)) := by
  rintro (b|j) (c|k) h <;> simp [raw, dRow] at h ⊢ <;> assumption

variable {U : Set B} {q : Prop} {leg : Y → B ⊕ W} {w : Bool}

theorem d_used (b : B) :
    inl (dRow b) ∈ range (tag U q leg) ↔ b ∈ U ∨ inl b ∈ range leg := by
  constructor
  · rintro (⟨⟨⟨i,hi⟩,c⟩|⟨u,d⟩|y, h⟩)
    · cases c <;> simp [tag, dRow, eRow] at h
      exact Or.inl (h ▸ hi)
    · cases d <;> simp [tag, dRow, extra] at h
    · exact Or.inr ⟨y, raw_inj h⟩
  · rintro (h|⟨y,hy⟩)
    · exact ⟨inl (⟨b,h⟩,true), rfl⟩
    · exact ⟨inr (inr y), congrArg raw hy⟩

theorem e_used (b : B) : inl (eRow b) ∈ range (tag U q leg) ↔ b ∈ U := by
  constructor
  · rintro (⟨⟨⟨i,hi⟩,c⟩|⟨u,d⟩|y, h⟩)
    · cases c <;> simp [tag, dRow, eRow] at h
      exact h ▸ hi
    · cases d <;> simp [tag, eRow, extra] at h
    · cases t : leg y <;> simp [tag, t, raw, dRow, eRow] at h
  · exact fun h => ⟨inl (⟨b,h⟩,false), rfl⟩

theorem star_used : inl (extra B) ∈ range (tag U q leg) ↔ q := by
  constructor
  · rintro (⟨⟨i,c⟩|⟨u,d⟩|y, h⟩)
    · cases c <;> simp [tag, dRow, eRow, extra] at h
    · exact u.property
    · cases t : leg y <;> simp [tag, t, raw, dRow, extra] at h
  · exact fun h => ⟨inr (inl (⟨(),h⟩,false)), rfl⟩

theorem trial_used : inr none ∈ range (tag U q leg) ↔ q := by
  constructor
  · rintro (⟨⟨i,c⟩|⟨u,d⟩|y, h⟩)
    · cases c <;> simp [tag] at h
    · exact u.property
    · cases t : leg y <;> simp [tag, t, raw] at h
  · exact fun h => ⟨inr (inl (⟨(),h⟩,true)), rfl⟩

theorem white_used (i : W) :
    inr (some i) ∈ range (tag U q leg) ↔ inr i ∈ range leg := by
  constructor
  · rintro (⟨⟨b,c⟩|⟨u,d⟩|y, h⟩)
    · cases c <;> simp [tag] at h
    · cases d <;> simp [tag] at h
    · exact ⟨y, raw_inj h⟩
  · rintro ⟨y,hy⟩
    exact ⟨inr (inr y), congrArg raw hy⟩

theorem tag_inj :
    Function.Injective (tag U q leg) ↔
      Function.Injective leg ∧ ∀ b ∈ U, inl b ∉ range leg := by
  constructor
  · intro h
    refine ⟨fun x y e => Sum.inr.inj (Sum.inr.inj
      (h (a₁ := inr (inr x)) (a₂ := inr (inr y)) (congrArg raw e))), ?_⟩
    rintro b hb ⟨y,hy⟩
    have n : inr (inr y) = (inl (⟨b,hb⟩,true) : Sel U q Y) :=
      h (congrArg raw hy)
    cases n
  · rintro ⟨inj, dis⟩
    have old (b : U) : raw (B := B) (W := W) (inl b.val) ∉ range (raw ∘ leg) := by
      rintro ⟨y,hy⟩
      exact dis _ b.property ⟨y, raw_inj hy⟩
    rintro (⟨b,c⟩|⟨u,d⟩|x) (⟨f,g⟩|⟨v,j⟩|y) h
    · cases c <;> cases g <;>
        simp [tag, dRow, eRow, Subtype.val_inj] at h ⊢ <;> assumption
    · cases c <;> cases j <;> simp [tag, eRow, dRow, extra] at h
    · cases c
      · cases t : leg y <;> simp [tag, t, raw, eRow, dRow] at h
      · exact False.elim (old b ⟨y,h.symm⟩)
    · cases d <;> cases g <;> simp [tag, eRow, dRow, extra] at h
    · have eq : u = v := Subsingleton.elim _ _
      subst v
      cases d <;> cases j <;> simp [tag] at h ⊢
    · cases d <;> cases t : leg y <;> simp [tag, t, raw, dRow, extra] at h
    · cases g
      · cases t : leg x <;> simp [tag, t, raw, eRow, dRow] at h
      · exact False.elim (old f ⟨x,h⟩)
    · cases j <;> cases t : leg x <;> simp [tag, t, raw, dRow, extra] at h
    · exact congrArg (fun x => inr (inr x)) (inj (raw_inj h))

def unused (leg : Y → B ⊕ W) : Set B := {b | inl b ∉ range leg}

def Valid (U : Set B) (q : Prop) (leg : Y → B ⊕ W) (w : Bool) : Prop :=
  Function.Injective (tag U q leg) ∧
    (∀ b, inl (dRow b) ∈ range (tag U q leg)) ∧
    (w = true → inl (extra B) ∈ range (tag U q leg))

theorem valid_iff (allowed : q → w = true) :
    Valid U q leg w ↔ Function.Injective leg ∧ U = unused leg ∧ (q ↔ w = true) := by
  simp only [Valid, tag_inj, d_used, star_used]
  constructor
  · rintro ⟨⟨hi,hb⟩, all, hit⟩
    refine ⟨hi, Set.Subset.antisymm (fun b h => hb b h) ?_, allowed, hit⟩
    intro b h
    exact (all b).resolve_right h
  · rintro ⟨hi,rfl,eq⟩
    exact ⟨⟨hi, fun _ h => h⟩, fun b => (Classical.em _).symm, eq.mpr⟩

theorem label_mem (w : Bool) (leg : Y → B ⊕ W) (x : Axes B W) :
    x ∈ range (label w leg) ↔ x = entry w ∨ ∃ y, real (leg y) = x := by
  constructor
  · rintro ⟨_|y,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y,rfl⟩
  · rintro (rfl|⟨y,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some y,rfl⟩

theorem legal_axes (w : Bool) (leg : Y → B ⊕ W) :
    range (label w leg) = chosen (tag (unused leg) (w = true) leg) := by
  ext x
  rw [label_mem]
  rcases x with ((b|b)|u)|(_|i)
  · change _ ↔ inl (eRow b) ∉ range _
    rw [e_used]
    have m (y : Y) : real (leg y) = inl (eRow b) ↔ leg y = inl b := by
      cases leg y <;> simp [real, eRow]
    change (inl (eRow b) = entry w ∨ ∃ y, real (leg y) = inl (eRow b)) ↔ _
    cases w <;> simp [entry, eRow, extra, unused, Set.mem_range, real] at *
    all_goals
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨y,(m y).mp hy⟩
      · rintro ⟨y,hy⟩
        exact ⟨y,(m y).mpr hy⟩
  · change _ ↔ inl (dRow b) ∉ range _
    rw [d_used]
    have m (y : Y) : real (leg y) ≠ inl (dRow b) := by
      cases leg y <;> simp [real, dRow, eRow]
    have n : (inl (dRow b) : Axes B W) ≠ entry w := by
      cases w <;> simp [entry, dRow, extra]
    exact iff_of_false (fun g => (g.resolve_left n).elim m)
      (fun h => h ((Classical.em _).symm))
  · cases u
    change _ ↔ inl (extra B) ∉ range _
    rw [star_used]
    have m (y : Y) : real (leg y) ≠ inl (extra B) := by
      cases leg y <;> simp [real, extra, eRow]
    change ((inl (extra B) : Axes B W) = entry w ∨ ∃ y, real (leg y) = inl (extra B)) ↔ _
    cases w <;> simp [entry, m]
  · change _ ↔ inr none ∈ range _
    rw [trial_used]
    have m (y : Y) : real (leg y) ≠ inr none := by
      cases leg y <;> simp [real]
    cases w <;> simp [entry, m]
  · change _ ↔ inr (some i) ∈ range _
    rw [white_used]
    have m (y : Y) : real (leg y) = inr (some i) ↔ leg y = inr i := by
      cases leg y <;> simp [real]
    cases w <;> simp [entry, m, Set.mem_range]

end NR15.Tier.Ordinary
