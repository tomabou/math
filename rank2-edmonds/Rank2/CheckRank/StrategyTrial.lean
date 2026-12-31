import Mathlib.Data.List.Basic

/-! Combining deterministic searches. The counter charges one call of
the two-sentence decision procedure at a tentative exit. It does not
estimate the work internal to that procedure. Alternatives and the
right side of a conditional are suspended until needed. -/
set_option autoImplicit false
namespace Rank2.Synth.Strategy

structure Trial (α : Type) where
  value : Option α
  calls : ℕ

namespace Trial
variable {α β γ ι : Type} {P : α → Prop} {Q : β → Prop} {S : α → Prop}
    {v w : ℕ} {a : Trial α}

def empty (α : Type) : Trial α := ⟨none,0⟩

def test (b : Bool) (y : α) : Trial α :=
  ⟨if b then some y else none,1⟩

def fallback (a : Trial α) (b : Unit → Trial α) : Trial α :=
  match a.value with
  | some _ => a
  | none =>
    let u := b ()
    ⟨u.value,a.calls+u.calls⟩

def pick (l : List ι) (f : ι → Trial α) : Trial α :=
  match l with
  | [] => empty α
  | i :: k => (f i).fallback fun _ => pick k f

def map (a : Trial α) (f : α → β) : Trial β :=
  ⟨a.value.map f, a.calls⟩

def combine (a : Trial α) (b : Unit → Trial β) (f : α → β → γ) : Trial γ :=
  match a.value with
  | none => ⟨none,a.calls⟩
  | some x =>
    let u := b ()
    ⟨u.value.map (f x),a.calls+u.calls⟩

structure Solves (a : Trial α) (P : α → Prop) (v : ℕ) : Prop where
  yes : ∀ y, a.value = some y → P y
  no : a.value = none → ∀ y, ¬P y
  budget : a.calls ≤ v

namespace Solves

theorem iff_some (ha : a.Solves P v) :
    a.value.isSome = true ↔ ∃ y, P y := by
  cases he : a.value with
  | none => simp [ha.no he]
  | some y => exact ⟨fun _ => ⟨y,ha.yes y he⟩,fun _ => rfl⟩

theorem change (ha : a.Solves P v) (h : ∀ y, P y ↔ S y) (hw : v ≤ w) :
    a.Solves S w :=
  ⟨fun y he => (h y).mp (ha.yes _ he),fun he y hy => ha.no he y ((h y).mpr hy),
   Nat.le_trans ha.budget hw⟩

theorem weaken (ha : a.Solves P v) (hw : v ≤ w) : a.Solves P w :=
  ha.change (fun _ => Iff.rfl) hw

theorem test (b : Bool) (y : α) :
    (Trial.test b y).Solves (fun t => b = true ∧ y = t) 1 := by
  cases b <;> constructor <;> simp [Trial.test]

theorem fallback {b : Trial α} (ha : a.Solves P v) (hb : b.Solves S w) :
    (a.fallback (fun _ => b)).Solves (fun y => P y ∨ S y) (v+w) := by
  unfold Trial.fallback
  cases he : a.value with
  | none =>
    exact ⟨fun y hy => .inr (hb.yes y hy),fun hn y h =>
      h.elim (ha.no he y) (hb.no hn y),Nat.add_le_add ha.budget hb.budget⟩
  | some y =>
    exact ⟨fun t ht => .inl (ha.yes _ ht),by simp [he],
      Nat.le_trans ha.budget (Nat.le_add_right ..)⟩

theorem map (ha : a.Solves P v) (f : α → β) :
    (a.map f).Solves (fun y => ∃ t, P t ∧ f t = y) v := by
  refine ⟨?_,?_,ha.budget⟩
  · intro y hy
    obtain ⟨t,ht,hy'⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨t,ha.yes _ ht,hy'⟩
  · intro hn y
    have he : a.value = none := by simpa [Trial.map] using hn
    rintro ⟨t,ht,_⟩
    exact ha.no he t ht

theorem combine {b : Trial β} (ha : a.Solves P v) (hb : b.Solves Q w)
    (f : α → β → γ) :
    (a.combine (fun _ => b) f).Solves (fun z => ∃ x y, P x ∧ Q y ∧ f x y = z) (v+w) := by
  unfold Trial.combine
  cases he : a.value with
  | none =>
    refine ⟨by simp,?_,Nat.le_trans ha.budget (Nat.le_add_right ..)⟩
    rintro _ z ⟨x,_,hx,_⟩
    exact ha.no he _ hx
  | some x =>
    refine ⟨?_,?_,Nat.add_le_add ha.budget hb.budget⟩
    · intro z hz
      obtain ⟨y,hy,hz'⟩ := Option.map_eq_some_iff.mp hz
      exact ⟨x,y,ha.yes _ he,hb.yes _ hy,hz'⟩
    · intro hn z
      have he' : b.value = none := by simpa using hn
      rintro ⟨_,y,_,hy,_⟩
      exact hb.no he' _ hy

theorem pick (l : List ι) {f : ι → Trial α} {U : ι → α → Prop}
    (h : ∀ i, (f i).Solves (U i) w) :
    (Trial.pick l f).Solves (fun y => ∃ i ∈ l, U i y) (l.length*w) := by
  induction l with
  | nil => constructor <;> simp [Trial.pick,Trial.empty]
  | cons i l ih =>
    rw [Trial.pick,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ((h i).fallback ih).change (fun _ => by simp) (Nat.le_refl _)

end Solves
end Trial

end Rank2.Synth.Strategy
