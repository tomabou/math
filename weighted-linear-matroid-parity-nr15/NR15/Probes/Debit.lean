import NR15.Probes.Series
import NR15.Probes.Start
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}


def colored (χ : ℕ → Bool) (H : Finset ℕ) (β : Bool) := if β then dark H χ else H
theorem mem_colored {χ : ℕ → Bool} :
    i ∈ colored χ H β ↔ i ∈ H ∧ (β = true → χ i = true) := by
  cases β <;> simp [colored,dark]

def activeSet (M : Model R V A) (rep : ℕ → ℕ) (β : Bool) :=
  colored M.ink (leaders V rep) β
def extra (M : Model R V A) (G : Finset ℕ) (β : Bool) := colored M.ink G β
def old (M : Model R V A) (β : Bool) := activeSet M M.old β

def chargeFor (D : Level M) (G H : Finset ℕ) (q : Atlas R V A) (β : Bool) (i : ℕ) :=
  i ∉ H ∨ (∃ j ∈ V, j < i ∧ q.key j = q.key i) ∨
    (∃ j ∈ old M β, j ≠ i ∧ q.key j = q.key i) ∨
      ∃ j ∈ extra M G β, q.key (D.key j) = q.key i

def paidSet (D : Level M) (G H : Finset ℕ) (q : Atlas R V A) (β : Bool) := by
  classical exact (old M β).filter (chargeFor D G H q β)
theorem paid_iff : i ∈ paidSet D G H q β ↔ i ∈ old M β ∧ chargeFor D G H q β i := by
  classical exact mem_filter

def charges (D : Level M) (G H : Finset ℕ) (q : Atlas R V A) : Caps :=
  fun β => paidSet D G H q β ∪ extra M G β

theorem paid_of (e₀ : i ∈ leaders V M.old) (v : chargeFor D G H q (M.ink i) i) :
    M.charged (charges D G H q) i :=
  mem_union_left _ (paid_iff.mpr ⟨mem_colored.mpr ⟨e₀,id⟩,v⟩)

theorem grant_all (D : Level M) (G H : Finset ℕ)
    (v : ∀ i ∈ V, q.key (M.old i) = q.key i) :
    Grant D G q (charges D G H q) := by
  refine ⟨⟨M.heads,v,?_,?_⟩,?_,?_,?_⟩
  · intro i a j b c d
    exact paid_of a (.inr (.inl ⟨j,b,d,c.symm⟩))
  · intro i a b u j c f t
    by_contra h
    apply u
    rw [← b]
    exact paid_of a (.inr (.inr (.inl ⟨j,mem_colored.mpr ⟨c,fun _ => f⟩,h,t⟩)))
  · intro i a
    exact mem_union_right _ (mem_colored.mpr ⟨a,id⟩)
  · intro i a j h c z
    rw [← z]
    exact paid_of h (.inr (.inr (.inr ⟨i,mem_colored.mpr ⟨a,fun y =>
      False.elim (Bool.false_ne_true (z.symm.trans y))⟩,c.symm⟩)))
  · intro i a b j h c
    exact paid_of h (.inr (.inr (.inr ⟨i,mem_colored.mpr ⟨a,fun _ => b⟩,c.symm⟩)))

def Remain (M : Model R V A) (C : Columns F) (H : Finset ℕ) : Option Test → Prop
  | .none => H = R
  | some t => ∃ P, Best R (Pair V A (C t.2.1) (C t.2.2)) P ∧
    H = awake M.old R V A (C t.2.1) (C t.2.2) P

theorem trophy_of (l : Remain M C H opt) :
    trophy D C (charges D G H q) opt := by
  cases opt with
  | none => trivial
  | some t =>
    obtain ⟨P,w,rfl⟩ := l
    intro Q u i h _ m
    apply paid_of h
    rw [w.unique u]
    exact .inl (fun r => m (mem_awake.mp r))

theorem Outcome.remain (h : Outcome M C q r xs opt) : ∃ H, Remain M C H opt := by
  induction h with
  | stop => exact ⟨_,rfl⟩
  | skip _ _ ih => exact ih
  | win h =>
    obtain ⟨_,_,t⟩ := h
    obtain ⟨P,w⟩ := t.exists
    exact ⟨_,P,w,rfl⟩

end Wire
end NR15.WP
