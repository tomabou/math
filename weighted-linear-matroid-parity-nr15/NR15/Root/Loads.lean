import NR15.Root.Weave

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

def fee (y : Sheet F) (i : ℕ) := if (y.expression i).2.2 = 0 then 0 else y.black i
def amounts (x y : Sheet F) (m : ℕ) := ∑ i ∈ range m, fee y (x.free+i)
def capacity (u : Bool) (x y : Sheet F) (m : ℕ) := if u then amounts x y m else m

structure Stock (x y : Sheet F) (D : Finset ℕ) (v : ℕ → I → F) (P : Cable) (a : ℕ)
    (u : Bool) (m : ℕ) (s : Program F) : Prop where
  bound : ∀ i ∈ y.named ∪ D, i < x.free+m →
    (s.1 i).1 < a+m ∧ (s.1 i).2 = tones x y P i
  guard : Guard a (a+m) s.2
  size : s.2.1 ≤ capacity u x y m
  holds : ∀ g mem, supply (x.named ∪ D) P g v u mem →
    ∀ i ∈ y.named ∪ D, i < x.free+m → Holds u s.1 s.2 (compute x y v) g mem i

theorem tint_match (e : Source X y t) (q : Good X y) (h : t.2.2 ≠ 0) :
    y.ink t.1 = y.ink t.2.1 := by
  obtain ⟨l,m,p,d⟩ := e.same h
  exact (q.1.match_ _ e.refs.1 _ m p).trans (q.1.match_ _ e.refs.2 _ m d).symm

variable (c₀ : Looming X D x y v P a line shade)
include c₀

theorem Looming.tint (m : i ∈ y.named) :
    (tones x y P i).1 = y.ink i := by
  obtain ⟨l,t,b⟩ := c₀.good.1.normal _ m
  have d := (c₀.paint.next c₀.issued c₀.grows m).1 _ t b
  rw [tones,d,c₀.line_ink l t,← c₀.grows.ext.paint,c₀.good.1.match_ _ m _ t b]

theorem Looming.before (m : i ∈ y.named ∪ D) (q : i < x.free) : i ∈ x.named ∪ D := by
  rcases mem_union.mp m with e|e
  · exact mem_union_left _ (((c₀.grows.count _).mp e).resolve_right (fun a => q.not_ge a.1))
  exact mem_union_right _ e

theorem Looming.begins (u : Bool) : Stock x y D v P a u 0 (P,empty F) := by
  refine ⟨fun i l h => ⟨c₀.bounded _ (c₀.before l h),?_⟩,guard_empty _ _,
    by exact Nat.zero_le _,?_⟩
  · rw [tones,inherit_old (by simpa using h)]; rfl
  intro g mem r i l h
  unfold Holds
  rw [show compute x y v i = v i from compute_old (by simpa using h) _] -- expose the cell
  exact r i (c₀.before l h)

theorem Looming.fresh (q : x.free+m < y.free) :
    x.free+m ∈ y.named ∧ x.free+m ∉ x.named := by
  exact ⟨(c₀.grows.count _).mpr (.inr ⟨Nat.le_add_right ..,q⟩),
    fun t => (c₀.issued.good.1.early _ t).not_ge (Nat.le_add_right ..)⟩

end NR15.Root.Loom
