import NR15.Root.Laying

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

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

structure Ribbon (x y : Sheet F) (D : Finset ℕ) (v : ℕ → I → F) (P : Cable) (a : ℕ)
    (u : Bool) (s : Program F) : Prop where
  bound : ∀ i ∈ y.named ∪ D, (s.1 i).1 < a+(y.free-x.free) ∧
    (s.1 i).2 = tones x y P i
  guard : Guard a (a+(y.free-x.free)) s.2
  size : s.2.1 ≤ if u then Index.fees y else y.free-x.free
  holds : ∀ g mem, supply (x.named ∪ D) P g v u mem →
    ∀ i ∈ y.named ∪ D, Holds u s.1 s.2 (compute x y v) g mem i
  ink : ∀ i ∈ y.named, (s.1 i).2.1 = y.ink i

def spool (P : Cable) (u : Bool) (a l n : ℕ) (tags : Mem (Tag F)) :=
  plait P u a l tags (n-l)

theorem Looming.ribbon (e : Looming X D x y v P a line shade)
    (w : ∀ i ∈ y.named, tags i = y.expression i) (u : Bool) :
    Ribbon x y D v P a u (spool P u a x.free y.free tags) := by
  have d := Nat.add_sub_of_le e.grows.ext.later
  have h := e.generated w u _ d.le
  have r (i) (z : i ∈ y.named ∪ D) : i < x.free+(y.free-x.free) := by
    rw [d]
    rcases mem_union.mp z with b|b
    · exact e.good.1.early _ b
    exact (e.issued.old (mem_union_right _ b)).trans_le e.grows.ext.later
  refine ⟨fun _ m => h.bound _ m (r _ m),h.guard,h.size.trans ?_,
    fun g m p _ q => h.holds g m p _ q (r _ q),?_⟩
  · unfold capacity; split
    · exact amounts_le e.grows d.le
    exact le_rfl
  intro i m
  exact (congrArg Prod.fst (h.bound i (mem_union_left _ m) (r _ (mem_union_left _ m))).2).trans
    (e.tint m)

structure Powered (X D : Finset ℕ) (y : Sheet F) (v : ℕ → I → F) (P : Cable)
    (b : ℕ) (u : Bool) (C : Wires.Code F) (g : I → F) (mem : Mem F) : Prop where
  good : Good X y
  live : ∀ i ∈ y.named ∪ D, Holds u P C v g mem i
  bound : ∀ i ∈ y.named ∪ D, (P i).1 < b
  ink : ∀ i ∈ y.named, (P i).2.1 = y.ink i

variable (e₀ : Powered X D y v P b u C g mem)
include e₀

theorem Powered.more (keep : Mem Bool) (i : ℕ) (t : Tag F) :
    Powered X D y v P b u (runGate P u b keep i t C) g mem := by
  refine { e₀ with live := ?_ }
  intro j m d
  rw [runGate]
  split
  · rw [kept ((e₀.bound _ m).trans_le (Nat.le_add_right ..))]
    exact e₀.live _ m d
  exact e₀.live _ m d

theorem Powered.first (z : Source X y t ∨ t.1 ∈ D ∧ t.2.2 = 0)
    (f : Lit u (P t.1).2.1) (w : keep i = true) :
    evaluate (runGate P u b keep i t C) mem (lamp P (b+i) t).1 = g ⬝ᵥ route v t ∧
    (lamp P (b+i) t).1 < b+(i+1) := by
  have m : t.1 ∈ y.named ∪ D := mem_union.mpr (z.imp (fun a => a.refs.1) And.left)
  have d := (e₀.bound _ m).trans_le (Nat.le_add_right b i)
  rw [runGate,ite_eq_left w]
  refine ⟨(e₀.live _ m).weave d ?_ f,lamp_lt d⟩
  intro v
  have r := z.resolve_right (fun p => v p.2)
  exact ⟨e₀.live _ (mem_union_left _ r.refs.2),by
    rw [e₀.ink _ r.refs.1,e₀.ink _ r.refs.2,tint_match r e₀.good v]⟩

end NR15.Root.Loom
