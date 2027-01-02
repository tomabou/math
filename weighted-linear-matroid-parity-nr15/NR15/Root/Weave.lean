import NR15.Root.Plait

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

theorem use_iff : use P u t = true ↔ Lit u (P t.1).2.1 ∧ t.2.2 ≠ 0 := by
  simp [use,lit_iff]

theorem lamp_lt (p : (P t.1).1 < b) : (lamp P b t).1 < b+1 := by
  simp only [lamp]
  split <;> omega

theorem Guard.weave (g : Guard a b C) (d : a ≤ b) (P : Cable) (t : Tag F) (u : Bool) :
    Guard a (b+1) (Loom.extend C P b u t) := by
  rw [Loom.extend]
  split
  · exact g.put d rfl
  exact g.extend (Nat.le_succ _)

theorem kept (p : i < b) :
    evaluate (extend C P b u t) mem i = evaluate C mem i := by
  rw [extend]
  split
  · rw [eval_put,write]; exact store_other _ _ p.ne
  rfl

def Holds (u : Bool) (P : Cable) (C : Wires.Code F) (v : ℕ → I → F)
    (g : I → F) (mem : Mem F) (i : ℕ) :=
  Lit u (P i).2.1 → evaluate C mem (P i).1 = g ⬝ᵥ v i

theorem Holds.weave (p : Holds u P C v g mem t.1) (w : (P t.1).1 < b)
    (q : t.2.2 ≠ 0 → Holds u P C v g mem t.2.1 ∧ (P t.1).2.1 = (P t.2.1).2.1)
    (l : Lit u (P t.1).2.1) :
    evaluate (extend C P b u t) mem (lamp P b t).1 = g ⬝ᵥ route v t := by
  by_cases e : t.2.2 = 0
  · have a : (lamp P b t).1 = (P t.1).1 := ite_eq_left e
    rw [a,kept w,p l]
    simp [route,e]
  obtain ⟨a,d⟩ := q e
  have z : Lit u (P t.2.1).2.1 := d ▸ l
  rw [extend,ite_eq_left (use_iff.mpr ⟨l,e⟩),eval_put,write]
  simp [lamp,gate,e,p l,a z,route,dotProduct_sub,dotProduct_smul]

def bundle (x : Program F) (u : Bool) (b i : ℕ) (t : Tag F) : Program F :=
  (store x.1 i (lamp x.1 b t),extend x.2 x.1 b u t)

def plait (P : Cable) (u : Bool) (a m : ℕ) (T : Mem (Tag F)) :=
  scan (P,empty F) (fun j s => bundle s u (a+j) (m+j) (T (m+j)))

def terms (w : ℕ → Lamp) (i : ℕ) := (w i).2

structure Looming (X D : Finset ℕ) (x y : Sheet F) (v : ℕ → I → F)
    (P : Cable) (a : ℕ) (line : ℕ → Bool × ℤ) (shade : I → Bool × ℤ) : Prop where
  issued : Issued X D x
  grows : Grows X x y
  good : Good X y
  paint : Paints X D x v line (terms P) shade
  line_ink : ∀ k ∈ normal X, (line k).1 = x.paint k
  bounded : ∀ i ∈ x.named ∪ D, (P i).1 < a

def tones (x y : Sheet F) (P : Cable) := inherit_ x y (terms P)
def supply (X : Finset ℕ) (P : Cable) (g : I → F) (v : ℕ → I → F)
    (u : Bool) (mem : Mem F) :=
  ∀ i ∈ X, Lit u (P i).2.1 → mem (P i).1 = g ⬝ᵥ v i

end NR15.Root.Loom
