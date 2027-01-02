import NR15.Root.FlowCode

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

def runGate (P : Cable) (u : Bool) (b : ℕ) (keep : Mem Bool) (i : ℕ)
    (t : Tag F) (C : Wires.Code F) :=
  if keep i then extend C P (b+i) u t else C

def lay (P : Cable) (u : Bool) (b : ℕ) (keep : Mem Bool) :
    ℕ → Log F → Wires.Code F → Wires.Code F
  | _, [], C => C
  | i, e::L, C => lay P u b keep (i+1) L (runGate P u b keep i e.1 C)

theorem lay_append (P : Cable) (u : Bool) (b : ℕ) (keep : Mem Bool)
    (i : ℕ) (L M : Log F) (C : Wires.Code F) :
    lay P u b keep i (L++M) C =
      lay P u b keep (i+L.length) M (lay P u b keep i L C) := by
  induction L generalizing C i with
  | nil => rfl
  | cons e L ih =>
    simp only [List.cons_append,lay,ih,List.length_cons,
      show i+(L.length+1)=i+1+L.length by omega]

def firing (P : Cable) (u : Bool) (b : ℕ) (keep : Mem Bool) (logs : Mem (Index.Message F))
    (C : Wires.Code F) := scan C (fun i z => runGate P u b keep i (logs i).1 z)

def Listed (logs : Mem (Index.Message F)) (L : Log F) :=
  ∀ i (m : i < L.length), (logs i).1 = L[i].1

theorem fire (l : Listed logs L) :
    firing P u b keep logs C L.length = lay P u b keep 0 L C := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    have p : Listed logs L := by
      intro i m
      rw [l i (by simp; omega),List.getElem_append_left m]
    have q : (logs L.length).1 = e.1 := by
      rw [l _ (by simp),List.getElem_append_right le_rfl]; simp
    rw [List.length_append,List.length_singleton,lay_append,zero_add,lay,lay]
    change runGate P u b keep L.length (logs L.length).1 (firing P u b keep logs C L.length) = _
    rw [ih p,q]

theorem prior (z : j < b+i) :
    evaluate (lay P u b keep i L C) mem j = evaluate C mem j := by
  induction L generalizing C i with
  | nil => rfl
  | cons e L ih =>
    rw [lay,ih (by omega)]
    unfold runGate; split
    · exact kept z
    rfl

theorem Guard.finish (p : Guard a (b+i) C) (z : a ≤ b+i) :
    Guard a (b+i+L.length) (lay P u b keep i L C) := by
  induction L generalizing C i with
  | nil => exact p
  | cons e L ih =>
    rw [lay,List.length_cons,show b+i+(L.length+1)=b+(i+1)+L.length by omega]
    apply ih _ (by omega)
    rw [runGate]
    split
    · exact p.weave z _ _ _
    exact p.extend (by omega)

end NR15.Root.Loom
