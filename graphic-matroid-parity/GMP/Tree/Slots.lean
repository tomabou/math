import GMP.Tree.Trail
import GMP.Outer.Code

/-!
# Flat positions for the two linear scans of the input

For position `i`, the endpoint cells lie at `2*i` and `2*i+1`.
The same scan order is used both for the adjacency lists and for
giving the unselected positions their endpoint ranks.
-/

namespace GMP.Tree

open Finset GMP.Cost GMP.Reduction.ArrayCode

variable {n m : ℕ} {s : Finset (Fin m)}
  {e f : Edge m} {i : ℕ} (G : Instance (Fin n) (Fin m))

def board (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m)) : Outer.Board :=
  (GMP.encode G,GMP.mask s)

def slot (e : Edge m) := 2*e.1.val + e.2.toNat

theorem slot_eq (e : Edge m) : slot e + 1 = inputId e := rfl

theorem slot_lt (e : Edge m) : slot e < 2*m := (inputId_bounds e).2

theorem slot_injective : Function.Injective (@slot m) :=
  fun _ _ eq => inputId_injective (congrArg (fun i => i+1) eq)

theorem at_slot (hi : i < 2*m) : ∃ e : Edge m, slot e = i := by
  let p : Fin m := ⟨i/2,by omega⟩
  rcases show i%2 = 0 ∨ i%2 = 1 by omega with h|h
  · exact ⟨(p,false),by simp [slot,p]; omega⟩
  exact ⟨(p,true),by simp [slot,p]; omega⟩

theorem slot_div (e : Edge m) : slot e / 2 = e.1.val := by
  rcases e with ⟨p,b⟩
  cases b <;> simp [slot]
  omega

theorem slot_read (e : Edge m) : edgeAt (board G s).1.2 (2*slot e) =
    (edgeIndex (G.edge e),6) := by
  change edgeAt (GMP.Reduction.ArrayCode.encode G).2 _ = _
  rw [edgeAt_eq]
  rcases e with ⟨p,b⟩
  cases b
  · have h0 := encode_at G p (j := 0) (by decide)
    rw [Nat.add_zero] at h0
    rw [show 2*slot (p,false) = 4*p.val by simp [slot]; omega,h0,
      encode_at G p (j := 1) (by decide)]
    rfl
  rw [show 2*slot (p,true) = 4*p.val+2 by simp [slot]; omega,
    show 4*p.val+2+1 = 4*p.val+3 by omega,
    encode_at G p (j := 2) (by decide),encode_at G p (j := 3) (by decide)]
  rfl

def picked (b : Outer.Board) (i : ℕ) :=
  Cost.bind (Cost.div i 2) fun p => Cost.read b.2 p false

theorem picked_eq (e : Edge m) :
    picked (board G s) (slot e) = (decide (e ∈ Instance.positions s),3) := by
  simp [picked,Cost.bind,Cost.div,Cost.read,slot_div,board,GMP.mask]

def prefixSet (s : Finset (Fin m)) (i : ℕ) :=
  (Instance.positions s).filter fun e => slot e < i

@[simp] theorem prefix_zero (s : Finset (Fin m)) : prefixSet s 0 = ∅ := by
  simp [prefixSet]

@[simp] theorem prefix_all (s : Finset (Fin m)) :
    prefixSet s (2*m) = Instance.positions s := by
  ext e
  simp [prefixSet,slot_lt]

theorem prefix_succ (s : Finset (Fin m)) (e : Edge m) :
    prefixSet s (slot e+1) =
      if e ∈ Instance.positions s then insert e (prefixSet s (slot e)) else prefixSet s (slot e) := by
  ext f
  by_cases eq : f = e
  · subst f
    by_cases mem : e ∈ Instance.positions s <;> simp [prefixSet,mem]
  have ne : slot f ≠ slot e := fun h => eq (slot_injective h)
  split <;> simp [prefixSet,eq,show slot f ≤ slot e ↔ slot f < slot e by omega]

end GMP.Tree
