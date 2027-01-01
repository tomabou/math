import RArrays

/-!
# Fixed-length list operations in the first-order language

A list supports length, membership and the construction of a short
array. Each cell stores an ambient index and its displacement address.
Prepending a node uses a single push, so the array is stored in reverse.
At most five nodes are inserted. No list or traversal primitive is used.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {E D : Type} {γ : Env E} {δ : Env D} {σ : D → E} {b : E → Bool}

def Reads.shortCases {P : E → Word → Prop} (hb : Bit γ b)
    (yes : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = true) → Reads ζ (fun j => P (ρ j)))
    (no : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = false) → Reads ζ (fun j => P (ρ j))) :
    Reads γ P := by
  have under (v : Bool) : Pull γ (fun j : {i // b i = v} => γ j.val) Subtype.val :=
    ⟨.arg,fun _ => rfl⟩
  obtain ⟨t,ht⟩ := hb
  obtain ⟨a,ha⟩ := yes (under true) (fun j => j.property)
  obtain ⟨c,hc⟩ := no (under false) (fun j => j.property)
  refine ⟨.select t a c,fun w => ?_⟩
  rw [Term.eval,show t.eval (γ w) = .flag (b w) from ht w,Word.bool_flag]
  cases eq : b w
  · exact hc ⟨w,eq⟩
  · exact ha ⟨w,eq⟩

variable {I : E → Type} [∀ w, Ix (I w)]

/-- The extra address in each cell is the corresponding shift coordinate. -/
def shortTable {A : Type} [Ix A] (l : List A) (z : A → Slot) (d : Word) :=
  d.data.size = l.length ∧ ∀ (k : ℕ) (hk : k < l.length),
    both (idx l[k]) (wire (z l[k])) (d.atIdx (l.length - (k+1)))

def Reads.prepend {l : ∀ w, List (I w)} {z : ∀ w, I w → Slot} {i : ∀ w, I w}
    (h : Reads γ (fun w => shortTable (l w) (z w)))
    (hi : Index γ i) (hz : V γ z) :
    Reads γ (fun w => shortTable (i w :: l w) (z w)) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := Reads.join hi (hz.get hi)
  refine ⟨.apply .push t u,fun w => ?_⟩
  let a := t.eval (γ w)
  let b := u.eval (γ w)
  have size : a.data.size = (l w).length := (ht w).1
  change shortTable _ _ (a.push b)
  constructor
  · change (a.data.push b).size = _
    rw [Array.size_push,size,List.length_cons]
  intro k hk
  rw [List.length_cons] at hk ⊢
  cases k with
  | zero =>
    rw [Nat.add_sub_cancel]
    change both _ _ ((a.data.push b)[(l w).length]?.getD (.wire 0))
    rw [Array.getElem?_push,if_pos size.symm,Option.getD_some]
    exact hu w
  | succ k =>
    rw [Nat.succ_sub_succ_eq_sub]
    have ne : (l w).length - (k+1) ≠ a.data.size := by omega
    change both _ _ ((a.data.push b)[(l w).length - (k+1)]?.getD (.wire 0))
    rw [Array.getElem?_push,if_neg ne]
    exact (ht w).2 k (by omega)

structure ReadList (γ : Env E) {I : E → Type} [∀ w, Ix (I w)] [∀ w, DecidableEq (I w)]
    (l : ∀ w, List (I w)) : Type 1 where
  length : Num γ (fun w => (l w).length)
  find : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
    ∀ (i : ∀ w, I (σ w)), Index δ i → Num δ (fun w => (l (σ w)).idxOf (i w))
  pack : ∀ {D : Type} {δ : Env D} {σ : D → E}, Pull γ δ σ →
    ∀ (z : ∀ w, I (σ w) → Slot), V δ z → Reads δ (fun w => shortTable (l (σ w)) (z w))

namespace ReadList
variable [∀ w, DecidableEq (I w)] {l v : ∀ w, List (I w)} {i : ∀ w, I w}

def sub (h : ReadList γ l) (s : Pull γ δ σ) :
    ReadList δ (fun w => l (σ w)) :=
  ⟨h.length.sub s,fun t => h.find (s.trans t),fun t => h.pack (s.trans t)⟩

def congr (h : ReadList γ l) (e : ∀ w, l w = v w) : ReadList γ v :=
  (funext e : l = v) ▸ h

def idxOf (h : ReadList γ l) (hi : Index γ i) :
    Num γ (fun w => (l w).idxOf (i w)) := h.find (Pull.refl γ) i hi

def mem (h : ReadList γ l) (hi : Index γ i) :
    Bit γ (fun w => decide (i w ∈ l w)) := by
  refine ((h.idxOf hi).lt h.length).congr ?_
  intro w
  simp only [List.idxOf_lt_length_iff]

def branch (hb : Bit γ b)
    (yes : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = true) → ReadList ζ (fun j => l (ρ j)))
    (no : ∀ {Z : Type} {ζ : Env Z} {ρ : Z → E}, Pull γ ζ ρ →
      (∀ j, b (ρ j) = false) → ReadList ζ (fun j => l (ρ j))) :
    ReadList γ l := by
  constructor
  · exact Reads.shortCases hb (fun s e => (yes s e).length) (fun s e => (no s e).length)
  · intro D δ σ s a ha
    exact Reads.shortCases (hb.sub s)
      (fun t e => (yes (s.trans t) e).idxOf (ha.sub t))
      (fun t e => (no (s.trans t) e).idxOf (ha.sub t))
  · intro D δ σ s z hz
    exact Reads.shortCases (hb.sub s)
      (fun t e => (yes (s.trans t) e).pack (.refl _) _ (hz.sub t))
      (fun t e => (no (s.trans t) e).pack (.refl _) _ (hz.sub t))

def nil : ReadList γ (fun w => ([] : List (I w))) := by
  refine ⟨Num.lit 0,?_,?_⟩
  · intro D δ σ s a ha
    exact Num.lit 0
  · intro D δ σ s z hz
    exact ⟨.empty,fun _ => ⟨rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩⟩

def cons (h : ReadList γ l) (hi : Index γ i) :
    ReadList γ (fun w => i w :: l w) := by
  refine ⟨h.length.succ,?_,?_⟩
  · intro D δ σ s a ha
    refine (Num.choose (Index.eq (hi.sub s) ha) (Num.lit 0) (h.find s a ha).succ).congr ?_
    intro w
    by_cases e : i (σ w) = a w
    · simp [e]
    · simp [e,List.idxOf_cons_ne _ e]
  · intro D δ σ s z hz
    exact (h.pack s z hz).prepend (hi.sub s) hz

end ReadList
end SymbolicRank.Indexed
