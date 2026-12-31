import NR53.ParentPath
import NR53.UniteNames

/-! The length invariant counts the size of the represented class,
including every name on the implicit singleton universe. -/
set_option autoImplicit false
namespace NR53.Union
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {e : V → ℕ} {b : V → V}
  {x y v : V}
variable {h : Links} {i j l n : ℕ}

section

structure Tree (e : V → ℕ) (b : V → V) (h : Links) where
  head : V → ℕ
  equiv : ∀ x y, head x = head y ↔ b x = b y
  top : ∀ x, up h (head x) = head x
  weight : ∀ x, mass h (head x) = size b x
  named : ∀ x, key h (head x) = e (b x)
  short : ∀ x, ∃ d, Path h (e x) (head x) d ∧ 2^d ≤ size b x

def Represents (e : V → ℕ) (b : V → V) (h : Links) := Nonempty (Tree e b h)

theorem singletons (q : Function.Injective e) : Represents e id empty := by
  have f (x : V) : size id x = 1 := by
    have t : group id x = {x} := by ext; simp
    simp [size,t]
  exact ⟨e,fun _ _ => q.eq_iff,fun _ => rfl,fun x => (f x).symm,fun _ => rfl,
    fun x => ⟨0,.nil,by rw [f,pow_zero]⟩⟩

namespace Tree
variable (a : Tree e b h)

theorem head_eq (x : V) (le : logFactor (Fintype.card V) ≤ n) :
    root h n (e x) = a.head x := by
  obtain ⟨d,p,c⟩ := a.short x
  apply p.found (a.top x) _ (le_trans _ le)
  exact Nat.le_log_of_pow_le (by decide) (c.trans
    ((size_bound b x).trans (Nat.le_add_right _ _)))

include a in
theorem read_key (x : V) (le : logFactor (Fintype.card V) ≤ n) :
    find h n (e x) = e (b x) := by rw [find,a.head_eq x le,a.named]

theorem merge_depth {x y v : V} (k : ℕ) (diff : b x ≠ b y)
    (le : size b y ≤ size b x) (mem : b v = b x ∨ b v = b y) :
    ∃ d, Path (link h (a.head x) (a.head y) k) (e v) (a.head x) d ∧
      2^d ≤ size b x + size b y := by
  obtain ⟨d,p,r⟩ := a.short v
  rcases mem with u|u
  · rw [(a.equiv _ _).mpr u] at p
    rw [size_same u] at r
    exact ⟨d,p.stays _ _ _ (a.top _),r.trans (Nat.le_add_right _ _)⟩
  · rw [(a.equiv _ _).mpr u] at p
    rw [size_same u] at r
    refine ⟨d+1,p.longer ((a.equiv x y).not.mpr diff) _ (a.top _),?_⟩
    rw [pow_succ];omega

end Tree

end

/-! Link the lighter root underneath the heavier one. The external name
of the resulting block is independent of which root won the comparison. -/
def Inside (b : V → V) (x y v : V) := b v = b x ∨ b v = b y
instance (b : V → V) (x y v : V) : Decidable (Inside b x y v) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem link_ok (a : Tree e b h) (diff : b x ≠ b y) (le : size b y ≤ size b x)
    {z : V} {c : V → V} (inName : z = b x ∨ z = b y)
    (ins : ∀ v, Inside b x y v → c v = z ∧ size c v = size b x + size b y)
    (out : ∀ v, ¬Inside b x y v → c v = b v ∧ size c v = size b v) :
    Represents e c (link h (a.head x) (a.head y) (e z)) := by
  let R := fun v => if Inside b x y v then a.head x else a.head v
  have n : a.head x ≠ a.head y := (a.equiv _ _).not.mpr diff
  have far (v) (p : ¬Inside b x y v) :
      a.head v ≠ a.head x ∧ a.head v ≠ a.head y ∧ b v ≠ z := by
    simp only [a.equiv,ne_eq]
    unfold Inside at p; grind
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro u v
    unfold R
    split <;> rename_i hu <;> split <;> rename_i hv
    · simp [(ins _ hu).1,(ins _ hv).1]
    · exact iff_of_false (far _ hv).1.symm (by rw [(ins _ hu).1,(out _ hv).1]; exact (far _ hv).2.2.symm)
    · exact iff_of_false (far _ hu).1 (by rw [(out _ hu).1,(ins _ hv).1]; exact (far _ hu).2.2)
    · rw [a.equiv,(out _ hu).1,(out _ hv).1]
  · intro v
    unfold R; split
    · rw [up_other _ _ _ _ n,a.top]
    next p => rw [up_other _ _ _ _ (far _ p).2.1,a.top]
  · intro v
    unfold R; split
    next p =>
      rw [(ins _ p).2,← a.weight,← a.weight]
      simp [link,mass,Nat.add_assoc]
    next p =>
      rw [(out _ p).2,← a.weight]
      simp [link,mass,store_other _ _ (far _ p).1]
  · intro v
    unfold R; split
    next p => simp [link,key,read,(ins _ p).1]
    next p =>
      rw [(out _ p).1,← a.named]
      simp [link,key,read,store_other _ _ (far _ p).1]
  · intro v
    unfold R;split
    next p =>
      rw [(ins _ p).2]
      exact a.merge_depth _ diff le p
    next p =>
      rw [(out _ p).2]
      obtain ⟨d,q,r⟩ := a.short v
      exact ⟨d,q.stays _ _ _ (a.top _),r⟩

/-! A merge keeps the first argument's class name. The two roots
are found by logarithmically many individual array reads. -/
def combine (h : Links) (i j : ℕ) :=
  if i = j then h
  else if mass h i < mass h j then link h j i (key h i)
  else link h i j (key h i)

def merge (h : Links) (n i j : ℕ) := combine h (root h n i) (root h n j)

theorem Represents.merge (g : Represents e b h) (le : logFactor (Fintype.card V) ≤ n)
    (x y : V) : Represents e (join b x y) (Union.merge h n (e x) (e y)) := by
  obtain ⟨a⟩ := g
  rw [Union.merge,a.head_eq x le,a.head_eq y le,combine]
  by_cases eq : b x = b y
  · rw [ite_eq_left ((a.equiv _ _).mpr eq),unchanged eq]
    exact ⟨a⟩
  rw [ite_eq_right ((a.equiv x y).not.mpr eq),a.weight,a.weight,a.named]
  split
  next lt =>
    refine link_ok a (Ne.symm eq) lt.le (.inr rfl) ?_ ?_
    · intro v p
      rw [Nat.add_comm]
      exact collected eq (Or.symm p)
    · intro v p
      exact outside (fun h => p (.inr h)) (fun h => p (.inl h))
  next ge =>
    refine link_ok a eq (le_of_not_gt ge) (.inl rfl) (fun _ p => collected eq p) ?_
    intro v p
    exact outside (fun h => p (.inl h)) (fun h => p (.inr h))

theorem Represents.get (g : Represents e b h) (le : logFactor (Fintype.card V) ≤ n)
    (x : V) : find h n (e x) = e (b x) := g.elim fun a => a.read_key x le

end NR53.Union
