import NR15.Tier.Pass
import NR15.Tier.Greedy
import NR53.ScanIds

/-!
Two passes suffice even when there are many stars outside the common
coordinates. First eliminate a private arm. Any column used to do this
has the same exterior stem. After the first pass only stems remain.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 NR15.Tier.Stream
variable {F I : Type} [Field F] [DecidableEq F] {n : ℕ} {X : Grid F}
  {a b : Mem ℕ} {z : I → ℕ} {c : Ids}

def Center (c : Ids) (k : ℕ) := ∃ j < c.1, c.2 j = k

structure Shape (n : ℕ) (X : Grid F) (a b : Mem ℕ) (z : I → ℕ) (c : Ids) : Prop where
  inj : Function.Injective z
  positive : ∀ k, z k ≠ 0
  center : ∀ k : Fin c.1, ∃ i, z i = c.2 k.val
  arm : ∀ i : Fin n, a i.val ≠ 0 → (∃ k, z k = a i.val) ∧ ¬ Center c (a i.val)
  stem : ∀ i : Fin n, b i.val ≠ 0 → (∃ k, z k = b i.val) ∧ ¬ Center c (b i.val)
  distinct : ∀ i j : Fin n, a i.val ≠ 0 → a i.val ≠ b j.val
  sibling : ∀ i j : Fin n, a i.val ≠ 0 → a i.val = a j.val → b i.val = b j.val
  supp : ∀ i : Fin n, ∀ k, X i.val (z k) ≠ 0 →
    Center c (z k) ∨ z k = a i.val ∨ z k = b i.val

def stripped (X : Grid F) (a b : Mem ℕ) (w : Mem ℤ) (n : ℕ) :=
  reduced (reduced X a w n) b w n

namespace Shape
variable (h : Shape n X a b z c) (w : Mem ℤ)
include h

theorem first : Separate n X a z := by
  constructor
  · exact fun i r => (h.arm i ((active_iff _ _ _).mp r).1).1
  intro i j r g
  have t := ((active_iff _ _ _).mp r).1
  obtain ⟨⟨k,e⟩,m⟩ := h.arm i t
  have u := h.supp j k (by rw [e]; exact g)
  rw [e] at u
  exact ((u.resolve_left m).resolve_right (h.distinct i j t)).symm

theorem remain (i : Fin n) (k : I) (g : reduced X a w n i.val (z k) ≠ 0) :
    Center c (z k) ∨ z k = b i.val := by
  have e : z k ≠ a i.val := by
    intro e
    rw [e] at g
    exact g (clear w i (e ▸ h.positive k))
  rcases support (i := i) g with p | ⟨u,j,q,t⟩
  · rcases h.supp i k p with v|v|v
    · exact Or.inl v
    · exact False.elim (e v)
    · exact Or.inr v
  · have v := h.supp j k t
    rw [q,← h.sibling i j u q.symm] at v
    exact v.imp_right (fun r => r.resolve_left e)

theorem second : Separate n (reduced X a w n) b z := by
  constructor
  · exact fun i r => (h.stem i ((active_iff _ _ _).mp r).1).1
  intro i j r g
  obtain ⟨⟨k,e⟩,m⟩ := h.stem i ((active_iff _ _ _).mp r).1
  have u := h.remain w j k (by rw [e]; exact g)
  rw [e] at u
  exact (u.resolve_left m).symm

theorem inside (i : Fin n) (k : I) (g : stripped X a b w n i.val (z k) ≠ 0) :
    Center c (z k) := by
  have e : z k ≠ b i.val := by
    intro e
    rw [e] at g
    exact g (clear w i (e ▸ h.positive k))
  rcases support (i := i) g with p | ⟨_,j,q,t⟩
  · exact (h.remain w i k p).resolve_right e
  · exact (h.remain w j k t).resolve_right (fun r => e (r.trans q))

def read (k : Fin c.1) := Classical.choose (h.center k)

omit [DecidableEq F] in
theorem read_addr (k : Fin c.1) : z (h.read k) = c.2 k.val := Classical.choose_spec (h.center k)

def erase : (I → F) →ₗ[F] Fin c.1 → F where
  toFun v k := v (h.read k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
def decode : (Fin c.1 → F) →ₗ[F] I → F where
  toFun v k := if e : ∃ j, h.read j = k then v (Classical.choose e) else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by ext; simp only [Pi.smul_apply]; split <;> simp

theorem recover (i : Fin n) :
    h.decode (h.erase (column (stripped X a b w n) z i)) =
      column (stripped X a b w n) z i := by
  funext k
  simp only [decode,LinearMap.coe_mk,AddHom.coe_mk]
  split
  next e =>
    exact congrArg (column (stripped X a b w n) z i) (Classical.choose_spec e)
  next e =>
    symm
    by_contra q
    obtain ⟨j,r,u⟩ := h.inside w i k q
    exact e ⟨⟨j,r⟩,h.inj ((h.read_addr ⟨j,r⟩).trans u)⟩

end Shape
end NR15.Tier.Trim
