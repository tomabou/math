import GeneralMatching.Owner.Heavy

/-! 代表をたどる列の長さの上界。 -/
namespace GM.Owner
open Finset Search
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}

structure Pointer (F : Tree) (r : ℕ → ℕ) (p : ℕ → Mark) (v : ℕ) : Prop where
  node : head p v ∈ F.I
  has : v ∈ F.D (head p v)
  label : r (head p v) = v
  target : (head p v ∈ F.R ∧ link p v = none) ∨
    ∃ j ∈ F.I, head p v ∈ F.C j ∧ r (head p v) ≠ r j ∧ link p v = some (r j)

structure Jumps (F : Tree) (p : ℕ → Mark) (v w : ℕ) : Prop where
  above : w ∈ F.leaves
  top : F.top w = F.top v
  double : 2*mass F p v ≤ mass F p w

namespace Index
variable (h : Index F r p)
include h

theorem pointer (hv : v ∈ F.leaves) : Pointer F r p v := by
  have t := h.top (F.leaves_sub hv)
  have e := h.itself hv
  refine ⟨e ▸ t.node,?_,?_,?_⟩
  · have a := t.contains; rwa [e] at a
  · have a := t.label; rwa [e] at a
  · have a := t.spec; rwa [e] at a

theorem mass_limit (hv : v ∈ F.leaves) :
    0 < mass F p v ∧ mass F p v ≤ F.I.card := by
  have t := h.pointer hv
  exact ⟨card_pos.mpr ⟨v,t.has⟩,card_le_card (F.sub _ t.node)⟩

theorem last (hv : v ∈ F.leaves) (e : link p v = none) :
    head p v = F.top v ∧ r (F.top v) = v := by
  have a := h.pointer hv
  rcases a.target with t|⟨_,_,_,_,u⟩
  · have eq := Tree.top_eq t.1 a.has
    exact ⟨eq.symm,eq.symm ▸ a.label⟩
  rw [e] at u; contradiction

theorem next (hv : v ∈ F.leaves) (e : link p v = some w) :
    Jumps F p v w := by
  have a := h.pointer hv
  rcases a.target with t|⟨j,hj,hc,ne,u⟩
  · rw [e] at t; simp at t
  have eq := Option.some.inj (u.symm.trans e)
  subst w
  have t := h.top hj
  refine ⟨h.leaf hj,?_,(h.twice j hj _ hc ne).trans (card_le_card (Tree.descend t.node t.contains))⟩
  exact (Tree.same hj (h.below hj)).trans (Tree.same hj
    (Tree.descend hj (Tree.child_in hj hc) a.has)).symm

theorem different (hv : v ∈ F.leaves) (e : link p v = some w) : v ≠ w := by
  have dbl := (h.next hv e).double
  have pos := (mass_limit h hv).1
  rintro rfl; omega

theorem more (hv : v ∈ F.leaves) (e : link p v = some w) :
    mass F p v < mass F p w := by
  have := (mass_limit h hv).1
  have := (h.next hv e).double
  omega

theorem follow (hv : v ∈ F.leaves) (bound : F.I.card ≤ 2^n * mass F p v) (e : link p v = some w) :
    0 < n ∧ F.I.card ≤ 2^(n-1)*mass F p w := by
  have a := h.next hv e
  cases n with
  | zero =>
    have b := (mass_limit h a.above).2
    have := h.more hv e
    rw [pow_zero,one_mul] at bound; omega
  | succ n =>
    rw [pow_succ,Nat.mul_assoc] at bound
    exact ⟨Nat.succ_pos _,bound.trans (Nat.mul_le_mul_left _ a.double)⟩

theorem limit (hv : v ∈ F.leaves) (bound : F.I.card ≤ 2^n) :
    F.I.card ≤ 2^n * mass F p v :=
  bound.trans (Nat.le_mul_of_pos_right _ (mass_limit h hv).1)

end Index
end
end GM.Owner

