import NR53.BranchOrderPrefix

/-! An address in the entry forest is preserved by resizing and descends by one on an opening. This does not require an upper bound on the number of stops. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.BranchOrder
open Finset Front Bands Packing
variable {F : Type} [Field F] {n m d t r s b : ℕ}
  {γ : Fin n → Bool} {h : Fin n → Pile F} {L : Set (Fin n)}
  {i j k : Fin n} {x : Cabinet F} {I : Type*} {T : I → ℝ}
variable {u v z : Path F}
variable [DecidableEq F]
variable {A : I → Chart F} {a : Chart F} {D R : I → ℕ}

structure Remains (x : Cabinet F) (h : Fin n → Pile F) (L : Set (Fin n)) (k : Fin n)
    (d : ℕ) : Prop where
  node : Stem x L d k
  length : ∀ i ∈ L, height (path x i) = d + (h i).2.1
  cells : ∀ i ∈ L, (path x i).2.2.2 = (h i).2.2

theorem initial (x : Cabinet F) (i : Fin n) :
    Remains x (piles n x) {j | currentPin n x j = currentPin n x i} (currentPin n x i) 0 := by
  refine ⟨?_,fun j _ => (Nat.zero_add _).symm,fun _ _ => rfl⟩
  intro j
  simp [path,label,Fin.ext_iff]

theorem Remains.resize {f : Fin n → Pile F} (z : Remains x h L k d)
    (q : ∀ i ∈ L, (f i).2 = (h i).2) : Remains x f L k d := by
  refine ⟨z.node,fun i u => ?_,fun i u => ?_⟩
  · rw [q _ u,z.length _ u]
  rw [q _ u,z.cells _ u]

theorem Remains.top (z : Remains x h L k d) (e : i ∈ L) :
    label (path x i) (d+1) = (Pile.top (h i)).2.1 := by
  have q := z.length i e
  simp only [label,Nat.succ_ne_zero,↓reduceIte,q,z.cells i e]
  rw [show d+(h i).2.1 - (d+1) = (h i).2.1-1 by omega];rfl

theorem Remains.opened (z : Remains x h L k d) (a : Bands.Ordered n x)
    (b : ∀ i ∈ L, 0 < (h i).2.1) {j : Fin n} (l : (childAt h L j).Nonempty) :
    Remains x (lower h) (childAt h L j) j (d+1) := by
  refine ⟨?_,?_,fun i e => z.cells i e.1⟩
  · intro i
    constructor
    · intro e
      rw [z.length i e.1,z.top e.1]
      exact ⟨Nat.add_le_add_left (b i e.1) _,e.2⟩
    rintro ⟨e,f⟩
    obtain ⟨r,g⟩ := l
    have q : together (path x r) (path x i) (d+1) :=
      ⟨by rw [z.length _ g.1];exact Nat.add_le_add_left (b _ g.1) _,e,
        (z.top g.1).trans (g.2.trans f.symm)⟩
    have m := member z.node g.1 (coherent a _ _ _ q _ (Nat.le_succ _))
    exact ⟨m,(z.top m).symm.trans f⟩
  intro i e
  have := b i e.1
  rw [z.length _ e.1]
  change d + (h i).2.1 = d+1 + ((h i).2.1-1)
  omega

end NR53.Phys.BranchOrder
