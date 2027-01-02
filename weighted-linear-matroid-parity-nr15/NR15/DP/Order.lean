import NR15.DP.Split

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

/-- Compare two position sets from the last row down. This definition is
used only in proofs. No number encoding a set enters the program. -/
def Covers (P Q : Finset ℕ) : Prop :=
  ∀ i ∈ Q, i ∉ P → ∃ j ∈ P, j ∉ Q ∧ i < j

theorem Covers.refl (P : Finset ℕ) : Covers P P := fun _ h g => False.elim (g h)

theorem Covers.anti (h : Covers P Q) (k : Covers Q P) : P = Q := by
  by_contra e
  let D := P \ Q ∪ Q \ P
  have nd : D.Nonempty := by
    by_contra f
    apply e
    exact Subset.antisymm
      (fun i hi => by_contra fun q => f ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,q⟩)⟩)
      (fun i hi => by_contra fun q => f ⟨i,mem_union_right _ (mem_sdiff.mpr ⟨hi,q⟩)⟩)
  rcases mem_union.mp (D.max'_mem nd) with a | a
  · obtain ⟨j,u,v,w⟩ := k _ (mem_sdiff.mp a).1 (mem_sdiff.mp a).2
    exact w.not_ge (D.le_max' j (mem_union_right _ (mem_sdiff.mpr ⟨u,v⟩)))
  obtain ⟨j,u,v,w⟩ := h _ (mem_sdiff.mp a).1 (mem_sdiff.mp a).2
  exact w.not_ge (D.le_max' j (mem_union_left _ (mem_sdiff.mpr ⟨u,v⟩)))

theorem Covers.split (h : Covers (P \ D) (Q \ D)) (k : Covers (P ∩ D) (Q ∩ D)) :
    Covers P Q := by
  intro i hi ni
  by_cases u : i ∈ D
  · obtain ⟨j,w,z,t⟩ := k i (mem_inter.mpr ⟨hi,u⟩) (fun e => ni (mem_inter.mp e).1)
    exact ⟨j,(mem_inter.mp w).1,fun e => z (mem_inter.mpr ⟨e,(mem_inter.mp w).2⟩),t⟩
  obtain ⟨j,w,z,t⟩ := h i (mem_sdiff.mpr ⟨hi,u⟩) (fun e => ni (mem_sdiff.mp e).1)
  exact ⟨j,(mem_sdiff.mp w).1,fun e => z (mem_sdiff.mpr ⟨e,(mem_sdiff.mp w).2⟩),t⟩

theorem Covers.first (hi : i ∈ P) (hq : i ∉ Q) (leq : ∀ j ∈ Q, j < i) : Covers P Q :=
  fun j hj _ => ⟨i,hi,hq,leq j hj⟩

theorem Covers.insert (h : Covers P (Q.erase i)) (np : i ∉ P) :
    Covers (insert i P) Q := by
  intro j hj n
  obtain ⟨k,hk,nk,l⟩ := h j (mem_erase.mpr ⟨fun e => n (mem_insert.mpr (Or.inl e)),hj⟩)
    (fun a => n (mem_insert_of_mem a))
  exact ⟨k,mem_insert_of_mem hk,fun g => nk (mem_erase.mpr ⟨fun e => np (e ▸ hk),g⟩),l⟩

structure Best (R : Finset ℕ) (p : Finset ℕ → Prop) (P : Finset ℕ) : Prop where
  sub : P ⊆ R
  ok : p P
  top : ∀ Q ⊆ R, p Q → Covers P Q

variable {p q : Finset ℕ → Prop}

theorem Best.unique (h : Best R p P) (k : Best R p Q) : P = Q :=
  (h.top Q k.sub k.ok).anti (k.top P h.sub h.ok)

theorem Best.transfer (h : Best R p P) (e : ∀ Q ⊆ R, p Q ↔ q Q) : Best R q P :=
  ⟨h.sub,(e _ h.sub).mp h.ok,fun Q g z => h.top Q g ((e _ g).mpr z)⟩

theorem Best.join (h : Best (R \ D) p P) (k : Best D q Q) (dr : D ⊆ R)
    {m : Finset ℕ → Prop} (iff : ∀ X ⊆ R, m X ↔ p (X \ D) ∧ q (X ∩ D)) :
    Best R m (P ∪ Q) := by
  have sub : P ∪ Q ⊆ R := union_subset (h.sub.trans sdiff_subset) (k.sub.trans dr)
  have x : (P ∪ Q) \ D = P := by
    ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun e => e.1.resolve_right (fun f => e.2 (k.sub f)),
      fun g => ⟨Or.inl g,(mem_sdiff.mp (h.sub g)).2⟩⟩
  have y : (P ∪ Q) ∩ D = Q := by
    ext i
    rw [mem_inter,mem_union]
    exact ⟨fun e => e.1.resolve_left (fun f => (mem_sdiff.mp (h.sub f)).2 e.2),
      fun g => ⟨Or.inr g,k.sub g⟩⟩
  refine ⟨sub,(iff _ sub).mpr (by rw [x,y]; exact ⟨h.ok,k.ok⟩),?_⟩
  intro T ht g
  obtain ⟨u,v⟩ := (iff _ ht).mp g
  apply Covers.split (D:=D)
  · rw [x]
    exact h.top _ (sdiff_subset_sdiff ht (Subset.refl _)) u
  · rw [y]
    exact k.top _ inter_subset_right v

theorem restore (dv : D ⊆ V) (dr : D ⊆ R)
    (k : Bound R D A θ f) (u : Line R D θ a t)
    (h : Best (R \ D) (Pair V A θ b) P)
    (w : Best D (Inside A f a t) Q) :
    Best R (Pair V A a b) (P ∪ Q) :=
  h.join w dr fun _ pr => pair_split pr dv k u

end NR15.DP
