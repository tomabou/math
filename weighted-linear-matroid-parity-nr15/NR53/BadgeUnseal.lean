import NR53.Badge

/-! When a price interval ends, descend to the original saved labelled children. The exterior preimage law also survives an arbitrary change in all outside rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {α : Fin n → L → Prop} {X : Set (Fin n)} {q : Tagged F (Fin n) L}
variable {v v' : Inventory F L n}

structure Contents (α : Fin n → L → Prop) (v : Inventory F L n)
    (s : Fin n → ℤ) (j : Fin n) (X : Set (Fin n)) (q : Tagged F (Fin n) L)
    (d : Plate F n) (G : Fin n → Tagged F (Fin n) L) : Prop where
  lower : ∀ k ∈ centers d.pin X, Badge α v s d.price d.old k (d.cell k) (G k)
  cover : ∀ k ∈ centers d.pin X, forget (G k) = d.parts k
  back : Takes (Use G (centers d.pin X)) q (d.expose j)

theorem Badge.unseal (e : Badge α v s p h j X q) (b : 0 < (h j).1)
    (z : ∀ i ∈ X, r i = stretch p j (-((h j).1:ℤ)) i)
    (u : ∀ i ∈ X, (h i).2 = (h' i).2) :
    ∃ d G, Unseals s r h' j X (forget q) d ∧ Contents α v s j X q d G := by
  cases e with
  | leaf f _ t => exact (b.ne' (t j f)).elim
  | @high _ _ _ _ _ d a G f m t l y w g h k p₀ c _ x =>
    have eq (i) (a : i ∈ X) : r i = d.price i := by
      rw [z i a,l j f,stretch,y i a,stretch]
      split <;> omega
    refine ⟨d,G,⟨f,w.change (fun i v => Or.inl (u i v)),g,eq,?_,?_⟩,h,k,x⟩
    · intro i v;rw [← k i v];exact (h i v).shelf
    · apply real_at (c 1 (by decide)) p₀ f
      intro i v; simp [stretch,eq i v]

end NR53.Phys
