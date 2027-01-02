import NR15.Tier.TdJournal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}
open Branched.Rescan.Period

theorem single (c : Serves m root X) (o : ∀ i, s i % 2 = 1)
    (g₀ : ∀ i ∈ L, a i = j) (tree : Tree A root h j L u) (q : Past h π p j L)
    (b : ∀ i ∈ L, (h i).1 = 0) (q₀ : L ⊆ X) (base : ∀ i ∈ L, savedName (h i) (a i).val 0 = (root i).val) :
    Ledger m root a π p s L (leaf F p s j L) A u b₀ b₀ := by
  have l := q.leaf b
  cases tree with
  | node g _ _ w =>
    have t := w.exists_at j g
    rw [(q _ g).1.head.mp (b _ g)] at t
    omega
  | leaf g f y₀ z v =>
    have h₀ : root j = j := by
      have h := base j g
      rw [savedName,y₀ j g,ite_eq_left rfl,g₀ j g] at h
      exact Fin.ext h.symm
    simp only [h₀] at f
    have r : L = part root j := Set.ext f
    rcases c j (q₀ g) h₀ with ⟨i,n,w,y⟩ | ⟨d,α,n,w,y⟩
    · have r₀ := r.trans w
      rw [r₀] at v z l g₀ ⊢
      exact ⟨.refl _,.real (.pair j i),_,_,rfl,rfl,.pair y h₀ w,
        fun _ _ v => (g₀ _ v.1).trans (g₀ _ v.2).symm,fun _ t _ h _ => ⟨t,h⟩,
        fun _ _ => .real (.pair n l o),fun _ _ => Iff.rfl,Samples.flat v z⟩
    have r₀ := r.trans w
    rw [r₀] at v z l g₀ f g ⊢
    exact ⟨.refl _,.cut d α,_,_,rfl,rfl,.cut y g w,
      fun _ _ v => (g₀ _ v.1).trans (g₀ _ v.2).symm,fun _ t _ h _ => ⟨t,h⟩,
      fun _ _ => .cut n g (fun i => (f i).mp) l o,
      fun _ _ => Iff.rfl,Samples.flat v z⟩

theorem quiet (c : Serves m root X) (o : ∀ i, s i % 2 = 1)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, Tree A root h j (part a j) u)
    (q : ∀ j ∈ S, Past h π p j (part a j))
    (e : ∀ i, a i ∈ S → (h i).2.1 = 0) (q₀ : a ⁻¹' S ⊆ X)
    (base : ∀ i, a i ∈ S → savedName (h i) (a i).val 0 = (root i).val) :
    Ledger m root a π p s (a ⁻¹' S) (Join T S) (blocked a A) u b₀ b₀ := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact Ledger.blank
  | @insert i S b _ ih =>
    have l := Set.mem_insert i S
    apply Ledger.next o l ((g _ l).real o)
    · cases g _ l with
      | flat _ t d x =>
        rw [x]
        exact single c o (fun _ d => d) (w _ l) (q _ l) d (fun k h => q₀ (show a k ∈ insert i S by rw [show a k = i from h];exact l))
          (fun k h => base k (by rw [show a k = i from h];exact l))
      | high c _ _ _ _ a₁ =>
        exact False.elim ((a₁.exists_at _ c).ne' (e i (by rw [show a i = i from c];exact l)))
    · rw [Set.insert_sdiff_self_of_notMem b]
      have t {j} (h : j ∈ S) := Set.mem_insert_of_mem i h
      exact ih (fun _ h => g _ (t h)) (fun _ h => w _ (t h)) (fun _ h => q _ (t h))
        (fun _ h => e _ (t h)) (fun _ h => q₀ (t h)) (fun _ h => base _ (t h))


end Release
end NR53.Repair.Actual.Middle.Veil
