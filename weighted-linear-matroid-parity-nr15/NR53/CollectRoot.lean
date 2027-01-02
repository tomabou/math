import NR53.CollectWalk
import NR53.CollectPaid
import NR53.RollLayer

/-! Reconstructing the complete physical array and the postorder archive from the same search stacks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

structure Issued (root : Fin n → Fin n) (π p s : Fin n → ℤ) (L : Set (Fin n))
    (A B : Matrix (Fin n) (Fin n) F) (α : Spin.Structure (Fin n)) (z : Layer F) : Prop extends
    Visible root π p s L A B α where
  length : (extract z).1 = α.nodes
  time : (result z).2 = α.nodes*(2*n+8)+n+3
  stored : ∃ (P : FamilyOut F (Fin n)) (A₀ : Op) (v : Alt B),
    Kept (Branched.orderTag n (extract z)).Known false 0 α π p s P A₀ ∧
    (∀ i j, α.together i j → B i j = 0) ∧ physical (forestForm (matrixForm v) A₀) = A

set_option maxHeartbeats 900000 in
theorem full (r : Binary root) (m : View A root h a B u) (v : Alt B)
    (intra : ∀ i j, a i = a j → B i j = 0) (t : ∀ i, TrueDepth (h i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (d : ∀ i ∉ L, (h i).2.1 = 0)
    (o : ∀ i, s i % 2 = 1) (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k)) :
    ∃ α, Issued root (startPrices h a p) p s L A B α z := by
  have f (k) (_ : k ∈ centers a L) : Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have l : a ⁻¹' centers a L = L := Set.ext fun i =>
    ⟨fun g => (e _).mpr g.1,fun b => ⟨(e _).mp b,m.fixed i⟩⟩
  have c : Covers z a p h (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m.fixed i⟩)
  obtain ⟨j,y₀⟩ := records (b₀:=start z) r o c y (fun k h => m.trees k h.2) f
    (Nat.lt_succ_self _)
  rw [l] at j
  obtain ⟨_,α,P,A₀,len,rfl,b,h₀,k₀,_,s₀⟩ := j
  have g : (extract z).1 = α.nodes := by
    change 0 + α.nodes = (extract z).1 at len
    rwa [zero_add,eq_comm] at len
  have k := k₀ _ (.refl _)
  have h := k.taped.built
  have u₀ := whole m e d h.confined s₀
  have x₀ : physical (forestForm (matrixForm v) A₀) = A := by
    ext i j
    exact (u₀.project h.confined.one _ (Set.mem_univ i) (Set.mem_univ j)).trans
      (restore_entry m intra v _ _)
  refine ⟨α,⟨rfl,b,fun i f => (original_base (t _) (d _ f) _ _ _).symm,P,A₀,v,h,x₀⟩,
    g,?_,P,A₀,v,k,fun _ _ f => intra _ _ (h₀ _ _ f),x₀⟩
  change (result z).2 + 0*(2*n+8) = (extract z).1*(2*n+8)+n+3 at y₀
  simpa [g] using y₀

end NR53.Phys.Reader.Collect
