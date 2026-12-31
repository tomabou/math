import NR53.TieLabMidPartialReplay
import NR53.TieLabIssued
import NR53.TieLabBlockRaw

/-! The emitted operator agrees with the stored linear map on every coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.ByOwner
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

theorem sampled_map (e : Samples Set.univ A₀ (fun i => M (axis F i)) B) (t : A₀ 1 = 1) :
    mat A₀ = M := by
  apply LinearMap.ext
  intro x
  rw [← columns x,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  apply congrArg (fun v => x i • v)
  change (vac (A₀ 1))⁻¹ • firstVec (A₀ (basisElt F i)) = _
  rw [t,e.axis_at i (Set.mem_univ _),map_one,inv_one,one_smul,first_atom]

/-! The ordinary extraction carries a witness for the physical map on all labels, including the protected labels. -/
set_option maxHeartbeats 900000 in
theorem sample_full [NeZero n] (r : Binary root) (m : View A root h a B (fun i => M (axis F i))) (v : Alt B)
    (intra : ∀ i j, a i = a j → B i j = 0) (t : ∀ i, TrueDepth (h i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (d : ∀ i ∉ L, (h i).2.1 = 0)
    (o : ∀ i, s i % 2 = 1) (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k)) :
    ∃ α P A₀, (extract z).1 = α.nodes ∧ α.zone = L ∧ respects root α ∧
      (∀ i j, α.together i j → a i = a j) ∧ (∀ i ∈ L, ∀ j ∈ L, a i = a j → α.together i j) ∧
      Kept (Branched.orderTag n (extract z)).Known false 0 α (startPrices h a p) p s P A₀ ∧
      mat A₀ = M ∧ physical (forestForm (matrixForm v) A₀) = A ∧
      Repair.Actual.Forest.RawAt α A₀ A := by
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
  obtain ⟨_,α,P,A₀,len,rfl,b,h₀,h₁,k₀,_,s₀⟩ := j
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
  refine ⟨α,P,A₀,g,rfl,b,h₀,h₁,k,sampled_map u₀ h.confined.one,x₀,?_⟩
  have w : Blank α (matrixForm v) :=
    fun i j y => by rw [matrix_at];exact intra _ _ (h₀ _ _ y)
  rw [← x₀]
  exact Repair.Actual.Forest.rawAt h w

end NR53.Phys.Reader.Collect.ByOwner
