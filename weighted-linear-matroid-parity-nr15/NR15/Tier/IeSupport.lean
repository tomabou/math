import NR15.Tier.HdCrown
import NR53.RootMinor
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double.Roof
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover Substitute.Pool
variable {F U H : Type} [Field F] {N p : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H} {T : Finset U}
  {π σ : Fin N → ℤ} {Q : H → Tagged F (Fin N) (Fin p)}
  {B : H → Set (Fin p)} {cost : Fin p → ℤ} {J : Finset (Fin p)}
  {A : Form F (Fin N → F)} {Z : Finset (Fin N)}

variable {w b : ℤ} {x y : Ext F (Fin N → F)}

theorem footprint (q : Use Q S J w b x y)
    (u : ∀ i ∈ S, UnitAtEmpty (Q i))
    (a : ∀ i ∈ S, Recover.Priced (Q i) (B i) cost)
    (d : S.PairwiseDisjoint B)
    (e : ∀ i ∈ S, Realizes π σ (forget (Q i)) (virtuals R i)) :
    ∃ V : Finset H, (↑V : Set H) ⊆ S ∧ V.card ≤ J.card ∧ y ∈ blends F (virtuals R) (↑V) := by
  classical
  induction q with
  | empty => exact ⟨∅,by simp,le_rfl,(Mix.empty _).member⟩
  | @take S k w b u₀ d₀ x y z o J K m h q ih =>
    obtain ⟨L,l,t,r⟩ := ih (fun i n => u i n.1) (fun i n => a i n.1)
      (fun i p j q => d p.1 q.1) (fun i n => e i n.1)
    by_cases g : J = ∅
    · subst J
      rw [u k m h,one_mul,empty_union]
      exact ⟨L,l.trans Set.sdiff_subset,t,r⟩
    have s : k ∉ L := fun n => (l n).2 rfl
    have w₁ := q.priced (fun i n => a i n.1) (fun i p j q => d p.1 q.1)
    have p : Disjoint J K := by
      apply disjoint_left.mpr
      intro i g h'
      obtain ⟨j,f,q'⟩ := w₁.1 i h'
      exact Set.disjoint_left.mp (d f.1 m (fun h => f.2 h)) q' ((a k m h).1 g)
    refine ⟨Insert.insert k L,?_,?_,mul_blends (h:=k) (mem_insert_self _ _) ?_ ?_⟩
    · rw [coe_insert]
      exact Set.insert_subset m (l.trans Set.sdiff_subset)
    · rw [card_insert_of_notMem s,card_union_of_disjoint p]
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr g)
      omega
    · rw [← (e _ m).span]
      exact Submodule.subset_span ⟨w,b,x,⟨J,h⟩⟩
    have v : ((Insert.insert k L : Finset H) : Set H) \ {k} = (L : Set H) := by
      ext i
      by_cases c : i = k
      · subst i; simp [s]
      simp [c]
    rw [v]
    exact r

theorem justification [Fintype U] {v : Labels.Return F}
    (q : Groups.Result Q S Z π σ A cost v)
    (r : Groups.Prices R S π σ A Q cost B)
    (u : ∀ i ∈ S, UnitAtEmpty (Q i))
    (e : ∀ i ∈ S, Realizes π σ (forget (Q i)) (virtuals R i)) :
    ∃ T, Wedge.confined R S T ∧ invertible R Z T ∧ T.card ≤ (Substitute.Pool.chosen p v.2.2).card := by
  classical
  obtain ⟨x,y,h,a⟩ := q.2
  obtain ⟨V,d,l,f⟩ := footprint h u r.fees r.dis e
  have g : testAxes (matrixForm D.form) Z y ≠ 0 := by
    have z := (((fixed_grade π σ Z).product (h.join.bound e).1).contract r.eq).scalar.2
    change vac ((matrixForm D.form).C (fixedAxes F Z*y)) ≠ 0
    rw [z,add_neg_cancel,ite_eq_left rfl]
    exact a
  obtain ⟨T,m,k⟩ := (virtual_sets R (↑V) Z).mp (Wedge.realizes f g)
  refine ⟨T,fun i b => d (m i b),k,le_trans ?_ l⟩
  let j : ↥T → ↥V := fun i => ⟨_,m _ i.property⟩
  have b : Function.Injective j := fun _ _ h =>
    distinct_tag (Groups.port_inj k) (congrArg Subtype.val h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ b

end NR53.Recovery.Book.Double.Roof
