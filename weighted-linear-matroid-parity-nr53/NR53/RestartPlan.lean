import NR53.RestartNames

/-! Mathematical interface between the reindexed archive and the next ordinary search. Auxiliary pairs have no records and never contribute a nonzero dummy row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

section

abbrev topForm (H : Form F (Fin n → F))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :=
  Spin.physical (Spin.forestForm H A₀)

structure Design (τ : Reprice.Task (Ordinary.Name p S) n) (x : Refill.File F)
    (α : Spin.Structure (Fin n)) (q : Fin n → ℤ) (P₀ : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (H : Form F (Fin n → F)) : Prop where
  size : x.width = n
  small : x.rows ≤ n
  area : α.zone = realm τ
  label : ∀ i, x.root i.val = (Recording.label τ i).val
  order : Orders x true 0 α (leafFees n x.table) q (tones n x.rows) P₀ A₀
  pairs : α.Pairs (realPair τ)
  even : α.EvenFees (leafFees n x.table)
  count : x.count = α.nodes
  next : StoredAt n x.rows x.blocks x.count Set.univ H
  outside : ∀ i ∉ realm τ, q i = x.table.2 i.val
  legal : Wedge.Legal q (tones n x.rows) H
  blank : Spin.Blank α H
  silent : IsolatedRows (Spin.physical H) (dummyRow τ)
  quiet : ∀ i, dummyRow τ i → q i = 0
  evenUnit : ∀ a, q (Units τ a) % 2 = 0
  light : ∀ a, (Units τ a).val < x.rows

namespace Design
variable (u : Design τ x α q P₀ A₀ H)
include u

theorem built : Spin.Built true α (leafFees n x.table) q (tones n x.rows) P₀ A₀ :=
  u.order.kept.taped.built

theorem tops : ∃ f G, Tops x (topForm H A₀) (Recording.label τ) (leafFees n x.table) q
    x.count α A₀ P₀ f G :=
  Refill.complete u.order (Reader.binary τ) u.label (pair_labels u.pairs) u.even
    (fun _ _ => rfl) (fun _ _ => rfl) u.count u.blank

theorem external_cell (e : i ∉ realm τ) : x.cell i.val x.count = x.seed i.val := by
  have h := u.order.kept.taped.span
  rw [Nat.zero_add,← u.count,u.area] at h
  exact Refill.after h (Nat.zero_le _) e

theorem external_pile (e : i ∉ realm τ) : x.pile n x.count i = blankPile F := by
  rw [Refill.File.pile,u.external_cell e]
  rfl

theorem external_price (e : i ∉ realm τ) :
    Live x n x.count i (Recording.label τ i) (q i) := by
  rw [u.outside _ e]
  constructor
  · rw [u.external_cell e]
    exact u.label _
  rw [Refill.File.price,u.external_cell e]
  rfl

theorem top_zero (h : dummyRow τ i) (e : k ∉ realm τ) : topForm H A₀ i k = 0 := by
  have y : i ∉ α.zone := by rw [u.area]; exact fun z => real_active τ z h
  rw [← u.area] at e
  exact (Spin.forest_outside H u.built.operator u.built.confined y e).trans (u.silent i h k)

theorem top_blank (a : ↥S) (h : i = Units τ a ∨ i = gate τ a)
    (e : k = Units τ a ∨ k = gate τ a) : topForm H A₀ i k = 0 := by
  rcases h with rfl|rfl <;> rcases e with rfl|rfl
  · exact (Spin.forestForm H A₀).alt _
  · change (Spin.forestForm H A₀).val (axis F _) (axis F _) = _
    rw [Form.skew]
    exact (congrArg Neg.neg (u.top_zero ⟨_,rfl⟩ (unit_out τ a))).trans neg_zero
  · exact u.top_zero ⟨_,rfl⟩ (unit_out _ _)
  · exact u.top_zero ⟨_,rfl⟩ (gate_out _ _)

theorem free (e : i ∉ realm τ) (k : Fin n) :
    topForm H A₀ i k = Spin.mat A₀ (axis F i) ⬝ᵥ Spin.physical H *ᵥ Spin.mat A₀ (axis F k) := by
  rw [← u.area] at e
  rw [topForm,Spin.forest_step _ u.built.operator u.built.confined.one]
  change Spin.physical (Spin.form A₀) i k + H.val (Spin.mat A₀ (axis F i)) (Spin.mat A₀ (axis F k)) = _
  rw [u.built.confined.off e,zero_add]
  exact congrArg (fun X : Form F (Fin n → F) =>
    X.val (Spin.mat A₀ (axis F i)) (Spin.mat A₀ (axis F k))) (matrix_read H).symm
end Design

end

/-! Translate between arbitrary choices of true input pairs and ordered picks of the postorder expression. Reversals and permutations preserve the sum of the input fees. -/
section
variable {X Y : List (Fin n)} {V : Selection p}

theorem cycles (a : α.Pairs (realPair τ)) (V : Selection p) :
    α.Closed ((layout τ).order V) := by
  induction α with
  | void => trivial
  | pair j i =>
    obtain ⟨k,rfl,rfl⟩ := (show realPair τ j i from a)
    rw [Spin.Structure.Closed,from_leg,from_leg]
    simp
  | merge _ _ v y => exact ⟨v a.1,y a.2⟩
  | stretchBy _ _ e => exact e a

theorem chosen (a : α.Pairs (realPair τ)) (x : Spin.Pick α X) :
    ∃ V, ∀ i, i ∈ X ↔ i ∈ (layout τ).order V := by
  induction x with
  | void | empty => exact ⟨∅,fun _ => by rw [from_leg];simp⟩
  | @full j i =>
    obtain ⟨k,rfl,rfl⟩ := (show realPair τ j i from a)
    refine ⟨{k},fun y => ?_⟩
    rw [from_leg]
    simp only [List.mem_cons,List.not_mem_nil,or_false,mem_singleton,exists_eq_left]
    exact ⟨by rintro (rfl|rfl) <;> simp,fun h => (τ.pairs y h).symm⟩
  | both _ _ u v =>
    obtain ⟨P,k⟩ := u a.1
    obtain ⟨Q,y⟩ := v a.2
    refine ⟨P ∪ Q,fun i => ?_⟩
    rw [List.mem_append,k i,y i,from_leg,from_leg,from_leg]
    simp only [mem_union]
    grind
  | high _ h => exact h a

theorem Design.perm (z : Design τ x α q P₀ A₀ H) (m : Spin.Pick α X) :
    ∃ V, X.Perm ((layout τ).order V) := by
  obtain ⟨W,y⟩ := chosen z.pairs m
  exact ⟨W,(List.perm_ext_iff_of_nodup (z.built.distinct m)
    (Spin.legs_nodup (layout τ).pair (nodup_toList _) W)).mpr y⟩

theorem Design.ordered (z : Design τ x α q P₀ A₀ H) (W : Selection p) :
    ∃ X, Spin.Pick α X ∧ X.Perm ((layout τ).order W) :=
  z.built.ordered (cycles z.pairs _) (Spin.legs_nodup (layout τ).pair (nodup_toList _) _)
    (Aligned.real ⟨z.area,cycles z.pairs⟩ W)

theorem cost_perm (a : Rates (layout τ) J w L π) (e : X.Perm ((layout τ).order V)) :
    Wedge.weight π X = 2*(cost w (J ∆ V) - cost w J) :=
  (List.Perm.sum_eq (e.map π)).trans ((a.fee _).trans (fee_sum _))

theorem cuts (τ : Reprice.Task (Ordinary.Name p S) n) (T : Selection r) :
    axes (mate τ) (gate τ) T = (layout τ).removed T := by
  ext i
  rw [member,← mem_toList,← Layout.cuts,(layout τ).single]
  simp only [mate_gate]
  rfl

end

end NR53.Branched.Restart
