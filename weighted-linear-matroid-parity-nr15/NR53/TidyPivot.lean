import NR53.TidyTree
import NR53.TidyWord
import NR53.PivotColor
import NR53.TidyPrice

/-! Reinstating the leaf order of any closed physical subset without choosing or dropping a pair. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}

section

omit [Fintype I] [DecidableEq I] in
theorem Structure.Closed.choose (m : α.Closed Z) :
    ∃ X, Pick α X ∧ ∀ i, i ∈ X ↔ i ∈ α.zone ∧ i ∈ Z := by
  induction α with
  | void => exact ⟨[],.void,by simp [zone]⟩
  | pair j i =>
    rw [Closed] at m
    by_cases d : i ∈ Z
    · refine ⟨_,.full,?_⟩
      intro k
      simp only [List.mem_cons,List.not_mem_nil,or_false,zone,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨fun n => ⟨n,by rcases n with rfl|rfl;exact m.mpr d;exact d⟩,And.left⟩
    · refine ⟨_,.empty,?_⟩
      intro k
      simp only [List.not_mem_nil,false_iff,zone,Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro ⟨rfl|rfl,h⟩
      · exact d (m.mp h)
      · exact d h
  | merge a b ih ik =>
    rw [Closed] at m
    obtain ⟨X,h,g⟩ := ih m.1
    obtain ⟨Y,u,v⟩ := ik m.2
    exact ⟨_,.both h u,fun i => by simp only [List.mem_append,g,v,zone,Set.mem_union,or_and_right]⟩
  | stretchBy _ _ a =>
    obtain ⟨X,h,g⟩ := a m
    exact ⟨_,.high h,g⟩

theorem Built.distinct (g : Built r α π p s P₀ A₀) (m : Pick α X) : X.Nodup := by
  induction g generalizing X with
  | void => cases m;exact .nil
  | pair n _ _ => cases m <;> simp [n.symm]
  | merge _ _ d ih ik =>
    cases m with
    | both a b =>
      exact List.nodup_append.mpr ⟨ih a,ik b,fun i h j u e =>
        Set.disjoint_left.mp d (a.belongs i h) (e.symm ▸ b.belongs j u)⟩
  | raise _ _ _ _ _ _ _ _ _ ih => cases m with | high h => exact ih h
  | adjust _ _ _ ih => exact ih m

theorem Built.ordered (g : Built r α π p s P₀ A₀) (m : α.Closed Z) (n : Z.Nodup)
    (v : ∀ i ∈ Z, i ∈ α.zone) : ∃ X, Pick α X ∧ X.Perm Z := by
  obtain ⟨X,h,b⟩ := m.choose
  refine ⟨_,h,(List.perm_ext_iff_of_nodup (g.distinct h) n).mpr ?_⟩
  intro i
  rw [b]
  exact ⟨And.right,fun e => ⟨v i e,e⟩⟩

end

/-! The pivot equations and nonsingularity depend only on the set of physical axes. The edge dictionary may serialize them in any order. -/
section
variable {Dₐ Dᵦ : Matrix I I F}

theorem Equations.same_set (h : Equations Dₐ Dᵦ X)
    (g : ∀ i, i ∈ X ↔ i ∈ Y) : Equations Dₐ Dᵦ Y := by
  intro i j
  simpa only [g] using h i j

theorem Principal.reorder (h : Principal X Dₐ Dᵦ) (a : Alt Dₐ) (d : X.Nodup)
    (m : Regular (corner Dₐ X)) (g : X.Perm Y) :
    Regular (corner Dₐ Y) ∧ Principal Y Dₐ Dᵦ := by
  have u := (h.equations a d m).same_set (Y:=Y) (fun _ => g.mem_iff)
  exact ⟨u.regular,u.principal a⟩

theorem regular_reorder (h : Regular (corner (physical K) X)) (d : X.Nodup) (g : X.Perm Y) :
    Regular (corner (physical K) Y) := by
  obtain ⟨_,_,_,v,_⟩ := root d h
  exact (v.reorder (K.table_alt _) d h g).1

theorem assembled_regular (c : Built r α π p s P₀ A₀)
    (n : X.Nodup) (n₀ : W.Nodup) (u : ∀ i ∈ W, i ∉ α.zone)
    (g : ∀ i ∈ X, i ∈ α.zone)
    (d : Regular (corner (physical (forestForm A A₀)) (X++W))) :
    vac (A.C (term F W.reverse * A₀ (term F X.reverse))) ≠ 0 := by
  have k := (criterion (append_outside g n n₀ u)).mpr d
  have e : OnAxes α.zoneᶜ (term F W.reverse) :=
    term_in (fun i h => u i (List.mem_reverse.mp h))
  rwa [rootFlip,LinearEquiv.trans_apply,pairing_apply,← forestForm_vac A c.operator c.confined.one,
    inverse,from_empty (List.nodup_reverse.mpr (append_outside g n n₀ u)),List.reverse_append,
    show term F (W.reverse++X.reverse) = _ from word_append _ _ _,c.confined.remote.product e] at k

end

end Spin

end NR53.Wedge
