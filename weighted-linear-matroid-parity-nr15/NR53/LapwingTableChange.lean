import NR53.DunlinAtlasRoot
import NR53.LapwingColumnsRow
import NR53.DunlinRouteInclude
import NR53.UncutBasis
import NR53.LapwingWordMove
import NR53.LapwingOuterSwitch

/-! Store the semantic assertion at the exposed alternating form, before choosing any particular upper factorization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
section
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
open Phys
variable {S₀ : Set (Fin m)} {C X : Matrix (Fin m) (Fin m) F}
  {v : Log F}

def TableRep (o : Atlas F V n r p) (A : Mat F r p) (J : Selection p)
    (τ : Reprice.Task (Ordinary.Name p S) m) (e : Fin m ↪ Fin n)
    (D : V → Act F n) (C : Matrix (Fin m) (Fin m) F) :=
  ∃ M : Form F (Fin m → F), physical M = C ∧
    ∀ E, Tracks e (chain o.base o.lower D o.order) E →
      Branched.Represents A J S (Branched.layout τ)
        ((scalarRow M).comp E.toLinearMap)

theorem row_eq (b : Spin B₀) (one : B₀ 1 = 1) (M : Form F (Fin m → F))
    (E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)) :
    row M B₀ E = (scalarRow (forestForm M B₀)).comp E.toLinearMap := by
  apply LinearMap.ext
  intro x
  exact forestForm_vac M b one (E x)

theorem Atlas.Sound.table (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M) :
    TableRep o A J τ e D (physical (forestForm M B₀)) := by
  obtain ⟨_,b⟩ := u.build
  refine ⟨_,rfl,fun E t => ?_⟩
  rw [← row_eq b.operator b.confined.one]
  exact u.real E t

theorem TableRep.read (u : TableRep o A J τ e D C)
    (b : Spin B₀) (one : B₀ 1 = 1) (eq : physical (forestForm M B₀) = C)
    (t : Tracks e (chain o.base o.lower D o.order) E) :
    Branched.Represents A J S (Branched.layout τ) (row M B₀ E) := by
  obtain ⟨N,h,z⟩ := u
  rw [row_eq b one,Contacts.physical_unique (eq.trans h.symm)]
  exact z E t

end

/-! A linear change fixing every hidden row and column commutes with the complete pending action, including changes of the distinguished pin. -/
section
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}
open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}
variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}
open Phys Branched
variable {Y₀' : (Fin n → F) →ₗ[F] (Fin n → F)}
  {R₀ : Matrix (Fin m) (Fin m) F}

theorem remote_vector (r : Remote G L) (a : Fin n → F) (u : ∀ i ∈ L, a i = 0)
    (x : Ext F (Fin n → F)) :
    G (gen F a * x) = gen F a * G x := by
  have v : a = ∑ i, a i • axis F i := by
    ext k
    exact (embed_at (f:=id) Function.injective_id a k).symm
  rw [v,map_sum,Finset.sum_mul,map_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ L
  · simp [u i h]
  rw [map_smul,smul_mul_assoc,smul_mul_assoc,map_smul]
  exact congrArg (a i • ·) (r i h x)

theorem remote_push (r : Remote G L) (u : WithinAxes G L)
    (same : ∀ i ∈ L, Y₀' (axis F i) = axis F i)
    (out : ∀ i ∉ L, ∀ j ∈ L, Y₀' (axis F i) j = 0) (x : Ext F (Fin n → F)) :
    G (push Y₀' x) = push Y₀' (G x) := by
  suffices t : G.toLinearMap.comp (push Y₀').toLinearMap =
      (push Y₀').toLinearMap.comp G.toLinearMap from LinearMap.congr_fun t x
  apply term_ext
  intro X
  change G (push Y₀' (term F X)) = push Y₀' (G (term F X))
  induction X using WellFounded.induction (measure (fun l : List (Fin n) => l.length)).wf with
  | h X ih =>
    by_cases v : ∀ j ∈ X, j ∈ L
    · have z := term_in (F:=F) v
      rw [z.fixed same,(u (Set.Subset.refl _) z).fixed same]
    push Not at v
    obtain ⟨j,m,z⟩ := v
    have eq := List.perm_cons_erase m
    have l : (X.erase j).length < X.length := by
      have h := eq.length_eq
      rw [List.length_cons] at h
      omega
    obtain ⟨a,b⟩ := term_perm (F:=F) eq
    rw [b,map_smul,map_smul,map_smul,map_smul]
    change a • G (push Y₀' (basisElt F j * term F (X.erase j))) =
      a • push Y₀' (G (basisElt F j * term F (X.erase j)))
    rw [r j z,map_mul (push Y₀'),map_mul (push Y₀'),basisElt,push_gen,remote_vector r _ (out j z),ih _ l]

theorem chain_push (u : ∀ g, Confined (U g) (B.area g)) (d : ∀ g, B.legal g (D g))
    (same : ∀ g ∈ l, ∀ i ∈ B.area g, Y₀' (axis F i) = axis F i)
    (out : ∀ g ∈ l, ∀ i ∉ B.area g, ∀ j ∈ B.area g, Y₀' (axis F i) j = 0)
    (x : Ext F (Fin n → F)) :
    chain B U D l (push Y₀' x) = push Y₀' (chain B U D l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    have h : WithinAxes ((U g).trans ((D g).op (B.axis g))) (B.area g) :=
      (u g).inside.chain (d g).held.stays
    have r : Remote ((U g).trans ((D g).op (B.axis g))) (B.area g) :=
      (u g).remote.chain (d g).held.remote
    rw [chain,LinearEquiv.trans_apply,
      remote_push r h (same g (List.mem_cons_self ..)) (out g (List.mem_cons_self ..)),
      ih (fun k m => same k (List.mem_cons_of_mem _ m))
        (fun k m => out k (List.mem_cons_of_mem _ m))]
    rfl

/-! Extend a linear map along the retained axes and prove commutation at the smaller dimension. -/
def expandedMap (e : Fin m ↪ Fin n) (P : Matrix (Fin m) (Fin m) F) :
    (Fin n → F) →ₗ[F] (Fin n → F) :=
  (incl F e).comp ((colsMap P).comp (Crop.take F e))

theorem expanded_map (e : Fin m ↪ Fin n) (P : Matrix (Fin m) (Fin m) F)
    (x : Ext F (Fin m → F)) :
    push (expandedMap e P) (push (incl F e) x) =
      push (incl F e) (push (colsMap P) x) := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | left a x h =>
    rw [map_mul,map_mul,map_mul,map_mul,h,push_gen,push_gen,push_gen,push_gen]
    simp only [expandedMap,LinearMap.comp_apply,take_incl]

def QuietOn (L : Set (Fin m)) (P : Matrix (Fin m) (Fin m) F) :=
  ∀ i ∈ L, ∀ j, P i j = (1 : Matrix (Fin m) (Fin m) F) i j ∧
    P j i = (1 : Matrix (Fin m) (Fin m) F) j i

theorem Synced.transport (d : Synced e B D c ρ π χ)
    (u : ∀ g, Confined (U g) (B.area g))
    (t : Tracks e (chain B U D l) E)
    (q : QuietOn c.hidden R₀) (z : Ext F (Fin m → F)) :
    E (push (colsMap R₀) z) = push (colsMap R₀) (E z) := by
  have same (g : V) (_ : g ∈ l) (i) (m₀ : i ∈ B.area g) :
      expandedMap e R₀ (axis F i) = axis F i := by
    obtain ⟨_,_,_,r⟩ := d.hit g
    obtain ⟨k,rfl⟩ := r.reach m₀
    have p := q k ((d.hidden k).mpr ⟨g,m₀⟩)
    have eq : R₀ k = axis F k := by
      funext j
      rw [(p j).1,Matrix.one_apply]
      simp [axis,Pi.single_apply,eq_comm]
    rw [expandedMap,LinearMap.comp_apply,LinearMap.comp_apply,take_axis,colsMap_axis R₀ k,eq,incl_axis]
  have out (g : V) (_ : g ∈ l) (i) (a : i ∉ B.area g) (j) (b : j ∈ B.area g) :
      expandedMap e R₀ (axis F i) j = 0 := by
    obtain ⟨_,_,_,r⟩ := d.hit g
    obtain ⟨k,rfl⟩ := r.reach b
    simp only [expandedMap,LinearMap.comp_apply]
    by_cases h : i ∈ Set.range e
    · obtain ⟨w,rfl⟩ := h
      have dif : w ≠ k := fun h => a (h.symm ▸ b)
      rw [take_axis,colsMap_axis R₀ w]
      change Crop.take F e (incl F e (R₀ w)) k = _
      rw [take_incl,(q k ((d.hidden k).mpr ⟨g,b⟩) w).2,Matrix.one_apply,ite_eq_right dif]
    rw [take_out h,map_zero,map_zero]
    rfl
  apply push_injective e
  rw [← t,← expanded_map,chain_push u d.valid same out,t,expanded_map]

end

/-! Normalize visible pairs even with pending lower actions and possibly vanishing vacuum. -/
section
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
open Phys
variable {S₀ : Set (Fin m)} {C X : Matrix (Fin m) (Fin m) F}
  {v : Log F}

theorem pull_columns (M : Form F (Fin m → F)) (X : Matrix (Fin m) (Fin m) F) :
    physical (M.pull (colsMap X)) = Repair.transport X (physical M) := by
  rw [← show Repair.transport (Matrix.of X) (physical M) =
      Repair.transport X (physical M) from rfl,← transport_matrix X (physical M)]
  ext i j
  change M.val (colsMap X (axis F i)) (colsMap X (axis F j)) = _
  rw [colsMap_axis X i,colsMap_axis X j,Contacts.coordinates,transport_entry (T:=X)]

theorem TableRep.change (u : TableRep o A J τ e D C)
    (syn : Synced e o.base D c ρ π χ)
    (v : Repair.Actual.Forest.BasisMove (Branched.layout τ) X)
    (h : QuietOn c.hidden X) :
    TableRep o A J τ e D (Repair.transport X C) := by
  obtain ⟨M,rfl,t⟩ := u
  refine ⟨M.pull (colsMap X),pull_columns _ _,?_⟩
  intro E f
  have a : (scalarRow (M.pull (colsMap X))).comp E.toLinearMap =
      ((scalarRow M).comp E.toLinearMap).comp (push (colsMap X)).toLinearMap := by
    apply LinearMap.ext
    intro y
    change vac ((M.pull (colsMap X)).C (E y)) = vac (M.C (E (push (colsMap X) y)))
    rw [syn.transport o.data.confined f h,M.natural,vac_push]
  rw [a]
  exact v.row (t E f)

end

end NR53.Wedge.Spin.Deferred.Ledger
