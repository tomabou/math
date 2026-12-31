import NR53.MirrorGroups
import NR53.WalkRank
import NR53.EvenRank

/-! An isolated principal block of a nonsingular alternating matrix has even order. This is the parity step for the union of all unreleased children. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}

section
variable [Fintype J] {f : J → I}

theorem regular_island (a : Regular K) (v : Function.Injective f)
    (sep : ∀ i j, K i (f j) ≠ 0 → i ∈ Set.range f) :
    Regular (K.submatrix f f) := by
  classical
  intro x g
  let y := ∑ j, x j • axis F (f j)
  have l : K *ᵥ y = 0 := by
    ext i
    dsimp only [y]
    rw [mulVec_sum,Finset.sum_apply]
    have u (j : J) : (K *ᵥ (x j • axis F (f j))) i = K i (f j) * x j := by
      rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
      change x j * (K i ⬝ᵥ axis F (f j)) = _
      rw [dot_axis,mul_comm]
    simp only [u]
    by_cases m : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := m
      exact congrFun g j
    · exact sum_eq_zero (fun j _ => mul_eq_zero_of_left
        (Classical.byContradiction fun h => m (sep i j h)) _)
  have e := a y l
  ext i
  have b := congrFun e (f i)
  dsimp only [y] at b
  rw [Finset.sum_apply,sum_eq_single i] at b
  · simpa [axis] using b
  · intro j _ n
    have p : f i ≠ f j := fun e => n (v e.symm)
    simp [axis,p]
  · simp

theorem even_island (b : Alt K) (a : Regular K) (v : Function.Injective f)
    (sep : ∀ i j, K i (f j) ≠ 0 → i ∈ Set.range f) :
    Even (Fintype.card J) :=
  (regular_island a v sep).even (b.pull f)

end

/-! Separate the start from the test port by an unreached subset. Both ports of any internal selection lie on the same side of the partition. -/
section
variable [Fintype J] {B : Matrix (J × Bool) (J × Bool) F} {c z : J × Bool → F}

def inner (S : J → Prop) : Option ({j // S j} × Bool) → Option (Option (J × Bool))
  | none => none
  | some (j,b) => some (some (j.val,b))

theorem inner_inj (S : J → Prop) : Function.Injective (inner S) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) <;> simp [inner]
  exact fun h z => ⟨Subtype.ext h,z⟩

theorem separated_test (a : Alt B) (S : J → Prop)
    (h : ∀ i, S i.1 → c i = 0) (l : ∀ i, ¬S i.1 → z i = 0)
    (e : ∀ i j, ¬S i.1 → S j.1 → B i j = 0) : ¬Test B c z 0 := by
  classical
  intro b
  have s : ∀ i j, border (border B c) (cons 0 z) i (inner S j) ≠ 0 →
      i ∈ Set.range (inner S) := by
    rintro (_|(_|i)) j d
    · exact ⟨none,rfl⟩
    · cases j with
      | none => exact (d (show -(0:F) = 0 from neg_zero)).elim
      | some p => exact (d (h _ p.1.property)).elim
    · by_cases q : S i.1
      · exact ⟨some (⟨i.1,q⟩,i.2),rfl⟩
      · cases j with
        | none => exact (d (show -z i = 0 by rw [l i q,neg_zero])).elim
        | some p => exact (d (e i _ q p.1.property)).elim
  have v := even_island ((a.border c).border (cons 0 z)) b (inner_inj S) s
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool] at v
  exact Nat.not_even_iff_odd.mpr ⟨Fintype.card {i // S i},by rw [mul_comm]⟩ v

end

/-! A union of entire hubs invisible from the start and with no tight edge to the outside is dark in the final P.4 decomposition. Internal edges of that union are unrestricted. -/
section
open Skew.Hubs Classical Wedge
variable {H : Type} [Fintype U] {B : Family F I U} {A : Hubs B H}
  {E : A.Resolution} {k : H} {S : H → Prop}

structure Island (A : Hubs B H) (S : H → Prop) : Prop where
  invisible : ∀ i, S (A.ofAxis i) → B.c i = 0
  separate : ∀ i j, ¬S (A.ofAxis i) → S (A.ofAxis j) → B.B i j = 0

variable (isl : Island A S)
include isl

theorem Island.blocks (h : S (A.ofAxis i)) : A.Blocks univ B.c (axis F i) := by
  intro T _ b
  let r := A.port T
  let f := fun j : ↥T => S (A.tag j)
  have eq (p : Ports T) : f p.1 ↔ S (A.ofAxis (r p)) := by
    rw [show A.ofAxis (r p) = A.tag p.1 from A.port_tag T p]
  refine separated_test (B.form.pull r) f (c:=B.c ∘ r) (z:=axis F i ∘ r) ?_ ?_ ?_ b
  · exact fun p t => isl.invisible _ ((eq p).mp t)
  · intro p t
    have v : r p ≠ i := fun e => t ((eq p).mpr (by rw [e];exact h))
    simp [axis,v]
  · exact fun p q n u => isl.separate _ _ (mt (eq p).mpr n) ((eq q).mp u)

theorem Island.off (g : Guide E) (h : S (A.ofAxis i)) : ¬g.active i := by
  intro m
  have u := (A.blocks_iff ..).mp (isl.blocks h) _ (g.member m)
  rw [axis_dot] at u
  by_cases e : i = g.point i
  · have l : g.coeff i = 0 := ite_eq_right (fun h => h.2 e)
    simp [Guide.vec,l,axis] at u
  · simp [Guide.vec,axis,e] at u

theorem Island.dark (g : Guide E) (h : S k) : E.dark k := by
  have v := isl.off g (i:=A.hub k) (by rw [A.own]; exact h)
  simp only [Guide.active,Guide.point,A.own] at v
  by_cases f : E.full k
  · have b : A.hub k = g.pin k := by simpa [f] using v
    obtain ⟨j,r⟩ := A.exists_tip k
    have m := isl.off g (i:=A.tip j) (by rw [show A.ofAxis (A.tip j) = k from r];exact h)
    have l := A.diff j
    rw [r,b] at l
    simp [Guide.active,Guide.point,r,f,l] at m
  · simpa [f] using v

end

end NR53.Repair
