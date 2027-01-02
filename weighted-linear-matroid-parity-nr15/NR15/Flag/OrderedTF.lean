import NR15.Flag.OrderedQuery
import NR15.Flag.OrderedRank
import NR15.Root.FullPost

/-! Adapter for the scalar transfer procedure at the root. Dependent
rows, if present in its internal sequence, can be dropped. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I V A : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]
  {h : I → I} {ρ : I → ℕ} {w : Sequence I F}
  {R : Menu I F} {rel : A → A → Prop} {raw : A → V}
  {embed : (I → F) →ₗ[F] V} {encode : A → Finset I}
  {x : Dual F V} {i j : Fin w.length}

def read (embed : (I → F) →ₗ[F] V) (w : Sequence I F) (i : Fin w.length) :=
  embed (w.get i).1

def kept (embed : (I → F) →ₗ[F] V) (w : Sequence I F) := greedy F (read embed w) id
abbrev Index (embed : (I → F) →ₗ[F] V) (w : Sequence I F) := ↥(kept embed w)
def cols (embed : (I → F) →ₗ[F] V) (w : Sequence I F) :=
  read embed w ∘ (Subtype.val : Index embed w → Fin w.length)
def rank (embed : (I → F) →ₗ[F] V) (w : Sequence I F) :=
  reverse (Subtype.val : Index embed w → Fin w.length)

theorem split (i : Fin w.length) :
    w = w.take i.val ++ w.get i :: w.drop (i.val+1) := by
  have e := List.take_append_drop i.val w
  rw [List.drop_eq_getElem_cons i.isLt] at e
  exact e.symm

theorem copied : Copy F (read embed w) id (cols embed w) :=
  fun i => ⟨1,one_ne_zero,by
    rw [one_smul]
    change read embed w i.val - read embed w i.val ∈ _
    rw [sub_self]
    exact zero_mem _⟩

theorem quiet {b : Index embed w} (q : Quiet (cols embed w) (rank embed w) b x)
    (e : i < b.val) : x (read embed w i) = 0 := by
  exact copied.complete (LinearMap.ker x) (fits:=fun j => j < b.val)
    (fun _ _ z m => lt_trans z m)
    (fun _ p => q _ (reverse_lt.mpr p)) i e

def test (embed : (I → F) →ₗ[F] V) (x : Dual F V) :=
  (dotProductEquiv F I).symm (x.comp embed)
theorem pair (y : I → F) : test embed x ⬝ᵥ y = x (embed y) := by
  rw [test,← dotProductEquiv_apply_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem first {b : Index embed w} (q : Quiet (cols embed w) (rank embed w) b x) :
    Lost (test embed x) (w.take b.val.val) := by
  intro v t
  obtain ⟨j,p,rfl⟩ := List.mem_take_iff_getElem.mp t
  rw [pair]
  exact quiet (i:=⟨j,lt_of_lt_of_le p (min_le_right ..)⟩) q
    (show j < b.val.val from lt_of_lt_of_le p (min_le_left ..))

theorem lost (q : ∀ b, x (cols embed w b) = 0) : Lost (test embed x) w := by
  intro v t
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp t
  rw [pair]
  exact copied.complete (LinearMap.ker x) (fits:=fun _ => True)
    (fun _ _ _ _ => trivial) (fun b _ => q b) j trivial

end NR15.Flag.Ordered.TF
