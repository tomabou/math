import NR15.Flag.StrokeTiming
import NR15.Flag.BriefRecover
import NR53.DunlinSeenPrice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open Finset NR53 NR53.Branched NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Front
open scoped Classical
variable {I : Type} {M t k : ℕ} {X Y : I → I → ℤ → Prop}
    {u : I → ℕ} {i j : I} {q : ℤ}

variable {F : Type} [Field F] [DecidableEq F] {r p n h h' : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {L' : Prices r h'}
    {X₀ : ↥S → ↥S → ℤ → Prop} {z : ↥S → ℕ}
    {i₀ j₀ : ↥S} {M₀ : ℕ} {y : ↥S → Bool × ℤ}

open NR53.Branched.Restart
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {a : Reprice.Task (Ordinary.Name p S₀) n}
    {x : Depot F} {s : S ⊆ S₀} {d₁ d₂ : ↥S₀} {m : Fin n}
    {b : Mem ℕ} {live : Mem Bool} {C : Finset (Fin n)}

open NR53.Branched.Rescan.Period.Bound

open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
variable {U' H' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' H'}
    {P' : H' → FamilyOut F (Fin n)}
    {c : Upper (Fin n)} {ρ : Fin n → Fin n} {π τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ : ℤ}

def cuts (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (T : Selection r) :=
  ((Branched.layout a).restrict s).removed T

def due (x : Depot F) (t : ℕ) (Z : Finset (Fin n)) :=
  -∑ i ∈ Z, (x.1.1.2 i.val - (t:ℤ))

def Exact (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (x : Depot F) (t : ℕ)
    (R : Hubs D H) (P : H → FamilyOut F (Fin n)) :=
  ∀ T, T ⊆ S →
    (pays a R P (cuts a s T) (due x t (cuts a s T)) ↔
      Brief.realized A w T (2*cost w J + due x t (cuts a s T)))

theorem cut_eq (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (T : Selection r) :
    cuts a s T = axes (mate a) (port a s) T := by
  rw [Branched.axes,show (fun i => mate a (port a s i)) = unit a s from funext (mates a s)]
  rfl

theorem cut_single (v : m ∈ cuts a s T) :
    ∃ i, i.val ∉ T ∧ unit a s i = m := by
  exact ((Branched.layout a).restrict s).single.mp (by rw [Layout.cuts,mem_toList];exact v)

theorem cut_pair (d : S \ T = {i₀.val,j₀.val}) :
    cuts a s T = {unit a s i₀,unit a s j₀} := by
  rw [cut_eq,two_axes d,mates,mates]

theorem Exact.verify
    (source : History (Nested.mates ((Branched.layout a).restrict s)) k c ρ π σ E η δ)
    (status : Brief.Corner A w K ((Branched.layout a).restrict s) c ρ π τ σ Q A₀
      (matrixForm D'.form) E η)
    (ref : Brief.total w K δ = 2*cost w J)
    (pay : ∀ j : ↥S, τ (unit a s j) = price a s x j - t)
    (par : Spin.Parallel Q (Join P' (others R' (dummyRow a))))
    (trace : Mirror (protectedAxes (dummyRow a) (mate a)) (Join P (others R (dummyRow a)))
      (Join P' (others R' (dummyRow a))) (matrixForm D.form) (matrixForm D'.form)) :
    Exact A w J a s x t R P := by
  intro T sub
  have u : due x t (cuts a s T) = -(∑ i ∈ cuts a s T, τ i) := by
    apply congrArg Neg.neg
    apply sum_congr rfl
    intro i l
    obtain ⟨j,_,rfl⟩ := cut_single l
    exact (pay j).symm
  have p : pays a R P (cuts a s T) (due x t (cuts a s T)) ↔
      pays a R' P' (cuts a s T) (due x t (cuts a s T)) := by
    apply trace.scalar (cuts a s T).toList
    intro i b
    obtain ⟨j,_,rfl⟩ := cut_single (mem_toList.mp b)
    exact ⟨_,marked a s j,Or.inr (mates a s j).symm⟩
  have v := Brief.recover source status T sub
  have e := exact_cost_root (Z:=cuts a s T) status.legal status.build.choose_spec.good par
  rw [p,u,← ref,← sub_eq_add_neg]
  exact e.symm.trans v

theorem Exact.back
    (e : Exact A w J a s (increase x r live b) t R (refresh a R P (increase x r live b))) :
    Exact A w J a s (increase x r live b) t R P := by
  intro T sub
  exact refresh_pays.symm.trans (e T sub)

end NR15.Flag.Stroke
