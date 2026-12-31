import NR53.ExtractPossible
import NR53.UseChart

/-! Comparison with all tight competitors in the original weighted instance and identification of the actual returned pair mask. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}

variable {r p e₀ : ℕ} {L : Prices r e₀} {A : Mat F r p} {w : Fin p → ℤ}
  {J K : Selection p} {I T : Selection r} {u : ↥I → Fin N}
  {e : ↥I ≃ ↥(loose x.r x.k)}
  {π σ : Fin N → ℤ} {C : Form F (Fin N → F)}
  {Q : H → Wedge.Recover.Tagged F (Fin N) (Fin p)} {cost : Fin p → ℤ}
open scoped symmDiff
structure Faithful (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r e₀)
    (J : Selection p) (I : Selection r) (R : Hubs D H) (S : Set H) (u : ↥I → Fin N)
    (π σ : Fin N → ℤ) (C : Form F (Fin N → F))
    (Q : H → Wedge.Recover.Tagged F (Fin N) (Fin p)) (cost : Fin p → ℤ) : Prop where
  locate : ∃ lab : Fin p → Fin N, Function.Injective lab ∧
    ∀ K T, Tight A w L J I K T → ∀ Y : Set H,
      (∀ j ∈ J ∆ K, R.ofAxis (lab j) ∈ Y) →
      ∃ v, Mix (virtuals R) (S ∩ Y) v ∧ testAxes (matrixForm D.form) (removed u T) v ≠ 0
  back : ∀ T, T ⊆ I → ∀ b : Labels.Return F,
    Groups.Result Q S (removed u T) π σ C cost b →
      Tight A w L J I (J ∆ Substitute.Pool.chosen p b.2.2) T

theorem Faithful.lift (h : Faithful A w L J I R S u π σ C Q cost)
    (K T) (g : Tight A w L J I K T) :
    ∃ v, Mix (virtuals R) S v ∧ testAxes (matrixForm D.form) (removed u T) v ≠ 0 := by
  obtain ⟨_,_,l⟩ := h.locate
  simpa only [Set.inter_univ] using l K T g Set.univ (fun _ _ => Set.mem_univ _)

theorem Faithful.best [Fintype U] (h : Faithful A w L J I R S u π σ C Q cost)
    (l : Allocation R S a ι) (m : ∀ i, singlesAt a (e i) = u i)
    (v : Tight A w L J I K (carry e.symm (x.left y))) (j : Loom.BestRoot a D.B y) :
    MaxTie A w L J I K (carry e.symm (x.left y)) := by
  refine ⟨v,fun K T g => ?_⟩
  have z := j.2.2.2 _ (l.possible m (h.lift K T g))
  rwa [carry_count g.sub,← carry_count (e:=e.symm) j.1] at z

theorem Faithful.out (h : Faithful A w L J I R S u π σ C Q cost)
    (m : ∀ i, singlesAt a (e i) = u i) {b : Labels.Return F}
    (q : Groups.Result Q S (fixed a y) π σ C cost b) :
    Tight A w L J I (J ∆ Substitute.Pool.chosen p b.2.2) (carry e.symm (x.left y)) := by
  apply h.back _ carry_sub b
  rw [omitted m]
  exact q
end Extract
end NR53.Recovery
