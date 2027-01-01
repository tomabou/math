import FastLDMI.Tier.Weak.Detach

/-! # Restoring the original prices of detached singleton seats -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}


def returnQ (σ : V → V) (q p : V → ℤ) := fun i => if σ i = i then q i else p i

def restore (σ : V → V) (x y : Store V K) :=
  set y (returnQ σ x.q y.q) (Sectional.diagonal (tag σ) y.B)

theorem tag_real (u : σ i ≠ i) (v : σ j ≠ j) : tag σ i = tag σ j := by
  simp [tag,u,v]

theorem aligned_diag (v : Aligned g X) : Sectional.diagonal g X = X := by
  ext i j
  by_cases t : g i = g j
  · exact diagonal_in t _
  rw [diagonal_out t]
  exact (show X i j = 0 from by_contra fun n => t (v n)).symm

theorem blank_diag (a : Alt X) (σ : V → V) :
    Blank σ (Sectional.diagonal (tag σ) X) :=
  separated σ (diagonal_alt _ a) (aligned_diagonal _ X).slide

theorem remove (a : Alt X) (d : Blank σ (X - splice F)) (v : Rows σ F) :
    Sectional.diagonal (tag σ) X = X - splice F := by
  ext i j
  by_cases k : σ i = i
  · rw [blank_diag a σ _ k,d _ k]
  by_cases h : σ j = j
  · rw [(blank_diag a σ).zero (diagonal_alt _ a) h,d.zero (alt_sub a (splice_alt _)) h]
  rw [diagonal_in (tag_real k h),Matrix.sub_apply,v.off k h,sub_zero]

theorem recovered (z : Cache P Y All y M) (x : Store V K) :
    Cache P Y All (restore P.mate x y) M := by
  have a := z.alt (Span.all V)
  have k := blank_diag a P.mate
  refine reset z (fun i p => by simp [returnQ,p]) (diagonal_alt _ a) ?_ ?_
  · intro i j e
    by_cases p : tag P.mate i = tag P.mate j
    · rw [diagonal_in p]; exact by_contra fun h => z.border _ _ trivial trivial h e
    rw [diagonal_out p]
  intro i j n
  have h : P.mate i ≠ i := fun d => n (k _ d _)
  have u : P.mate j ≠ j := fun d => n (k.zero (diagonal_alt _ a) d _)
  rw [diagonal_in (tag_real h u)] at n
  simp only [Pi.neg_apply,returnQ,if_neg h,if_neg u]
  exact z.price _ _ trivial trivial n

theorem restored_place (v : Place y g) (σ : V → V) (x : Store V K) :
    Place (restore σ x y) g := by
  refine ⟨?_,v.root⟩
  intro i j n
  change Sectional.diagonal (tag σ) y.B i j ≠ 0 at n
  by_cases t : tag σ i = tag σ j
  · rw [diagonal_in t] at n; exact v.contact n
  exact (n (diagonal_out t _)).elim

end
end FastLDMI.Tier.Weak
