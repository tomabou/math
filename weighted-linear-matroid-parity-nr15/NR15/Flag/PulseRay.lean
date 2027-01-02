import NR15.Flag.PulseWindow
import NR15.Flag.RayWork
/-! Pivot traces in either direction have the same overlap.
The traversal need only preserve the projected price bands. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Pulse
open NR53 NR15.Run NR15.Flag.Ordered Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ}

variable {d : Mem (Event F)} {q : Mem ℕ} {c : Bool} {s : Rotor.Reel F}


open Shear Dyad
variable {x : Shear.Chart F}

def Project (x : Shear.Chart F) (d : Mem (Event F)) (o : ℕ) (c : Bool) :=
    ∀ i < len x, bands x (visit (len x) c i) = (d (o+i)).1

theorem Project.count (u : Project x d o c) (r : ℤ) :
    #(Shear.load x r) = Debt.overlap (prices d) o (len x) r := by
  rw [Debt.load_at]
  symm
  apply sum_bij (fun i _ => visit (len x) c i)
  · exact fun _ h => mem_range.mpr (visit_lt (mem_range.mp h))
  · exact fun _ h _ l => visit_inj (mem_range.mp h) (mem_range.mp l)
  · exact fun t h => ⟨_,mem_range.mpr (visit_lt (e:=c) (mem_range.mp h)),
      visit_visit (mem_range.mp h)⟩
  intro j h
  simp only [Nat.zero_add,Debt.meets,prices,Function.comp_apply,u j (mem_range.mp h)]
  split_ifs with k
  · exact if_pos k
  exact if_neg k

theorem Project.fits (u : Project x d o c) (r : Debt.Ray x n) (a b : ℕ) :
    ∃ j k, a*j + b*k ≤ 8*Debt.value (rule d) a b o (len x) ∧ Fits x n j k := by
  obtain ⟨j,k,s,t⟩ := shear d a b o (len x)
  exact ⟨j,k,s,r.toRegular,r.witness,fun q => (u.count q).trans_le (t q),r.pos,
    r.inner,r.width,r.horizontal,r.vertical⟩

variable {δ : ℝ} {ι : Type*} {X : ι → Shear.Chart F}
    {N P Q V D O : ι → ℕ} {M : ι → Mem (Event F)} {C : ι → Bool}

theorem projected (z : 0 < δ)
    (f : ∀ i, Debt.Ray (X i) (N i))
    (w : ∀ i, Project (X i) (M i) (O i) (C i))
    (s : ∀ i, (size (X i)+len (X i)+2)*cols (X i) ≤ D i*P i)
    (h : ∀ i, N i*limit (X i) ≤ D i*Q i)
    (v : ∀ i, Debt.value (rule (M i)) (P i) (Q i) (O i) (len (X i)) ≤ V i) :
    Paid F X (Debt.trace ∘ X) (fun i => Debt.rayPrice δ (X i) (D i) (V i)) := by
  choose c p u b using fun i => (w i).fits (f i) (P i) (Q i)
  have y := shortClaim z X N c p b
  have k := fun i => shortRoom (b i).ready z.le
  have t := pay_table (fun i => keyed (X i)) N c p (fun i => (b i).ready)
  have t' := ((pay_keyed X).mono (fun i => (k i).box)).seq (t.mono (fun i => (k i).pivots))
  exact (y.pair t').mono fun i => Debt.ray_fit (s i) (h i)
    ((u i).trans (Nat.mul_le_mul_left _ (v i)))

end NR15.Flag.Aux.Pulse

