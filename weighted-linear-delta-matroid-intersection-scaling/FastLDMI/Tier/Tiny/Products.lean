import FastLDMI.Tier.Tiny.Running

/-! # Products of supported changes on already processed and fresh labels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Trial

theorem left_id (v : Confined c A) (w : ¬c i) (j : V) (X : Matrix V V K) :
    (A*X) i j = X i j := by
  have t (k : V) : A i k = (1:Matrix V V K) i k :=
    by_contra fun q => w (v i k q).1
  simp [Matrix.mul_apply,t,one_apply]

theorem right_id (v : Confined c A) (w : ¬c j) (i : V) (X : Matrix V V K) :
    (X*A) i j = X i j := by
  simp [Matrix.mul_apply,v.column w,one_apply]

variable {δ : ℤ} {w : Work V K} {R : Matrix V V K}

theorem Running.on_new (s : Running m δ Q Y x L J X B D w M A)
    (p : h ∉ D) (R : Matrix V V K) :
    EqualOn (partOf x.m h) (R*A) R ∧ EqualOn (partOf x.m h) (R*A)⁻¹ R⁻¹ := by
  have d (i : V) (b : partOf x.m h i) : ¬x.m i ∈ D := by rwa [belongs.mp b]
  rw [Matrix.mul_inv_rev]
  exact ⟨fun i j _ b => right_id s.rest (d j b) i _,
    fun i j a _ => left_id (confined_inv s.rest s.unit) (d i a) j _⟩

theorem apart {g : V → V} (a : i ≠ h) : Separate (partOf g i) (partOf g h) :=
  fun _ p q => a ((belongs.mp p).symm.trans (belongs.mp q))

theorem on_old (s : Confined c R) (u : IsUnit R.det) (p : Separate d c) (A : Matrix V V K) :
    EqualOn d (R*A) A ∧ EqualOn d (R*A)⁻¹ A⁻¹ := by
  rw [Matrix.mul_inv_rev]
  exact ⟨fun i j b _ => left_id s (p i b) j _,
    fun i j _ e => right_id (confined_inv s u) (p j e) i _⟩

def replace (c : V → Prop) (M N : Polar.Change V K) : Polar.Change V K := by
  classical
  exact Matrix.of fun i j => if c (slot i) ∧ c (slot j) then N i j else M i j

theorem replace_here (c : V → Prop) (M N : Polar.Change V K) :
    EqualOn (c ∘ slot) (replace c M N) N :=
  fun i j p q => if_pos ⟨p,q⟩

theorem replace_away (v : Separate d c) (M N : Polar.Change V K) :
    EqualOn (d ∘ slot) (replace c M N) M :=
  fun i j p _ => if_neg fun q => v _ p q.1

theorem replace_grouped {g : V → V} (z : Grouped g M) (h : V) (N : Polar.Change V K) :
    Grouped g (replace (partOf g h) M N) := by
  intro i j d
  by_cases t : partOf g h (slot i) ∧ partOf g h (slot j)
  · exact (belongs.mp t.1).trans (belongs.mp t.2).symm
  exact z (show M i j ≠ 0 by simpa only [replace,Matrix.of_apply,if_neg t] using d)

end
end FastLDMI.Tier.Tiny
