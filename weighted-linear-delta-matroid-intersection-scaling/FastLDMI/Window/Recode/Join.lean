import FastLDMI.Window.Recode.Union

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

open Tier.Sectional
variable {A B : Matrix U U K} {T : Matrix V V K} {k : V}

variable {y z : Store V K} {N : Matrix V V K} {H : V → Prop}

theorem through (s : Borderless C T)
    (h : ∀ i j, ¬(C i ↔ C j) → L i j = N i j)
    (d : ¬(C i ↔ C k)) : Table.inBasis T L i k = Table.inBasis T N i k := by
  simp only [Table.inBasis,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro b _
  by_cases a : T⁻¹ j k = 0
  · simp [a]
  by_cases v : T⁻¹ b i = 0
  · simp [v]
  rw [h _ _ (fun y => d ((s.inv v).symm.trans (y.trans (s.inv a))))]

theorem carried (u : Ready P All n x L) (s : Sealed C x) (q : Borderless C T)
    (i j) (d : ¬(C i ↔ C j)) :
    Table.inBasis T x.B i j = Table.inBasis (T*L) (-P.mat) i j := by
  rw [inBasis_mul]
  apply through q _ d
  intro a b t
  have y : x.m a ≠ x.m b := by
    intro l;exact t ((s a).symm.trans (by rw [l,s b]))
  rw [u.forest.toSurface.whole.2.2,Polar.exterior,Matrix.of_apply,if_neg y]

structure Applied (P : Input V K) (C : V → Prop) (n : ℕ) (L T : Matrix V V K)
    (y : Store V K) : Prop where
  supported : Tier.Trial.Confined C T
  unit : IsUnit T.det
  localView : Ready P C n y (T * L)

structure Welded (C : V → Prop) (x y z : Store V K) (T : Matrix V V K) : Prop where
  inside : ∀ i, C i → z.m i = y.m i ∧ z.q i = y.q i ∧ z.nodes i = y.nodes i
  outside : ∀ i, ¬C i → z.m i = x.m i ∧ z.q i = x.q i ∧ z.nodes i = x.nodes i
  within : ∀ i j, C i → C j → z.B i j = y.B i j
  apart : ∀ i j, ¬C i → ¬C j → z.B i j = x.B i j
  mixed : ∀ i j, ¬(C i ↔ C j) → z.B i j = Table.inBasis T x.B i j

theorem Welded.here (w : Welded C x y z T) (L : Matrix V V K) :
    Holds C y z L L :=
  ⟨fun _ p => (w.inside _ p).1,fun _ p => (w.inside _ p).2.1,w.within,
    fun _ p => (w.inside _ p).2.2,fun _ _ _ _ => rfl⟩

theorem Welded.there (w : Welded C x y z T) (h : Tier.Trial.Confined C T)
    (L : Matrix V V K) : Holds (also C) x z L (T * L) :=
  ⟨fun _ p => (w.outside _ p).1,fun _ p => (w.outside _ p).2.1,w.apart,
    fun _ p => (w.outside _ p).2.2,fun _ j p _ => other h p j L⟩

theorem join (u : Ready P All n x L) (s : Sealed C x)
    (f₀ : Applied P C n L T y) (w : Welded C x y z T)
    (p : ∀ i j, z.B i j ≠ 0 → -z.q i ≤ z.q j) :
    Ready P All n z (T * L) := by
  have h : Borderless C T := confined_split f₀.supported
  refine unite ((w.here _).keep f₀.localView)
    ((w.there f₀.supported _).keep (u.trim s.other)) (h.mul (u.border s))
    (by rw [Matrix.det_mul];exact f₀.unit.mul u.forest.toSurface.whole.2.1) ?_ p
  exact fun i j r => (w.mixed i j r).trans (carried u s h _ _ r)

theorem Zone.apply (r : Zone C e g) (sk : Alt P.mat) (w : ∀ i, C i → C (P.mate i))
    (t : IsUnit A.det) {y : Store U K}
    (m : Ready (portion e g P) All n y (A * L.submatrix e e)) :
    Applied P C n L (implant C g A) (view g e y) := by
  obtain ⟨d,p⟩ := r.lower w sk m.forest m.normal
  have j : Holds C (view g e y) (view g e y)
      ((A * L.submatrix e e).submatrix g g) (implant C g A * L) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,
      fun _ _ t y => (r.agrees A L t y).symm⟩
  exact ⟨implanted _ _ _,r.unit t,j.keep ⟨d,p⟩⟩

end Recode

end
end FastLDMI.Gliding
