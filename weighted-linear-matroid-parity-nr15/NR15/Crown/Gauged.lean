import NR15.Crown.Pass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

def correction (r : Middle.Layer F n) (T : ℕ) (i : Fin n) := r.sign i * r.delta T i

theorem uniform (u : Fits r e z) :
    Uniform (Dawn.label r f z) (shade n z) (correction r T) := by
  intro i j y t
  rw [u.side] at t
  rw [correction,correction,(r.constant T (Dawn.same y)).2,Middle.Layer.sign,
    Branched.signs,Branched.signs,t]

theorem input (h : Fits r e z) : quoted (Dawn.lit f z v R T e) (correction r T) =
    leafPrice n z := by
  have a : leafPrice n (Dawn.lit f z v R T e) =
      gauge r.sign (r.delta T) (leafPrice n z) := by
    rw [leafPrice,Dawn.lit,h.forward,gauge_leaf]
    rfl
  funext i
  rw [quoted,a,Middle.gauge,correction,add_sub_cancel_right]

theorem output (h : Fits r e z) : quoted z (correction r T) = leafPrice n (unturn z T e) := by
  have a : leafPrice n z = gauge r.sign (r.delta T) (leafPrice n (unturn z T e)) := by
    rw [leafPrice,h.back T,gauge_leaf]
    rfl
  funext i
  rw [quoted,a,Middle.gauge,correction,add_sub_cancel_right]

structure Proven (f : Mem Bool) (z z' : Cabinet F) (G : Matrix (Fin n) (Fin n) F)
    (l : List (Cabinet F)) (L : List (Stroke F n)) (r : Middle.Layer F n) : Prop where
  axis : Course (shade n z) (deck n z) (deck n z') L (leafPrice n z) (leafPrice n z')
  moved : Journey (deck n z) (deck n z') L G
  sums : Sums (deck n z')
  follows : Relates (Dawn.label r f z) f l L
  measures : Recorded n z' l L

theorem prove (h : Fits r e z)
    (k : Dawn.Foot (Dawn.label r f z) f (Dawn.lit f z v R T e) z' 1 G l₀)
    (m : (Repair.printed z').1 = (Repair.printed z).1)
    (v₀ : ∀ i, TrueDepth (piles n z i)) (u : Sums (deck n z)) :
    ∃ L, Proven f z (unturn z' T e) G l₀ L r := by
  obtain ⟨L,g,p,c,t,o⟩ := changes k v₀ u (uniform (f:=f) (T:=T) h)
  rw [input h,output (h.across m)] at g
  exact ⟨L,g,⟨g.trail,p⟩,o,t,c⟩


end NR15.Crown
