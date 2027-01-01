import FastLDMI.Blocking.Pipe.Wide.Uniform

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Global.Finder.Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Combined
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {ω : BandInput.Swift.Reader} {θ : MM.Kernels} {X : Tools}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}
variable {p₀ p₁ : Compressed.Catalog} {a₀ a₁ : ℝ}
open Scaling


/-- The two powers are evaluated by scalar multiplication loops. They
depend only on dimensions. Neither the order of the stars nor the number
of marked heads is tested. -/
def small (n G : ℕ) : Result Bool :=
  let a := MM.Bank.repeated G 40
  let b := MM.Bank.repeated n 7
  ⟨decide (a.value ≤ b.value),2*callWith 2+a.cost+b.cost+test1+produce 1⟩

def route (p₀ p₁ : Compressed.Catalog) (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Global.Finder.Slots (Axes T I)) (H : Finset (Axes T I)) (b : Bool) :
    Arms.Query.Ordinary T (Axes T I) K :=
  if b then p₀.task tt ll n s H else p₁.task tt ll n s H

structure Test where
  run : ℕ → ℕ → Result Bool
  value : ∀ n G, (run n G).value = decide (G^40 ≤ n^7)
  limit : ∀ n G, (run n G).cost ≤ 500

def tested : Test where
  run := small
  value := by intros; simp only [small,MM.Bank.repeated_eq]
  limit := by intros; simp only [small,MM.Bank.repeated_eq]; scalar_charges

def charge (test : Test) (n G t : ℕ) :=
  fields 3+callWith 2+(test.run n G).cost+test1+fetch1+callWith 6+t+produce 2


def dispatch {A B : Type} (which : A → Bool) (run : Bool → Task A B)
    (price : A → ℕ → ℕ) : Task A B :=
  fun input out time => ∃ t, run (which input) input out t ∧ time = price input t

theorem dispatch_det {A B : Type} {which : A → Bool} {run : Bool → Task A B}
    {price : A → ℕ → ℕ} (h : ∀ b, Task.Deterministic (run b)) :
    Task.Deterministic (dispatch which run price) := by
  rintro input u v m n ⟨j,l,p⟩ ⟨i,q,t⟩
  have z := h (which input) l q
  exact ⟨z.1,p.trans ((congrArg (price input) z.2).trans t.symm)⟩

theorem dispatch_run {A B : Type} {which : A → Bool} {run : Bool → Task A B}
    {price : A → ℕ → ℕ} {input : A} {output : B} {t : ℕ} {b : Bool}
    (h : which input = b) (e : run b input output t) :
    dispatch which run price input output (price input t) :=
  ⟨t,h.symm ▸ e,rfl⟩

def chooseTask (test : Test) (p₀ p₁ : Compressed.Catalog) (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Global.Finder.Slots (Axes T I)) (H : Finset (Axes T I)) :
    Arms.Query.Ordinary T (Axes T I) K :=
  dispatch (fun input => (test.run n input.2.2).value) (route p₀ p₁ tt ll n s H)
    (fun input => charge test n input.2.2)

def combine (test : Test) (p₀ p₁ : Compressed.Catalog) : Compressed.Catalog := ⟨chooseTask test p₀ p₁⟩

theorem small_eq (n G : ℕ) : (small n G).value = decide (G^40 ≤ n^7) := by
  simp only [small,MM.Bank.repeated_eq]

theorem overhead (test : Test) (n G t : ℕ) : charge test n G t ≤ t+1000 := by
  have := test.limit n G
  unfold charge
  scalar_charges

theorem route_det (a : Mounted.Uniform p₀ a₀ ε) (b : Epoch.Mounted.Uniform p₁ a₁ ε)
    (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Global.Finder.Slots (Axes T I)) (H : Finset (Axes T I)) (u : Bool) :
    Task.Deterministic (route p₀ p₁ (K:=K) tt ll n s H u) := by
  cases u
  · exact b.det tt ll n s H
  · exact a.det tt ll n s H

theorem det (test : Test) (a : Mounted.Uniform p₀ a₀ ε) (b : Epoch.Mounted.Uniform p₁ a₁ ε)
    (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Global.Finder.Slots (Axes T I)) (H : Finset (Axes T I)) :
    Task.Deterministic ((combine test p₀ p₁).task (K:=K) tt ll n s H) :=
  @dispatch_det (Mat (Axes T (Axes T I)) K × Finset T × ℕ) _ (fun input => (test.run n input.2.2).value)
    (route p₀ p₁ tt ll n s H) (fun input => charge test n input.2.2) (route_det a b tt ll n s H)

end Combined

end
end FastLDMI.Blocking.Tree.Tier.Wide
