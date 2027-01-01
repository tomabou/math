import FastLDMI.Arms.TJ.Cull.Select

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {H₀ H₁ : (I → K) → Prop} {b₀ : List Bool} {v : Label I K}

def Permit (Z : Finset I) (l : List (Label I K)) :=
  ∀ ρ η : I → K, (∀ i ∈ Z, ρ i = η i) →
    ∀ v ∈ l, v.2.f.val ρ = 0 ↔ v.2.f.val η = 0

theorem from_tests (g : tests ρ l = tests η l) :
    ∀ v ∈ l, v.2.f.val ρ = 0 ↔ v.2.f.val η = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.cons.inj g
    intro v r
    rcases List.mem_cons.mp r with rfl|y
    · have m := congrArg (· = false) a
      simpa using m
    exact ih b v y

theorem Permit.deck {tags : List (Mark I K)} {z : I × I}
    (h : ∀ ρ η, (∀ i ∈ Z, ρ i = η i) → fire ρ P = fire η P) :
    Permit Z (P.deck tags z) := by
  intro ρ η d
  exact from_tests (by rw [testing,testing,h _ _ d])

theorem Permit.shrink (e : Permit Z l) (u : r.Sublist l) : Permit Z r :=
  fun ρ η g v h => e ρ η g v (u.subset h)

theorem Permit.leading (e : Permit Z l) (g : ∀ i ∈ Z, ρ i = η i)
    (y : Leading ρ v l) : Leading η v l := by
  induction y with
  | head h => exact .head (mt (e _ _ g _ (.head _)).mpr h)
  | skip h _ ih =>
    exact .skip ((e _ _ g _ (.head _)).mp h) (ih (e.shrink (List.sublist_cons_self ..)))

theorem Permit.transfer (e : Permit Z l) (g : ∀ i ∈ Z, ρ i = η i) :
    QuietList ρ l ↔ QuietList η l :=
  ⟨fun h v m => (e ρ η g v m).mp (h _ m),fun h v m => (e ρ η g v m).mpr (h _ m)⟩

theorem Permit.join (e : Permit Z l) (d : Permit R r) (u : R ⊆ Z) :
    Permit Z (l ++ r) := by
  intro ρ η h v m
  exact (List.mem_append.mp m).elim (e ρ η h v) (d ρ η (fun _ i => h _ (u i)) v)

structure Route (A L : Finset I) (φ : I → I) (J : Finset I) (ψ : I → I) : Prop where
  before : ∀ i ∈ A, φ i ∈ roots A φ
  lives : live A J ψ ⊆ live A L φ
  root : ∀ i ∈ A, ψ i ∈ roots A ψ
  follow : ∀ i ∈ A, ψ (φ i) = ψ i

theorem Route.trans (a : Route A L φ J ψ) (b : Route A J ψ R ξ) :
    Route A L φ R ξ := by
  refine ⟨a.before,b.lives.trans a.lives,b.root,?_⟩
  intro i m
  have k : φ i ∈ A := (mem_roots.mp (a.before i m)).1
  rw [←b.follow _ k,a.follow _ m,b.follow _ m]

structure Result (A L : Finset I) (φ : I → I) (J : Finset I) (ψ : I → I)
    (U : Finset I) (l : List (Label I K)) (p : Reply I K) : Prop
    extends Valid A L φ J ψ U l p where
  state : Route A L φ J ψ
  access : Permit (live A L φ) l


end Cull

end
end FastLDMI.Arms.TJ
