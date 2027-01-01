import FastLDMI.Window.Point.Read

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Point
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable {l₀ : List V}

def rank (z₁ : Trace (H V)) (i : V) := (z₁.stamp (inl i) : ℤ)

structure Correct (x : Store V K) (z₁ : Trace (H V)) (a : V → Star.Kind)
    (f : V → K) (l₀ : List V) : Prop where
  solved : ∀ i, i ∉ l₀ → due x.m x.q a i →
    f i = repair x f i (anchor z₁ i) ∧ anchor z₁ i ∉ l₀
  blank : ∀ i, i ∉ l₀ → ¬due x.m x.q a i → f i = 0

theorem Correct.finish (w : Correct x z₁ a f []) : Designed x z₁ a f := by
  have n (i : V) (k : f i ≠ 0) : due x.m x.q a i :=
    by by_contra e;exact k (w.blank i (by simp) e)
  exact ⟨⟨fun i h => ⟨(n _ h).1,(n _ h).2.1⟩,fun i h => (n _ h).2.2⟩,
    fun i h => (w.solved i (by simp) h).1⟩

theorem Correct.put (w : InForce x a t c z₁)
    (e : Correct x z₁ a f (i::l₀))
    (k₀ : ∀ j ∈ l₀, rank z₁ i ≤ rank z₁ j) :
    Correct x z₁ a (Function.update f i
      (if due x.m x.q a i then repair x f i (anchor z₁ i) else 0)) l₀ := by
  constructor
  · intro j r₀ p
    by_cases h : j = i
    · subst j
      have m : rank z₁ (anchor z₁ i) < rank z₁ i := by
        simp only [rank];exact Int.ofNat_lt.mpr (identify w p).early
      have n : anchor z₁ i ≠ i := fun k => by rw [k] at m;exact (lt_irrefl _) m
      refine ⟨?_,fun y => m.not_ge (k₀ _ y)⟩
      simp [Function.update_apply,repair,charged,p,n]
    obtain ⟨b₀,v₀⟩ := e.solved j (by simp [h,r₀]) p
    rw [List.mem_cons,not_or] at v₀
    refine ⟨?_,v₀.2⟩
    rw [Function.update_of_ne h,b₀]
    simp only [repair,charged,Function.update_of_ne v₀.1]
  intro j r₀ p
  by_cases h : j = i
  · subst j
    simp [p]
  rw [Function.update_of_ne h]
  exact e.blank _ (by simp [h,r₀]) p

end Point

end
end FastLDMI.Gliding
