import FastLDMI.Window.Ferry.Mobile

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ferry
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}

def dead (I : Type) (t : Finset T) : Axes T I → Bool
  | .inl i => decide (i ∉ t)
  | .inr _ => false

theorem moving_eq (z : i ∈ t) (p : B.pos i ∈ F) :
    (inl i : Axes T I) ∈ terms I (moving B t F) := (in_terms _).mpr (mem_filter.mpr ⟨z,p⟩)

theorem warm (I : Type) [DecidableEq I] (B : Tree T W) (F : Finset W) (t : Finset T) :
    ∀ i ∈ terms I (moving B t F), dead I t i = false := by
  rintro i z
  obtain ⟨j,w,rfl⟩ := mem_image.mp z
  simp [dead,(mem_filter.mp w).1]

theorem single_of_dead (e : P.mate = mate) (q : dead I t a = true) : P.mate a = a := by
  rw [e]
  cases a with
  | inl => rfl
  | inr => contradiction

theorem fixed_terminal (e : P.mate = mate) (q : P.mate a = a) : ∃ i, a = inl i := by
  rw [e] at q
  rcases a with i|(i|i)
  · exact ⟨i,rfl⟩
  all_goals cases q

structure Condition (P : Tier.Book (Axes T I) K) (Y : Tier.Bin (Axes T I) K)
    (B : Tree T W) (t : Finset T) (D : MatrixD (Axes T I) W)
    (x : Store (Axes T I) K) (L : Polar.Change (Axes T I) K)
    (n : ℕ) (c θ : ℤ) : Prop where
  mate : P.mate = FastLDMI.mate
  shape : B.Shape
  grid : Grid B t D
  price : ∀ i ∈ t, x.q (inl i) % 2 = c % 2
  cache : Cache P Y All x L
  placed : Placed (sites B D) (fare B) x.toBed
  normal : Tier.Normal n Y All x
  clear : Tier.Clear Y All x θ

def boost (x : Store (Axes T I) K) (t : Finset T) (u : ℤ) := elevate u (dead I t) x

theorem same_active (x : Store (Axes T I) K) (u : ℤ) (z : i ∈ t) :
    (boost x t u).q (inl i) = x.q (inl i) := by
  change height u (dead I t) x.q (inl i) = _
  simp [height,dead,z]

theorem Condition.entry (q : Condition P Y B t D x L n c θ) (F : Finset W)
    (h₀ : 0 ≤ u) : Flight.Begin P Y (terms I (moving B t F)) c θ (boost x t u) L := by
  refine ⟨raised q.cache h₀ (fun _ => single_of_dead q.mate),q.clear,?_,?_⟩
  · intro i v
    obtain ⟨j,_,rfl⟩ := mem_image.mp v
    rw [q.mate];rfl
  intro i v
  obtain ⟨j,w,rfl⟩ := mem_image.mp v
  rw [same_active _ _ (mem_filter.mp w).1]
  exact q.price _ (mem_filter.mp w).1

theorem Condition.follow (q : Condition P Y B t D x L n c θ)
    (p : Trip P Y R (terms I (moving B t F)) c θ (boost x t u) L l y M X)
    (l₀ : l ≤ u) (k : B.Legal (duration F u.toNat)) :
    Mobile B D y (duration F l.toNat) ∧ Placed (dead I t) (fence (u-l)) y.toBed := by
  have a := p.nonneg.trans l₀
  exact ⟨mobile q.shape q.grid (shifted q.placed a) p (legal_le k (duration_le (by omega))),
    protectedAt p (warm I B F t) (separated q.cache a (fun _ => single_of_dead q.mate)) l₀⟩

end Ferry

end
end FastLDMI.Gliding
