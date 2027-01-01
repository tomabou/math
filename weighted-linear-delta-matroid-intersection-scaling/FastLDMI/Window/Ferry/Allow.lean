import FastLDMI.Window.Ferry.Condition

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

variable {δ : Motion.Decision (Axes T I) K} {s : Scan.State (H (Axes T I)) K}
    {y₀ : Numeric.Face T I K} {r₀ : Tier.Record I} {α : I → ℤ}

theorem clean (k : B.Legal (duration F u.toNat)) (q : 0 ≤ l) (z : l < u) :
    ∀ v ∈ F, (B.shorten (duration F l.toNat)).Clean v := by
  have p := legal_le k (duration_le (show l.toNat+1 ≤ u.toNat by omega))
  rw [←duration_add] at p
  exact clean_next (legal_right p)

theorem Condition.allow (q : Condition P Y B t D x L n c θ)
    (k : B.Legal (duration F u.toNat))
    (p : Trip P Y R (terms I (moving B t F)) c θ (boost x t u) L l y M X)
    (v : l < u)
    (w : Departure y (terms I (moving B t F)) s P Y M δ 1 (c-l) (θ-l)) :
    Total.ProperMotion P y (terms I (moving B t F)) δ := by
  obtain ⟨g,b⟩ := q.follow p v.le k
  intro a h r
  obtain ⟨i,rfl⟩ := fixed_terminal q.mate h
  by_cases a : i ∈ t
  · have z := q.grid.projected q.shape (legal_le k (duration_le (show l.toNat ≤ u.toNat by omega)))
    apply stationary w g (fun _ _ => positive)
    intro j b₁ e
    obtain ⟨j,m,rfl⟩ := mem_image.mp b₁
    obtain ⟨p₀,p₁⟩ := mem_filter.mp m
    have t₀ : B.pos j = B.pos i := same_pos (B:=B.shorten (duration F l.toNat)) z (q.shape.shorten _)
      (clean k p.nonneg v (B.pos j) p₁) p₀ a e
    exact r (moving_eq a (t₀ ▸ p₁))
  apply stationary w b (fence_pos v)
  intro j w' e
  rw [warm I B F t j w',show dead I t (inl i) = true by simp [dead,a]] at e
  contradiction

theorem Condition.gate (q : Condition P Y B t D x L n c θ)
    (k : B.Legal (duration F u.toNat)) (v : 0 ≤ u) (h : u ≤ θ) :
    Epoch.Gate P Y (· ∈ (univ : Finset (Axes T I))) (terms I (moving B t F))
      c θ (boost x t u) L n u := by
  refine ⟨⟨q.entry _ v,v,h,?_⟩,q.normal,?_⟩
  · intro j y M A δ s e p w
    exact ⟨q.allow k p e w,fun i d => (d (mem_univ i)).elim⟩
  exact fun _ _ _ _ _ => iff_of_true (mem_univ _) (mem_univ _)

theorem Condition.localize (q : Condition P Y B t D x L n c θ)
    (k : B.Legal (duration F u.toNat))
    (p : Trip P Y R (terms I (moving B t F)) c θ (boost x t u) L l y M X)
    (v : l < u) :
    let σ := duration F l.toNat
    Tier.Localized B (moving B t F) y.toBed
      (sites (B.shorten σ) (Distance.shift B σ D)) (fare (B.shorten σ)) := by
  have z := q.grid.projected q.shape (legal_le k (duration_le (show l.toNat ≤ u.toNat by omega)))
  refine ⟨(q.follow p v.le k).1,fun _ _ => positive,?_⟩
  intro i e j h
  obtain ⟨e₀,e₁⟩ := mem_filter.mp e
  exact same_pos (B:=B.shorten (duration F l.toNat)) z (q.shape.shorten _) (clean k p.nonneg v _ e₁) e₀ (mem_filter.mp h).1

end Ferry

end
end FastLDMI.Gliding
