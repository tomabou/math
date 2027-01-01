import FastLDMI.Tier.Panel.Full

/-! # Settling a period including every deferred record -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Panel
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]

theorem result_full (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (e : Service.Result A (entire cfg.threshold) want y.chart.live
      (invocation cfg α want y f).val.1 y.chart.price (weight α y.marks)
      f (invocation cfg α want y f).val.2 γ N₀ M₀ h n cost) :
    Full A α want y f (cfg.full α want (display y f)).val := by
  obtain ⟨y',u,x⟩ := pivot v a e.effect e.scope
  rw [full_val,u.shown]
  exact ⟨e.effect.empty rfl,e.location,y',⟨rfl,x⟩,
    fun p => u.identity (e.none p),fun p => u.consumed (e.two p)⟩

theorem release_work (s : Correct cfg N₀ u' γ) (U V : Finset I)
    (z : cost+paid ≤ n+Service.fee γ N₀ cfg.threshold * (cfg.threshold*u'+flips U V)) :
    64*(cfg.left.len+cfg.right.len+1)+cost ≤ n+70*Service.fee γ N₀ cfg.threshold*N₀ := by
  have h := s.space
  have h₀ : Fintype.card I ≤ N₀ := by rw [← cfg.right.length_eq]; omega
  have p := s.dimension
  have q : cfg.threshold*u'+flips U V ≤ 5*N₀ := by
    have y : cfg.threshold*u' ≤ 4*N₀ := by
      apply le_trans _ p.height
      rw [pow_two]; exact Nat.mul_le_mul_left _ p.limited
    rw [flips_eq]
    have := (card_le_univ (U ∆ V)).trans h₀
    omega
  have a : 0 < Service.fee γ N₀ cfg.threshold := by
    have := s.time
    have : 0 < N₀ := by omega
    have : 0 < cfg.threshold := by have := p.high; omega
    unfold Service.fee; positivity
  have c := Nat.le_mul_of_pos_left N₀ a
  have u := Nat.mul_le_mul_left (Service.fee γ N₀ cfg.threshold) q
  rw [show Service.fee γ N₀ cfg.threshold * (5*N₀) =
      5*(Service.fee γ N₀ cfg.threshold*N₀) by ring] at u
  rw [Nat.mul_assoc 70]
  omega

theorem release (s : Correct cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (q : Accounted cfg.threshold γ N₀ cfg.threshold f.bank n) :
    (cfg.full α false (display y f)).Ensures (Full A α false y f)
      (n+70*Service.fee γ N₀ cfg.threshold*N₀) := by
  obtain ⟨_,_,_,_,_,_,g,m,_⟩ := s.tariffs
  obtain ⟨P,M,j,k⟩ := a.forest
  have p := Service.metered g.all m a.available j k q (want:=false) (fun x => by contradiction)
  obtain ⟨_,_,u⟩ := p.expense
  exact ⟨result_full a v p,(full_time ..).trans (release_work s _ _ u)⟩


end
end FastLDMI.Tier.Panel
