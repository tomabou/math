import FastLDMI.Window.Ruler.Spend

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ruler
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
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

variable {α : I → ℤ} {y₀ : Numeric.Face T I K} {δ : T → ℤ} {p : I → Scaling.Mark}
    {κ k m r j₀ : ℕ} {q : W → Option ℕ} {bound : Option ℕ}
    {v₀ : W} {g : ℤ} {order : List W}
    {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W} {i₀ : Axis I}
    {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

variable {ask : ℕ → Result ℕ} {fuel j₁ : ℕ}

variable [DecidableEq K] {u₀ : ℕ}

open Tier.Panel (Actual)
open Numeric.Dynamic
variable {a' : W → ℕ}

structure Dimensions (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (N : ℕ) : Prop where
  sites : w.len ≤ 2*N
  pairs : i₀.len ≤ N
  terms : t₀.len ≤ N
  len : v.len+1 ≤ N

theorem independent {m : Bool} (p : Query data B y₀ F m bound) :
    F.Nonempty ∧ F ⊆ B.verts ∧ B.Independent F := by
  obtain ⟨_,_,_,r,_⟩ := p.chosen
  exact ⟨r.nonempty p.ready,r.subset,r.independent⟩

theorem guide_low (a : Numeric.Valid A α B y₀) (g : Actual A α y₀ f)
    (e : Global.Low n B D y₀ z₀ f) (h : ∀ l, z₀.cap = some l → k ≤ l) :
    ∃ P L θ, Guide A α B y₀ D f P L n θ ∧ (2:ℤ)*k ≤ θ := by
  cases j : z₀.cap with
  | none =>
    obtain ⟨P,M,x,q⟩ := g.forest
    have y := Ferry.freed q (e.clean (by simp [Zone.marked,j])) (2*(k:ℤ))
    obtain ⟨P',M',r⟩ := Ferry.guide a g e.grid e.located e.normal y
    exact ⟨_,_,_,r,le_rfl⟩
  | some l =>
    obtain ⟨P',M',r⟩ := Ferry.guide a g e.grid e.located e.normal (e.prepared l j)
    exact ⟨_,_,_,r,by have := h l j;omega⟩

theorem cover (low : z₀.high = false) (s : N ≤ m^2) (h : ∀ l, z₀.cap = some l → d ≤ l)
    (u₀ r : ℕ) :
    r * N^2 * root d ≤ r*N*m*breadth m u₀ z₀ d := by
  have w : m * root d ≤ breadth m u₀ z₀ d := by
    cases e : z₀.cap with
    | none =>
      rw [breadth_small low e];gcongr;omega
    | some l =>
      rw [breadth_medium low e]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ
        (Nat.le_sqrt.mpr ((Nat.sqrt_le d).trans (h _ e))))
  calc
    _ = r*N*N*root d := by ring
    _ ≤ r*N*m^2*root d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s)
    _ = r*N*m*(m*root d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ w

theorem compute_ok (a₀ : Flight.Fleet β ε γ)
    (h : Dimensions w i₀ t₀ v N) (g₀ : N ≤ data.M^2)
    (all : ∀ e, e ∈ order) (a : Numeric.Valid A α B y₀) (g : Actual A α y₀ f)
    (e : Global.Low data.M B D y₀ z₀ f) (p : Query data B y₀ F false z₀.cap) (u₀ : ℕ) :
    let q := B.limit z₀.cap order
    let result := compute w i₀ t₀ v β B f y₀.chart.live α y₀.marks y₀.chart.price F q
    B.Width y₀.chart F false q result.value ∧
      ∀ i ∈ F, result.cost + 40 ≤ rate γ ε N*N*data.M*breadth data.M u₀ z₀ (result.value i) := by
  obtain ⟨w₁,w₂,w₃⟩ := independent p
  have m := cap_ok w i₀ t₀ all a p.ready w₁ w₂ p.proper
  obtain ⟨P,L,θ,j,y⟩ := guide_low a g e (fun _ k => m.cap w₁ k)
  have t := attempt_ok t₀ w v a₀ ((Nat.le_succ _).trans h.len) j p.stopped
    (legal all w₃ m.bound) y m.pos
  obtain ⟨r,b⟩ := trial t
  dsimp only [compute,steps,List.length_nil,List.length_cons]
  rw [(broadcast_ok ..).1]
  refine ⟨r.width m,?_⟩
  intro i s
  rw [duration,if_pos s]
  apply le_trans _ (cover e.low g₀ (fun _ k => r.bound.trans (m.cap w₁ k)) u₀ _)
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left b _) _) _) _).trans ?_
  exact cost h.sites h.pairs h.terms h.len (cap_cost w i₀ t₀ F (B.limit z₀.cap order) α y₀.marks y₀.chart.price)
    (broadcast_ok w F _).2

end Ruler

end
end FastLDMI.Gliding
