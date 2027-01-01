import FastLDMI.Window.Ship.Packet

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ship
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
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
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable [DecidableEq K] {w₀ : Axis W} {v₀ : Axis (Axes T I)} {t₀ : Axis T} {i₀ : Axis I}
open Shelf

variable {w₁ : W} {d₀ : W → ℕ} {q : W → Option ℕ}

theorem first (h : Numeric.Valid A α B y₀)
    (a : Global.Plain data.M B D y₀ x)
    (p : Numeric.Query data B y₀ F true none) :
    ∃ X, Start B D y₀.chart x X (Global.limitRows data.M y₀.chart.live I) := by
  obtain ⟨L,k⟩ := a.ordinary.forest
  exact ⟨L,p.ready,h.origin.1,a.ordinary.sign,a.grid,a.located,k,a.normal⟩

theorem legal (all : ∀ e, e ∈ order)
    (p : Numeric.Query data B y₀ F true none) (j : w ∈ F)
    (b : ∀ m, B.limit none order w = some m → r ≤ m) :
    (twice B).Legal (wait w (2*(r:ℤ)).toNat) := by
  rw [show (2*(r:ℤ)).toNat = 2*r by omega,wait,←double_duration]
  refine twice_legal (Ruler.legal (bound:=none) all ?_ ?_)
  · have t₀ : ({w} : Finset W) ⊆ F := singleton_subset_iff.mpr j
    exact fun i e h k => (Ruler.independent p).2.2 _ e (t₀ h) (t₀ k)
  intro i k
  rw [mem_singleton.mp k]
  exact b

structure Score (B : Numeric.Tree T W) (S : Chart T I K)
    (w : W) (q : W → Option ℕ) (d : ℕ) : Prop where
  pos : 0 < d
  bound : ∀ m, q w = some m → d ≤ m
  safe : ∀ g, B.AtGap S w g → 2*(d:ℤ) ≤ g
  event : q w = some d ∨ B.AtGap S w (2*(d:ℤ))

theorem score (y : Ruler.Answer B S {w} r d) (h : q w = some r) : Score B S w q d := by
  refine ⟨y.pos,fun m p => (Option.some.inj (h.symm.trans p)) ▸ y.bound,
    y.safe w (mem_singleton_self _),?_⟩
  rcases y.bound.eq_or_lt with z|z
  · exact .inl (by rw [z,h])
  obtain ⟨i,g,k⟩ := y.event z
  exact .inr (mem_singleton.mp g ▸ k)

def sample (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (q : W → Option ℕ) (w : W) :=
  let a := ask w₀ v₀ β B D x t w ((q w).getD 0)
  let d := match a.value with
    | none => 0
    | some y => (y.answer.1 / 2).toNat
  (⟨d,a.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.add,
      .write,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.mul,.write,.jump]⟩ : Result ℕ)

theorem sample_ok (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (all : ∀ e, e ∈ order) (h : Numeric.Valid A α B y₀)
    (q₀ : Start B D y₀.chart x X n)
    (z : Numeric.Query data B y₀ F true none) (j : w ∈ F) :
    let t := B.limit none order
    let o := sample w₀ v₀ β B D x y₀.chart.live t w
    Score B y₀.chart w t o.value ∧ o.cost ≤ tariff γ ε N (Distance.size B D w) := by
  obtain ⟨r,c,b⟩ := cap all z j
  have k := legal all z j (r:=r) (fun _ e => (Option.some.inj (c.symm.trans e)).le)
  obtain ⟨d,t,y,u⟩ := ask_ok a p m q₀ ((Ruler.independent z).2.1 j) (nonempty q₀ z j rfl) k
  simp only [sample,c,Option.getD_some,t]
  refine ⟨score (Ruler.half h z.stopped y.solved.endpoint b) c,?_⟩
  change (ask _ _ _ _ _ _ _ _ _).cost + 64 ≤ _
  omega

end Ship

end
end FastLDMI.Gliding
