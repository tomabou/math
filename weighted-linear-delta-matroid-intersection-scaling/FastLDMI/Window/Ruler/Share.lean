import FastLDMI.Window.Ruler.Task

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

def first (F : Finset W) (a : W → ℕ) : List W → Result ℕ
  | [] => ⟨0,steps [.read,.jump,.read,.write]⟩
  | i::l => if i ∈ F then
      ⟨a i,steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.write]⟩
    else
      let b := first F a l
      ⟨b.value,b.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.write]⟩

theorem first_time (F : Finset W) (a : W → ℕ) (l : List W) :
    (first F a l).cost ≤ 4+12*l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [first,List.length_cons]
    split
    · change 12 ≤ _;omega
    change (first F a l).cost+12 ≤ _;omega

theorem first_eq (p : B.Width S F false q a') (i : W) (h : i ∈ F)
    (l : List W) (e : i ∈ l) : (first F a' l).value = a' i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [first]
    split
    next g => exact p.shared rfl _ g _ h
    next g =>
      exact ih ((List.mem_cons.mp e).resolve_left (fun r => g (r ▸ h)))

theorem shared_eq (p : B.Width S F false q a') (i : W) (h : i ∈ F) :
    a' = duration F (a' i) := by
  funext j
  by_cases r : j ∈ F
  · rw [duration,if_pos r];exact p.shared rfl _ r _ h
  rw [duration,if_neg r];exact p.off _ r

theorem exact_landing (a₀ : Flight.Fleet β ε γ)
    (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (h : v.len ≤ N) (all : ∀ e, e ∈ order) (a : Numeric.Valid A α B y₀) (g : Actual A α y₀ f)
    (e : Global.Low n B D y₀ z₀ f) (p : Query data B y₀ F false z₀.cap)
    (y : B.Width y₀.chart F false (B.limit z₀.cap order) a') (i : W) (a₁ : i ∈ F) :
    let z := Ferry.launch t₀ w v β B f y₀.chart.live F (2*a' i)
    Landing A α B y₀ D f n a' z.value.2.1 ∧ z.cost ≤ Ferry.charge γ ε N v.len (2*a' i) := by
  obtain ⟨P,L,θ,q₀,m₀⟩ := guide_low a g e (fun _ k => y.bound_cap a₁ k)
  have k : (twice B).Legal (duration F (2*(a' i:ℤ)).toNat) := by
    rw [show (2*(a' i:ℤ)).toNat = 2*a' i by omega,←double_duration,←shared_eq y i a₁]
    exact twice_legal (y.legal all (independent p).2.2)
  obtain ⟨x,r₁⟩ := Ferry.service t₀ w v q₀ a₀ h k (by omega) m₀
  have j := early (Ferry.endpoint q₀ k x) (k:=a' i) (by
    intro v z u t;rw [y.shared rfl i a₁ _ z];exact y.safe _ z _ t)
  obtain ⟨M,X,r,_⟩ := x.history
  have z := Ferry.arrive q₀ k r x.bound x.normal j
  rw [←shared_eq y i a₁] at z
  exact ⟨z,r₁⟩

end Ruler

end
end FastLDMI.Gliding
