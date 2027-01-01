import FastLDMI.Window.Ruler.Minimum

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

structure Ceiling (B : Tree T W) (S : Chart T I K) (F : Finset W)
    (q : W → Option ℕ) (k : ℕ) : Prop where
  pos : 0 < k
  bound : ∀ v ∈ F, ∀ d, q v = some d → k ≤ d
  terminal : (∃ v ∈ F, q v = some k) ∨ ∃ v ∈ F, ∃ g, B.AtGap S v g ∧ g < 2*(k : ℤ)

theorem cap_ok (w : Axis W) (i₀ : Axis I) (t₀ : Axis T)
    (all : ∀ e, e ∈ order) (a : Numeric.Valid A α B y₀) (b₀ : B.Ready y₀.chart.live)
    (e : F.Nonempty) (s : F ⊆ B.verts) (p : Tree.Proper bound) :
    let q := B.limit bound order
    let k := (cap w i₀ t₀ F q α y₀.marks y₀.chart.price).value
    Ceiling B y₀.chart F q k := by
  dsimp only [cap]
  let q := B.limit bound order
  have h := least w F q
  cases k : (minimum F q w.indices).value with
  | some d =>
    rw [k] at h
    obtain ⟨v,hv,t⟩ := h.hit _ rfl
    refine ⟨p.limit b₀.pos order v _ t,?_,.inl ⟨v,hv,t⟩⟩
    intro v g d' t'
    obtain ⟨k₁,e,r⟩ := h.bound d' ⟨v,g,t'⟩
    cases e;exact r
  | none =>
    rw [k] at h
    have none : ∀ v ∈ F, q v = Option.none := by
      intro v u
      cases e : q v with
      | none => rfl
      | some d =>
        obtain ⟨_,y,_⟩ := h.bound d ⟨v,u,e⟩
        contradiction
    obtain ⟨v,hv⟩ := e
    have z := Tree.limit_finite a.shape all (s hv) (none v hv)
    obtain ⟨g,l'⟩ := a.shape.single_gap a.origin.1 (available a) b₀.live z (s hv)
    rw [(scale_ok i₀ t₀ _ _ _).1]
    exact ⟨Nat.succ_pos _,fun i w d y => by change q i = _ at y;rw [none i w] at y;contradiction,
      .inr ⟨v,hv,g,l',infinity a l'⟩⟩

theorem Ceiling.cap (v : Ceiling B S F (B.limit bound order) k)
    (p : F.Nonempty) (e : bound = some d) : k ≤ d := by
  obtain ⟨i,z⟩ := p
  obtain ⟨j,h,y⟩ := (B.least_limit bound order i).bound _ (.inl e)
  exact (v.bound _ z _ h).trans y

theorem legal (all : ∀ e, e ∈ order) (v : B.Independent F)
    (b : ∀ i ∈ F, ∀ d, B.limit bound order i = some d → k ≤ d) :
    B.Legal (duration F k) := by
  have u (i j : W) (a : i ∈ F) (p : j ∈ B.incident i) : k ≤ B.len j := by
    obtain ⟨m,h,w⟩ := (B.least_limit bound order i).bound _ (.inr ⟨j,all _,p,rfl⟩)
    exact (b _ a _ h).trans w
  intro i z
  by_cases h : B.src i ∈ F
  · rw [duration,duration,if_pos h,if_neg (v _ z h),add_zero]
    exact u _ _ h ((B.mem_incident ..).mpr ⟨z,.inl rfl⟩)
  rw [duration,duration,if_neg h,zero_add]
  split
  next t => exact u _ _ t ((B.mem_incident ..).mpr ⟨z,.inr rfl⟩)
  exact Nat.zero_le _

end Ruler

end
end FastLDMI.Gliding
