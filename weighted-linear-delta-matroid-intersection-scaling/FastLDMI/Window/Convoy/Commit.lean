import FastLDMI.Window.Convoy.Current

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Convoy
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

variable [Fintype W]

variable {o : Ship.Packet (Axes T I) K} {X₀ X₁ X₂ : Matrix (Axes T I) (Axes T I) K}
  {Y : Store (Axes T I) K} {F₀ : Finset W}
open Ship

theorem commit (q₀ : Start B D S x X n) (k : F ⊆ B.verts) (p : B.Independent F)
    (e : Global.picked m B D S.live F)
    (legal : (twice B).Legal (double σ))
    (a : Current B D S F J σ x y X X₀ n m) (j : w ∈ F) (h₀ : w ∉ J)
    (f : Relief B D S w x X n (2*(σ w:ℤ)) Y X₁)
    (d : Welded (· ∈ reach B D w) y Y z X₁) :
    Current B D S F (insert w J) σ x z X (X₁*X₀) n m := by
  obtain ⟨g,h⟩ := a.keep w j h₀
  have t := transfer h f
  have scene₀ := Shelf.scene (σ:=paid J σ) (r:=(2*(σ w:ℤ)).toNat) q₀ (k j)
    (if_neg h₀) (by rw [←grow h₀];exact down _ legal)
  obtain ⟨y₁,y₂⟩ := scene₀.land a.placed t.trajectory t.applied d a.ready g
  refine ⟨y₂,by rw [grow h₀]; exact y₁,?_,?_,?_⟩
  · intro i b
    by_cases loc : B.pos i = w
    · rw [(d.inside _ (here q₀ b loc)).2.1,f.price i b loc]
      simp [loc,paid]
    have v : inl i ∉ reach B D w := fun v => loc (only q₀ (k j) b v)
    rw [(d.outside _ v).2.1,a.live i b]
    simp [paid,loc]
  · intro i b s
    have u := not_or.mp (mt mem_insert.mpr s)
    have r := reach_disjoint q₀.valid.shape q₀.grid.label k p b j u.1
    obtain ⟨p₁,p₂⟩ := a.keep i b u.2
    exact untouched d t.applied g p₁ p₂ (fun _ l => disjoint_left.mp r l)
  · intro b
    have s₀ := d.shift g t.applied.localView (e b _ j)
    exact Meter.Shift.trans (a.shift b) s₀

theorem add (q₀ : Start B D S x X n) (k : F ⊆ B.verts) (p : B.Independent F)
    (e : Global.picked m B D S.live F)
    (legal : (twice B).Legal (double σ))
    (a : Current B D S F J σ x y X X₀ n m) (j : w ∈ F) (h₀ : w ∉ J)
    (u : Accepted B D S w x X n (σ w) v₀ o b) :
    let d := Tiles.attach v₀ o y
    ∃ X₂, Current B D S F (insert w J) σ x d.value X X₂ n m ∧ d.cost+100 ≤ b := by
  have h : Alt y.B := a.ready.forest.toSurface.skew (Arbor.Span.all _) q₀.alt
  obtain ⟨Y,X₁,f,d,t⟩ := u.ok y h
  exact ⟨_,commit q₀ k p e legal a j h₀ f d,t⟩

end Convoy

end
end FastLDMI.Gliding
