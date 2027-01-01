import FastLDMI.Window.Ship.Lift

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

def launch (v : Axis U) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : U → Axes T I) (g : Axes T I → U) (x : Store (Axes T I) K) (t : Finset T) (u : ℤ) :=
  let y := Cells.install v (Recode.view e g x)
  let s := tickets v e B w t
  let p := Cells.vector v (g ∘ mate ∘ e)
  let r := Cells.vector v (fun _ => (none : Option U))
  let a := Stations.elements v
  let b := warm v p.value s.value y.value u
  let z := Epoch.travel v β p.value r.value a.val s.value 0 u b.value
  (⟨z.value,y.cost+s.cost+p.cost+r.cost+a.time+b.cost+z.cost+
    steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.write,.write,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.write,.write]⟩ : Result (Epoch.Output U K))

theorem prepare (v : Axis U) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : U → Axes T I) (g : Axes T I → U) (x y : Store (Axes T I) K) (t : Finset T) (u : ℤ)
    (j : Recode.view e g y = (Cells.install v (Recode.view e g x)).value)
    (price : (Cells.install v (Recode.view e g x)).cost ≤ 4500*(v.len+1)^2) :
    let z := launch v β B w e g x t u
    let a := search v β e g (tickets v e B w t).value y u
    z.value = a.value ∧ z.cost ≤ a.cost+5000*(v.len+1)^2 := by
  let k := (tickets v e B w t).value
  let m := g ∘ mate ∘ e
  have p := (warm_ok v m k (Recode.view e g y) u)
  refine ⟨?_,?_⟩
  · simp only [launch,search,Cells.vector_eq,Stations.elements_val,←j,(warm_ok ..).1]
  simp only [launch,Cells.vector_eq,Stations.elements_val]
  change (Cells.install v (Recode.view e g x)).cost +
    (tickets v e B w t).cost + (Cells.vector v m).cost +
    (Cells.vector v (fun _ => (none : Option U))).cost + (Stations.elements v).time +
    (warm v m k (Cells.install v (Recode.view e g x)).value u).cost +
    (Epoch.travel v β m (fun _ => none) univ k 0 u
      (warm v m k (Cells.install v (Recode.view e g x)).value u).value).cost+96 ≤ _
  rw [←j,p.1]
  have s₀ := tickets_time v e B w t
  have p₀ := Cells.vector_cost v m
  have p₁ := Cells.vector_cost v (fun _ => (none : Option U))
  have a₀ := Stations.elements_time v
  have p₂ := p.2
  change _ ≤ (Epoch.travel v β m (fun _ => none) univ k 0 u
    (Dock.ice m k (Recode.view e g y) u)).cost+_
  ring_nf at price ⊢
  omega

theorem move (q : Start B D S x X n)
    (z : Recode.Zone (· ∈ reach B D w) e g) (p : w ∈ B.verts)
    (h : Flight.Fleet β ε γ) (m : v.len ≤ N)
    (t : (twice B).Legal (wait w u.toNat)) (j : 0 ≤ u) :
    let o := launch v β B w e g x S.live u
    Shelf.ResultOf B D S w x X n u e g (budget γ ε N v.len) o.value ∧
      o.cost ≤ budget γ ε N v.len + 5000*(v.len+1)^2 := by
  obtain ⟨⟨x',d,r,y⟩,k⟩ := Cells.stage v z q.forest q.alt (sealed q p)
  have z₀ : Start B D S x' X n := by
    refine ⟨q.valid,q.alt,by rw [d];exact q.price,q.grid,by rw [d];exact q.placed,y⟩
  have b : Here B D S w e g (tickets v e B w S.live).value :=
    ⟨p,z,tickets_at v e B w S⟩
  obtain ⟨a,g₀⟩ := prepare v β B w e g x x' S.live u r k
  obtain ⟨c,s₀⟩ := sail z₀ b h m t j
  refine ⟨?_,g₀.trans (Nat.add_le_add_right s₀ _)⟩
  rw [a]
  obtain ⟨A₁,d₁,f₁,g₁⟩ := c.action
  refine ⟨c.endpoint,A₁,⟨d₁.applied,⟨d₁.trajectory.fixed,d₁.trajectory.price,?_⟩,
    d₁.price⟩,f₁,g₁⟩
  intro i j₁ v₁ w₁ h₁
  obtain ⟨a₁,b₁⟩ := d₁.trajectory.pull i j₁ v₁ w₁ h₁
  rw [d] at b₁
  exact ⟨a₁,b₁⟩

end Ship

end
end FastLDMI.Gliding
