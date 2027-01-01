import FastLDMI.Audit.Mass.Launch
import FastLDMI.Audit.Mass.Sector
import FastLDMI.Window.Convoy.Book

/-! # A packet changes only its own sector in the current ambient table -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Gliding Distance Numeric Numeric.Dispatch
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Numeric.Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {β : MM.Bank} {ε γ : ℝ}
  {α : I → ℤ} {y₀ : Numeric.Face T I K} {order : List W}
  {v : Axis (Axes T I)} {t₀ : Axis T} {w₀ : Axis W}
  {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

open Shelf Ship
variable [DecidableEq K] {U : Type} [Fintype U] [DecidableEq U]
    {e : U → Axes T I} {g : Axes T I → U} {a₀ : Axis U} {w : W}
    {m r κ : ℕ} {s : Finset U} {p : Ship.Packet (Axes T I) K}

variable [Fintype W]

theorem attach (a : Billed B D S w x X n r γ ε N p)
    (e : v.len+1 ≤ N) (d : (reach B D w).Nonempty)
    (f : Alt y.B)
    (k : ∀ i ∈ reach B D w, y.q i = x.q i)
    (b : (r:ℤ) ≤ u) :
    mass (Tiles.attach v p y).value.q ≤ mass y.q + Fintype.card (Axes T I) * (4*u) := by
  obtain ⟨a,h⟩ := a
  obtain ⟨L',b',c,j⟩ := a.solved.action
  have h₀ := room a.box e
  rw [Boxes.Box.ax,Boxes.length] at h₀ c
  obtain ⟨_,g,_⟩ := Tiles.attach_ok a.area a.box j c f e h₀ d b'.applied.localView
  refine weld a.box.2 k g (t:=p.answer.2.1) rfl (h.trans ?_)
  apply add_le_add_right
  have size : Fintype.card (Fin p.box.n) ≤ Fintype.card (Axes T I) :=
    Fintype.card_le_of_injective p.box.out a.box.2.inj
  exact mul_le_mul (by exact_mod_cast size) (by omega) (by omega) (by positivity)

theorem jobs (h : Flight.Fleet β ε γ) (m : v.len+1 ≤ N)
    (q : Start B D y₀.chart x X n) (all : ∀ e, e ∈ order)
    (z : Numeric.Query data B y₀ F true none)
    (width : B.Width y₀.chart F true (B.limit none order) σ) (a : w ∈ F) :
    let t := Convoy.book w₀ v β B D x y₀.chart.live F σ
    ∃ p, t.value w = some p ∧ Billed B D y₀.chart w x X n (σ w) γ ε N p := by
  dsimp only [Convoy.book]
  rw [Cells.tab_at,Cells.ifHere_eq _ _ _ _ a]
  exact bill h m q ((Ruler.independent z).2.1 a)
    (Shelf.nonempty q z a rfl) (Ship.legal all z a (width.bound w a))


end
end FastLDMI.Audit.Mass
