import FastLDMI.Audit.Mass.Drift
import FastLDMI.Window.Ship.Packet

/-! # The local travel bound follows the actual individual search -/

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

theorem sail (h : Flight.Fleet β ε γ) (m : a₀.len ≤ N)
    (q : Start B D S x X n)
    (k : Here B D S w e g s) (j : 0 ≤ u) :
    let a := Shelf.search a₀ β e g s x u
    mass a.value.2.1.q ≤ mass (x.q ∘ e) + Fintype.card U * (2*u) := by
  obtain ⟨L,d₀⟩ := deck q k j
  obtain ⟨v,_⟩ := Epoch.travel_ok h m d₀.1
  obtain ⟨M,A,p,_⟩ := v.history
  refine travel p v.bound ?_
  intro i
  change |Ferry.height u (Dock.idle (g ∘ mate ∘ e) s) (x.q ∘ e) i - (x.q ∘ e) i| ≤ _
  unfold Ferry.height
  split <;> exact abs_le.mpr (by constructor <;> omega)

theorem launch (h : Flight.Fleet β ε γ) (m : a₀.len ≤ N)
    (q : Start B D S x X n)
    (z : Recode.Zone (· ∈ reach B D w) e g) (p : w ∈ B.verts) (j : 0 ≤ u) :
    let a := Ship.launch a₀ β B w e g x S.live u
    mass a.value.2.1.q ≤ mass (x.q ∘ e) + Fintype.card U * (2*u) := by
  obtain ⟨⟨x',d,r,y⟩,k⟩ := Cells.stage a₀ z q.forest q.alt (sealed q p)
  have z₀ : Start B D S x' X n := by
    refine ⟨q.valid,q.alt,by rw [d];exact q.price,q.grid,by rw [d];exact q.placed,y⟩
  have b : Here B D S w e g (tickets a₀ e B w S.live).value :=
    ⟨p,z,tickets_at a₀ e B w S⟩
  obtain ⟨a,_⟩ := Ship.prepare a₀ β B w e g x x' S.live u r k
  have g₀ := sail h m z₀ b j
  dsimp only at g₀ ⊢
  rw [a]
  simpa only [d] using g₀

def Billed (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (S : Chart T I K)
    (w : W) (x : Store (Axes T I) K) (X : Matrix (Axes T I) (Axes T I) K)
    (n r : ℕ) (γ ε : ℝ) (N : ℕ) (p : Ship.Packet (Axes T I) K) :=
  Permit B D S w x X n r γ ε N p ∧
  mass p.answer.2.1.q ≤ mass (x.q ∘ p.box.out) +
    Fintype.card (Fin p.box.n) * (2*(2*(r:ℤ)))

theorem bill (h : Flight.Fleet β ε γ) (m : v.len+1 ≤ N)
    (q : Start B D S x X n) (a : w ∈ B.verts) (b : (reach B D w).Nonempty)
    (t : (twice B).Legal (Dock.wait w (2*(r:ℤ)).toNat)) :
    ∃ p, (ask w₀ v β B D x S.live w r).value = some p ∧ Billed B D S w x X n r γ ε N p := by
  obtain ⟨k,c,d,f⟩ := Boxes.form_ok v b
  have z := room d m
  obtain ⟨o,_⟩ := move (v:=k.ax) q d.2 a h (by omega : k.ax.len ≤ N) t (by omega)
  simp only [ask,Boxes.sector_val,c]
  exact ⟨_,rfl,⟨rfl,d,o⟩,launch h (by omega : k.ax.len ≤ N) q d.2 a (by omega)⟩


end
end FastLDMI.Audit.Mass
