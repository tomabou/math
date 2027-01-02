import NR15.Tier.SrPostBill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
   {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect
namespace Dual
variable {v v' : View F} {J : Matrix (Fin n) (Fin n) F}
variable {s : View F}
variable {r : Route F n Y} {o l : ℕ} {init : Fin n → ℤ}
open NR53.Phys.Reader.Collect.ByOwner

variable {owner : Mem ℕ} {tag : Fin n → Y} {w : Mem F}
  {η : Fin n → F}
variable {b₀ : Canvas F} {d₀ : Header}

variable {probe' : ℕ → Fin n → F}
open Observed

theorem authorized [NeZero n] (e : Exit pivot price delay K arm color z y A root W N L)
    (t : ∀ i, TrueDepth (piles n y i)) (g : Scale n a m y)
    (u : Observed.Source n a y) (m₀ : m ≤ 4*a+2)
    (out : Outbook τ q a J M p color (thin y)) :
    Terminal.Licensed n a y := by
  obtain ⟨_,_,_,_,_,_,_,c,_,d⟩ := e.reached
  have r : a ≤ n := g.height.symm.trans_le c.root.data.bound
  exact ⟨u,u.grant out,Terminal.quota g r m₀,r,
    (stack_limit (z:=y) out).trans (compact_limit (z:=y) c d t g.bands)⟩

theorem allowed [NeZero n] (h : Segment r color o l pivot)
    (b : Laid τ r o l pivot a color κ π p G z)
    (e : Scale n a m (zeroInput τ a κ π))
    (j : Clearance τ r o l pivot color z L)
    (v : m+1 ≤ 4*a+2) :
    Terminal.Licensed n a (conclude z) := by
  obtain ⟨x,q⟩ := done h b e
  unfold Laid at b
  obtain ⟨N,j⟩ := j
  exact authorized j b.depth x q v b.run.next

theorem polished [NeZero n] (h : CheckPoint τ r a color init o κ π p) :
    Gauge.Station τ r a color init o (Gauge.resume κ π) (Gauge.charges κ π)
      (Gauge.quotes κ π) (Gauge.turn τ κ π 1) := by
  have c : CheckPoint τ (Gauge.shifted r 1) a color init o κ π p := by
    obtain ⟨β,D,M,z⟩ := h.table
    refine ⟨⟨β,D,M,?_⟩,h.used⟩
    simp only [Gauge.shifted,Gauge.relabel_one]
    exact z
  exact (Gauge.following c (Gauge.PairMap.one τ)
    (fees:=padAxes π 0) (fun i => (pad_axis _ _ i).symm)).next

end Dual
end NR15.Small.Screen

