import NR15.Tier.SrLoc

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


def Clearance (τ : Reprice.Task X n) (r : Route F n Y) (o l : ℕ) (pivot : Fin n)
    (color : Fin n → Bool) (z : Cabinet F) (L : Matrix (Fin n) (Fin n) F) :=
  ∃ N, Exit pivot (r.price o) (r.delay o l) (focus r o l) (r.columns o l)
    color z (conclude z) (Uncut.change (marked r o l pivot) (r.basis o))
    (Recording.label τ) (r.basis o) N L

theorem shift (h : Segment r color o l pivot) (w : Point τ r a color init o κ π p G)
    (b : Laid τ r o l pivot a color κ π p G z)
    (j : Clearance τ r o l pivot color z L) :
    let y := thin (conclude z)
    Point τ r a color init (o+l) (record y) (leafPrice n y) (evalAt n y.1.1.1.2)
      (exiting L pivot (r.columns o l)) := by
  obtain ⟨β,M,e⟩ := w.table
  obtain ⟨N,j⟩ := j
  have v := e.replace (only_inside (joins h).merge)
  unfold Laid at b
  have c := h.continue_at w.check
    (b.run.next.replace (result_agrees h.confine)) b.run.charge
  obtain ⟨γ,u⟩ := Screen.finish v b h.formation (joins h) j
  have f := u.replace (result_agrees h.confine)
  rw [r.limit_eq,← h.price,← h.raw,← h.basis] at f
  exact ⟨⟨γ,N,f⟩,c.used⟩

theorem by_road (h : Segment r color o l pivot)
    (b : Laid τ r o l pivot a color κ π p G z)
    (i : Saw s z k (marked r o l pivot) (r.contact o) G (ray r o l pivot) probe) :
    ∃ L v m, Clearance τ r o l pivot color z L ∧
      Saw v (conclude z) k (marked r o l pivot) (r.contact o) L (ray r o l pivot) probe ∧
      Trace s v m := by
  obtain ⟨L,N,v,m,e,u,t⟩ := depart b h.formation.joined i
  exact ⟨L,v,m,⟨N,e⟩,u,t⟩

theorem delivered (h : Segment r color o l pivot) :
    transport (exiting G pivot (r.columns o l)) (r.contact (o+l)) =
      transport G (r.contact o) := by
  rw [h.raw]
  exact restore_table (by simp [summed,h.no_pivot])

end Dual
end NR15.Small.Screen

