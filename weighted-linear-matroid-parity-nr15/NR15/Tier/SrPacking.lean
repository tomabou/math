import NR15.Tier.SrScale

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


theorem packing (h : Scale n a m y)
    (q : Observed.Source n a y) (g : Ground n (stamp τ) y)
    (t : ∀ i, TrueDepth (piles n y i))
    (i : s.1.1.1 = thin y) (e : s.2.2 = cap (cols y) (rows y) y) :
    let κ := record (thin y)
    let π := leafPrice n (thin y)
    let p := evalAt n (thin y).1.1.1.2
    Core τ a κ π p (resume s) ∧ Scale n a m (zeroInput τ a κ π) := by
  let κ := record (thin y)
  let π := leafPrice n (thin y)
  obtain ⟨l,u⟩ := read_piles q.rapid g t (padAxes π 0) a
  have d : cols (thin y) = n := h.width
  have v : (thin y).1.1.1.1.1 = (n,a) := q.size
  rw [h.width,h.height] at e
  have r : Bridge n y (zeroInput τ a κ π) :=
    bridged h.height (skim_input _ _ _ _ _ (fun _ _ _ => 0) _ _ _) l u
  refine ⟨⟨?_,?_,?_,?_,?_⟩,h.transfer r rfl⟩
  · change s.1.1.1.1.1.1.1.1 = _
    rw [i,v]
  · change heads (cols s.1.1.1) s.1.1.1 = _
    rw [i,d]
    exact l.symm
  · exact e.trans u.symm
  · change Stable n a s.2.2
    rw [e];exact cap_stable ..
  change tab 0 (cols s.1.1.1) s.1.1.1.1.1.1.2 = _
  rw [i,d,Observed.pad_tab]
  rfl

theorem done (h : Segment r color o l pivot)
    (b : Laid τ r o l pivot a color κ π p G z)
    (e : Scale n a m (zeroInput τ a κ π)) :
    Scale n a (m+1) (conclude z) ∧ Observed.Source n a (conclude z) := by
  have d := scaled b e
  unfold Laid at b
  exact ⟨d,b.source h.formation.joined (transfer_input e b.run.input).bands⟩

end Dual
end NR15.Small.Screen

