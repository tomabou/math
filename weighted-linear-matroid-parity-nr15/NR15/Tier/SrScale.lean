import NR15.Tier.SrPicture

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


structure Scale (n a t : ℕ) (z : Cabinet F) : Prop where
  width : cols z = n
  height : rows z = a
  bands : Bands.Ordered n z
  runs : Collect.runs n (Roll.layer z) ≤ t * (8*n)
  top : ∀ i : Fin n, (z.2 i.val).2.1 ≤ t * ((n+1)*n+n)

theorem Scale.move (e : Scale n a m z) (w : Walk R z P y) :
    Scale n a (m+1) y := by
  refine ⟨(congrArg Prod.fst w.finished.2.2).trans e.width,
    (congrArg Prod.snd w.finished.2.2).trans e.height,e.bands.walk w,?_,?_⟩
  · rw [Nat.add_mul,one_mul]
    exact w.runs_bound.trans (Nat.add_le_add_right e.runs _)
  intro i
  rw [Nat.add_mul,one_mul]
  exact (w.height i).trans (Nat.add_le_add_right (e.top i) _)

theorem Scale.transfer (e : Scale n a m z) (g : Bridge n z y) (t : cols y = n) :
    Scale n a m y := by
  refine ⟨t,g.row.symm.trans e.height,g.ordered e.bands,g.runs.symm.trans_le e.runs,?_⟩
  intro i
  exact (g.links i).height.symm.trans_le (e.top i)

def zeroInput (τ : Reprice.Task X n) (a : ℕ) (κ : Replace.Packet F) (π : Fin n → ℤ) :=
  localInput (emptyPage n a (stamp τ) (padAxes π 0) κ) (fun _ => 0) 0 0

theorem transfer_input
    (h : Scale n a m (zeroInput τ a κ π))
    (e : thin z = localInput (emptyPage n a (stamp τ) (padAxes π 0) κ) u α budget) :
    Scale n a m z := by
  have g : Bridge n (zeroInput τ a κ π) z := by
    refine ⟨?_,?_,?_⟩
    · change _ = rows (thin z)
      rw [e];rfl
    · intro i
      change _ = pins (thin z) _
      rw [e];rfl
    intro i
    refine ⟨?_,?_⟩
    · change _ = (piles n (thin z) i).2.1
      rw [e];rfl
    intro j _
    change _ = ((piles n (thin z) i).2.2 j).2.1
    rw [e];rfl
  have v : cols z = n := by
    change cols (thin z) = n
    rw [e];rfl
  exact h.transfer g v

theorem scaled (b : Laid τ r o l pivot a color κ π p G z)
    (h : Scale n a m (zeroInput τ a κ π)) :
    Scale n a (m+1) (conclude z) := by
  unfold Laid at b
  obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := b.ready
  exact (transfer_input h b.run.input).move (Front.walk a.ready)

end Dual
end NR15.Small.Screen

