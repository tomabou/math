import NR53.OrioleFreightStack
import NR53.OrioleLowerPivots

/-! The executable data sent to the reader are just the marked cabinet, the board, and two bit arrays built from the answer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
variable {μ : Fin n → Fin n} {peel : Reduce.Peel.State F}
open Repair.Actual
open Repair.Actual.Gauge
variable {board : Flip.Board F}
open Repair Phys.Reader.Collect.Splitter
variable {r₀ h : ℕ} {old : Cabinet F} {ρ : Fin n → ℕ}
  {flags : WaveFlags}
namespace Stock

def shipment (n m r : ℕ) (c : Stock F) (x₀ : Cabinet F) (y₀ : Tableau F)
    (b : Addr) (u₀ : Mem ℕ) (l : Answer) (v : Recovery.Extract.Readout F) : Departure F :=
  ((c,x₀),y₀.1,(u₀,c.virtual),
    Mark.live (Mark.route m n b u₀) v.1.2.2.2,Mark.units r b.2.2 l v.2)

def actual (n m r : ℕ) (c : Stock F) (x₀ : Cabinet F) (y₀ : Tableau F)
    (b : Addr) (u₀ : Mem ℕ) (l : Answer) (v : Recovery.Extract.Readout F) :=
  let z := Observed.stack n (c.strip x₀)
  (primed n y₀.1 z u₀ c).attach m r b l v

set_option maxHeartbeats 630000 in
theorem Stage.send [NeZero n]
    (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (w : Background n N d r₀ c x₀)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q₀)
    (sol : Residual k₀ o (m+n) r l (startHubs R x₀.1.1) (others R g₀) e₀
      (axisPrice n x₀) (Front.paint n x₀.1.1) (matrixForm D₀.form) Q₀ t₁.keys.fee v) :
    let z := Observed.stack n (c.strip x₀)
    let x := actual n m r c x₀ y₀ b u₀ l v
    let L := scope R (others R g₀)
    c.1.1.1 = n ∧ Dispatch (shipment n m r c x₀ y₀ b u₀ l v) r₀ (H+2) d N ∧
    Wave.Stock x (columns n x₀) (Uncut.thin (c.strip x₀)).2
      (Roll.depth (Roll.layer (c.strip x₀))) r₀ N ∧
    Stature n (Bands.colors n x.board.2.1) (H+2) d x.job.1 ∧
    ∃ Y : Upper (Fin n), ∃ P A₀, Y.zone = L ∧
      Wave.Requesting x false Y (isolate L root) root (rawFee n z.2.2)
        (axisPrice n x₀) (columns n x₀) P A₀ (matrixForm D₀.form)
        (Wave.chosenSet x m b v) (removed e₀ (chosen r v.2.2)) := by
  obtain ⟨Y,P,A₀,z,g,tr,_⟩ := h.image.launch h.display j₁ h.request.saved h.request.away sol
  obtain ⟨a,f,u,q⟩ := h.shipping w j₁ tr (shipment n m r c x₀ y₀ b u₀ l v).2.2
  exact ⟨a,f,u,q,Y,P,A₀,z,g⟩

/-! Count deleted singleton addresses, including when no deletion occurs. Strict improvement forces at least two addresses. -/
theorem length_lost {I T : Selection r} {g : ↥I → Fin n} (h : Function.Injective g)
    (j : T ⊆ I) : (singles (removed g T)).length = I.card - T.card := by
  rw [singles,List.length_reverse,length_toList,removed,card_image_of_injective _ h,
    ← card_sdiff_of_subset j]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · exact fun i e => mem_sdiff.mpr ⟨i.property,(mem_filter.mp e).2⟩
  · exact fun _ _ _ _ a => Subtype.ext a
  intro k z
  obtain ⟨e,f⟩ := mem_sdiff.mp z
  exact ⟨⟨k,e⟩,mem_filter.mpr ⟨mem_univ _,f⟩,rfl⟩

theorem Stage.improves
    (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (sol : Residual k₀ o (m+n) r l (startHubs R x₀.1.1) (others R g₀) e₀
      (axisPrice n x₀) (Front.paint n x₀.1.1) (matrixForm D₀.form) Q₀ t₁.keys.fee v)
    (p : (chosen r v.2.2).card < (chosen r l.2).card) :
    let ws := singles (removed e₀ (chosen r v.2.2))
    2 ≤ ws.length ∧ ws.length = (chosen r l.2).card - (chosen r v.2.2).card := by
  have d₀ := length_lost h.request.gates sol.2.2.2.1
  have a : (chosen r v.2.2).card + 2 * o.1.profit v.1.1 = (chosen r l.2).card :=
    sol.2.2.2.2.2.1
  exact ⟨by omega,d₀⟩

/-! A strict decrease supplies the eligibility of the lower algorithm on its actual array, and the precise number of old and singleton pivots. -/
set_option maxHeartbeats 520000 in
theorem Stage.loadout [NeZero n]
    (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (w : Background n N d r₀ c x₀)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q₀)
    (sol : Residual k₀ o (m+n) r l (startHubs R x₀.1.1) (others R g₀) e₀
      (axisPrice n x₀) (Front.paint n x₀.1.1) (matrixForm D₀.form) Q₀ t₁.keys.fee v)
    (p : (chosen r v.2.2).card < (chosen r l.2).card) :
    let x := actual n m r c x₀ y₀ b u₀ l v
    let M := (Uncut.thin (c.strip x₀)).2
    let D := Roll.depth (Roll.layer (c.strip x₀))
    c.1.1.1 = n ∧ Dispatch (shipment n m r c x₀ y₀ b u₀ l v) r₀ (H+2) d N ∧
    Wave.Allowed x M r₀ N ∧ logFactor D ≤ 8*logFactor (200*N) ∧
    Stature n (Bands.colors n x.board.2.1) (H+2) d x.job.1 ∧
    ∃ Z, Wave.Eligible x M D Z ∧
      (Flip.build x.flipArg).2.1.1 = Z.length + ((chosen r l.2).card - (chosen r v.2.2).card) ∧
      Z.length ≤ 2 * usedLabels (m+n) v.1 := by
  obtain ⟨a,f,u,q,Y,P,A₀,_,g⟩ := h.send w j₁ sol
  obtain ⟨two,x⟩ := h.improves sol p
  obtain ⟨b,Z,l₀,z,j⟩ := g.pivots u two
  exact ⟨a,f,b,u.depth,q,Z,l₀,z.trans (congrArg (Z.length + ·) x),j⟩

end Stock

end NR53.Branched.Rescan.Period
