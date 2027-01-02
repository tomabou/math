import NR53.OrioleScreenFrame
import NR53.MerlinScaleLength
import NR53.MerlinStampActual
import NR53.MerlinLengthAll

/-! The actual untrimmed display supplies the alternating form, signs and top-level pin assignment for the next principal pivot. -/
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

namespace Stock

set_option maxHeartbeats 560000 in
theorem view_closed
    (t : Phys.View C root (piles n x₀) (Wedge.home R) D₀.B f)
    (fix : ∀ i, root (root i) = root i) (i) :
    i ∈ scope R S₀ ↔ root i ∈ scope R S₀ := by
  have u := t.covers (root i) i (fix i)
  have z : R.ofAxis (root i) = R.ofAxis i := by
    simpa only [Wedge.home,R.own] using congrArg R.ofAxis u
  change R.ofAxis i ∈ S₀ ↔ R.ofAxis (root i) ∈ S₀
  rw [z]

set_option maxHeartbeats 560000 in
theorem Traceable.wave_input (h : Traceable R S₀ x₀ c t₁ b u₀ root y₀)
    (v₀ : c.Present x₀ R (columns n x₀) d m N)
    (l₀ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R S₀ Q₀)
    (units : ∀ i, b.2.2 i.val.val = (e₀ i).val)
    (away : ∀ i, e₀ i ∉ scope R S₀)
    (sol : Residual k₀ o (m+n) r l (startHubs R x₀.1.1) S₀ e₀
      (axisPrice n x₀) (Front.paint n x₀.1.1) (matrixForm D₀.form) Q₀ t₁.keys.fee v) :
    let a := wave n c x₀ y₀ u₀
    ∃ X : Upper (Fin n), ∃ P A₀, X.zone = scope R S₀ ∧
      Wave.Requesting (a.attach m r b l v) false X (isolate (scope R S₀) root) root (leafPrice n (c.strip x₀))
        (axisPrice n x₀) (columns n x₀) P A₀ (matrixForm D₀.form)
        (Wave.chosenSet a m b v) (removed e₀ (chosen r v.2.2)) := by
  obtain ⟨pieces,w⟩ := h.branches
  obtain ⟨_,_,cfg⟩ := h.casting
  obtain ⟨_,_,t,j⟩ := h.matrix
  obtain ⟨X,P,A₀,s,g⟩ := l₀.screen w v₀ cfg t h.pins h.outside h.still
  have legal : Legal (axisPrice n x₀) (signs (columns n x₀)) (matrixForm D₀.form) :=
    fun i => (w.root.priced i).lower
  exact ⟨X,P,A₀,s.cover,Screen.pivot (γ:=columns n x₀) (t₁:=t₁) (R:=startHubs R x₀.1.1)
    s g D₀.form legal j h.prices h.owners h.outside h.fixed (fun i m => (view_closed t h.fixed i).mp m) units away sol⟩

end Stock

/-! A legal display excludes each surviving singleton from the pair forest. Its physical gate determines the unique outside root. -/
section
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
namespace Stock

theorem Entrance.away
    (v₀ : Entrance (startHubs R x₀.1.1) x₀ g₀ q₀ r l e₀ b.2.2 opt) (i) :
    e₀ i ∉ scope R (others R g₀) := by
  obtain ⟨j,t,h⟩ := (v₀.cover _).mp ⟨i,rfl⟩
  change ¬¬g₀ (R.hub (R.ofAxis (e₀ i)))
  have u : R.ofAxis (q₀ j) = R.ofAxis j := (v₀.display.single j t).mate.1
  have k : R.hub (R.ofAxis j) = j := v₀.display.head j t
  rw [← h,u,k]
  exact not_not.mpr t

theorem sides_count (n : ℕ) (x₀ : Cabinet F) :
    Fintype.card {i // columns n x₀ i = true} = rowCount (columns n x₀) := by
  rw [Fintype.card_subtype]
  congr 1
  ext i
  rw [mem_filter,Bands.in_rows]
  simp

structure Stage (R : Hubs D₀ G) (x₀ : Cabinet F) (c : Stock F)
    (t₁ : Palette n m) (b : Addr) (u₀ : Mem ℕ) (root : Fin n → Fin n)
    (y₀ : Tableau F) (g₀ : Fin n → Prop) (q₀ : Fin n → Fin n)
    (r : ℕ) (l : Answer) (e₀ : ↥(chosen r l.2) → Fin n)
    (opt : ℕ × ℕ × Bool) (H N d : ℕ) : Prop where
  image : Traceable R (others R g₀) x₀ c t₁ b u₀ root y₀
  display : c.Present x₀ R (columns n x₀) d m N
  cutoff : d+1 ≤ c.bound
  grant : c.ReadyOn x₀ t₁ (columns n x₀) R (others R g₀) H d
  request : Entrance (startHubs R x₀.1.1) x₀ g₀ q₀ r l e₀ b.2.2 opt
  locate : ∃ a : Layout m (chosen r l.2) n, Names a b

/-! Execute the uniform search and feed the produced singleton and pair masks to the clipped forest without supplying either selection as an argument. -/
def Active (n m r : ℕ) (c : Stock F) (x₀ : Cabinet F) (b : Addr) (u₀ : Mem ℕ)
    (root : Fin n → Fin n) (y₀ : Tableau F) (l : Answer)
    (e₀ : ↥(chosen r l.2) → Fin n) (v : Recovery.Extract.Readout F)
    (Y : Form F (Fin n → F)) (L : Set (Fin n)) :=
  let a := wave n c x₀ y₀ u₀
  ∃ X : Upper (Fin n), ∃ P A₀, X.zone = L ∧
    Wave.Requesting (a.attach m r b l v) false X (isolate L root) root (leafPrice n (c.strip x₀))
      (axisPrice n x₀) (columns n x₀) P A₀ Y
      (Wave.chosenSet a m b v) (removed e₀ (chosen r v.2.2))

theorem Stage.go (v₀ : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (kp : 0 < k₀) (de : 0 < δ) (sub : SubtreeEstimate δ) (machine : Engine F k₀ δ) :
    let y := start c x₀ d r l b.2.2 opt
    let t := machine.code.run y
    ∃ Q, Multiple δ machine.machine.small H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q ∧
      Residual k₀ (Packing.dispatch (order y)) (m+n) r l
        (startHubs R x₀.1.1) (others R g₀) e₀ (axisPrice n x₀) (Front.paint n x₀.1.1)
        (matrixForm D₀.form) Q t₁.keys.fee t.1 ∧
      Active n m r c x₀ b u₀ root y₀ l e₀ t.1 (matrixForm D₀.form) (scope R (others R g₀)) ∧
      machine.paid (smallFee δ H N) (rowCount (columns n x₀)) N d (13*n) y := by
  obtain ⟨pieces,z⟩ := v₀.image.branches
  obtain ⟨Q,h,g,j⟩ := tight v₀.request v₀.display z v₀.cutoff v₀.grant kp de sub machine
  exact ⟨Q,h,g,v₀.image.wave_input v₀.display h v₀.request.saved v₀.request.away g,j⟩

end Stock
end

end NR53.Branched.Rescan.Period
