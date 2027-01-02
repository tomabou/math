import NR15.Flag.MenuBase
import NR15.Flag.FlatLocate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {z : Script F}
theorem placed (a : j < z.1.1) (b : i ∈ Tile.names (names z j))
    (f : ∀ k < z.1.1, i ∈ Tile.names (names z k) → k=j) :
    (recipe z).2 i = (z.1.2 j).2 i := by
  suffices u : Flatten.Placed (recipe z) i ((z.1.2 j).2 i) from u.2
  unfold recipe Flatten.table
  apply Flatten.placed
  · intro k h
    rw [slot_at h]
    intro m e q
    have r := f k h (mem_image.mpr ⟨m,mem_range.mpr e,q⟩)
    unfold value
    rw [q,r]
  refine ⟨j,a,?_⟩
  rw [slot_at a]
  obtain ⟨m,e,h⟩ := mem_image.mp b
  exact ⟨m,mem_range.mp e,h⟩

variable {q : ι → Script F} (h₀ : Budget T) (p₀ : ∀ i, (effort (q i):ℝ) ≤ T i)
include p₀ h₀

theorem paid_slots : Paid F q (slots ∘ q) T := by
  have f : Fixed F (fun x : Script F => x.1.1) := by circuit
  have e : ∀ i, ((q i).1.1:ℝ) ≤ T i :=
    fun i => (Nat.cast_le.mpr (show (q i).1.1 ≤ effort (q i) by rw [effort_eq];omega)).trans (p₀ i)
  exact (f.paid q h₀).pair (f.payTab (Fixed.num 0) Fixed.var.snd q h₀ e)

theorem paid : Paid F q (recipe ∘ q) T := by
  let a (i : ι) := (q i,slots (q i))
  let d (x : (Script F × Ids) × ℕ) := size (x.1.1,x.2)
  let f (x : ((Script F × Ids) × ℕ) × ℕ) := code ((x.1.1.1,x.1.2),x.2)
  let w (x : ((Script F × Ids) × ℕ) × ℕ) := value ((x.1.1.1,x.1.2),x.2)
  have g := (Fixed.var (F:=F) (X:=Script F)).paid q h₀
  have u : Paid F a (Flatten.table Prod.snd d (fun _ => zero F) f w ∘ a) T :=
    Flatten.paid Fixed.var.snd (by unfold d; circuit) (by circuit) (by unfold f; circuit)
      (by unfold w; circuit) h₀ (fun i => by
        have e := p₀ i
        rw [← measure] at e
        exact e)
  exact (g.pair (paid_slots h₀ p₀)).seq u

end NR15.Flag.Aux.Station.Menu

