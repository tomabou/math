import NR15.Flag.VesselAdvance
import NR15.Flag.EntranceWeight
import NR15.Flag.ClockPins
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F}
    {y z : ℝ}

variable {a : Fold.Panel F} {z₀ : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F} {b : ℕ} {G L₀ : Grid F}
    {st : Status F} {w₀ : Cassette.Record F}
    {B : TagTree.Array} {H : Mem Card}
    {Δ : ℤ} {j₀ : ℕ} {r₁ : Bundle.Packet}
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ}
    (r₀ : Profile a x job f)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (g : Ridge.Beat p q q₀ d n)
open Ordered.Pale

variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
    {Ψ : ℕ → Dual F (Fin N → F)} {page : Page F}
open NR15.Root Ridge

def height (p : Level.Sound N x) (q : Fold.Slot x) (d : Bool) :=
  Bottom.limit p q - (if d then 0 else 4)

/-- The stage-local register and the semantic end of the latest stroke. -/
structure Coffer (p : Level.Sound N x) (K : ℕ) (t : Fold.Slot x → ℕ) (s : Fin N → ℤ)
    (ξ : Mem ℕ) (E : Pullback F N) (V : Publication F N (Fin m))
    (Ψ : ℕ → Dual F (Fin N → F)) (q : Fold.Slot x) (d : Bool)
    (b : Chamber.Cell F N m) (D : Station.Stroke F N)
    (B : TagTree.Array) (L : Grid F) : Prop extends Ramp.Rim p K t q d b D where
  ready : Chamber.Live x V s b
  clear : TF.Blank b.packet
  evidence : Bundle.Resides b.data b.packet Fin.val B b.limit (height p q d)
  emitted : Chamber.emits x E s (fun i => ξ i.val) p Ψ q d L b
  names : Crossing.support b.packet false ⊆ keepers K p t q
  lower : Zone.openAt K (address K p t q) ≤ b.limit
  upper : d = false → b.limit ≤ Zone.openAt K (address K p t q)+K

variable (done₀ : Chamber.Done s (fun i => ξ i.val) E V job f p q₀ K J l W₀ W₁
      D page B k Ψ d u.1)
    (rim : Ramp.Rim p K t₀ q₀ d W₁ D)
include done₀ rim in
theorem coffer
    (old : Crossing.support W₀.packet false ⊆ keepers K p t₀ q₀)
    (warm : Zone.start K (address K p t₀ q₀) ≤ W₀.limit)
    (low : Zone.openAt K (address K p t₀ q₀) ≤ W₁.limit)
    (high : d = false → W₁.limit ≤ Zone.openAt K (address K p t₀ q₀)+K)
    (bill : k ≤ height p q₀ d) :
    Coffer p K t₀ s ξ E V Ψ q₀ d W₁ D u.1.1.2.1 u.1.2 :=
  ⟨rim,done₀.result,done₀.blank,done₀.stores.grow (fun _ _ => rfl) le_rfl bill,
    done₀.emits,stage_retains done₀.step old warm rim.cap,low,high⟩

include done₀ in
theorem incoming
    (dims : N ≤ K)
    (old : Crossing.support W₀.packet false ⊆ keepers K p t₀ q₀)
    (low : Zone.openAt K (address K p t₀ q₀) ≤ W₀.limit)
    (high : W₀.limit ≤ Zone.openAt K (address K p t₀ q₀)+d.toNat*K)
    (bill : k ≤ height p q₀ d)
    (top : W₁.limit ≤ W₀.limit+W₁.data.n)
    (axis : W₁.pivot = Fold.hub p q₀)
    (level : W₁.level = Ramp.heightAt q₀ d)
    (pivot : D.pivot = Fold.hub p q₀)
    (mark : Station.named D = Ramp.markAt p K t₀ q₀ d) :
    Coffer p K t₀ s ξ E V Ψ q₀ d W₁ D u.1.1.2.1 u.1.2 := by
  have u₀ : W₁.data.n+1 ≤ N := by
    simpa using done₀.result.inside.width (S:=Finset.univ) (by intro i _;simp)
  have h₀ : Zone.start K (address K p t₀ q₀) ≤ W₀.limit :=
    (Nat.le_add_right _ _).trans low
  have t₁ : W₁.limit ≤ Zone.endAt K (address K p t₀ q₀) := by
    unfold Zone.endAt Zone.span
    unfold Zone.openAt Zone.start Zone.mark at high
    cases d <;> simp only [Bool.toNat_true,Bool.toNat_false,zero_mul,one_mul] at high <;> omega
  apply coffer done₀ ⟨axis,level,pivot,mark,t₁⟩ old h₀ (low.trans done₀.step.up) _ bill
  intro y
  rw [y,Bool.toNat_false,zero_mul] at high
  omega

theorem raised (p : Level.Sound N x) (q : Fold.Slot x) :
    height p q false + 4 = height p q true := by
  have h : Bottom.tax p q ≤ Bottom.limit p q :=
    single_le_sum (f:=Bottom.tax p) (fun _ _ => Nat.zero_le _) (Bottom.own_tax p q)
  unfold Bottom.tax at h
  simp only [height,ite_true,Bool.false_eq_true,ite_false]
  omega

variable (w : Coffer p K t₀ s ξ E V Ψ q₀ d W₁ D B L₀)
    (cal : Begins x A job f pay s V 0)
    (inc : Growing N x 0) (dye : Paint x s)
include w
theorem Coffer.active :
    Crossing.support W₁.packet false ⊆ Zone.arms K (rank p q₀) :=
  fun _ h => keeper (w.names h)

include r₀ cal inc dye in
theorem Coffer.carded (last₀ : d = late q₀) :
    ∃ θ, Manifest x V s (Fold.top q₀) (Fold.hub p q₀) W₁.data
      (Chamber.card ((a,q₀.val),W₁.packet)) B (Zone.endAt K (address K p t₀ q₀))
      (Bottom.limit p q₀) θ := by
  obtain ⟨θ,y⟩ := Chamber.issued_card r₀ cal inc dye w.ready
    (w.level.trans (by rw [last₀,Ramp.Rim.last_lev p q₀])) w.axis w.evidence
  exact ⟨θ,y.grow (fun _ _ => rfl) w.cap (Nat.sub_le ..)⟩

end NR15.Flag.Aux.Vessel
