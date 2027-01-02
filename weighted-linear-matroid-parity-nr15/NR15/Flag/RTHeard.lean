import NR15.Flag.RTAudible
import NR15.Flag.RTAdvance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Z Z' : List (Fin n)} {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
  {S : Finset (Fin n)}
local notation "r₀" => Old.replay τ y H₀
local notation "c₀" => rowBits n (Refill.File.rows y)

local notation "R₀" => fun i j => Recording.label τ i = Recording.label τ j

set_option maxHeartbeats 700000
theorem heard (h : Kept (Listening R₀ (↑S) (Refill.tag y n).Known)
      r 0 α π p (tones n y.rows) T A₀)
    (sz : y.count = α.nodes) (v : α.zone = Set.univ) (f : FitsInside α A₀ J)
    (d : respects (Recording.label τ) α) (u : ∀ i, π i = y.table.2 i.val)
    (l : physical H₀ = J) :
    Seen (Recording.label τ) S π H₀ r₀ y.count := by
  intro k z w
  have hi : k+1 ≤ α.nodes := z.trans_eq sz
  obtain ⟨β,q,U,B,y₁,x,j,t,a⟩ := NR15.Radius.clip h f d (Refill.odd _ _) hi
  rw [v] at x
  have y₂ := quiet y₁
  have q₁ : y.price n (k+1) = q := by
    rw [← j,← Nat.zero_add β.nodes]
    exact funext fun i => previous y₂.taped (by intro k u;omega) (fun i _ => u i) i
      (by rw [x];exact Set.mem_univ _)
  have g : Prior τ y r π J H₀ (k+1) β U B := by
    refine ⟨?_,x,j,t,a,?_,prior_labels y₂.taped t x j⟩
    · change Kept _ _ _ _ _ (y.price n (k+1)) _ _ _
      rwa [q₁]
    change basis n y.tape (k+1) = mat B
    rw [← j,← Nat.zero_add β.nodes,under y₂.taped];rfl
  have dom (i) (s : i ≤ k) : Domain (Recording.label τ) y.tape i :=
    domains (Phys.Reader.binary τ) y₂.taped t (by intro o h;omega) (Nat.zero_le i)
      (by rw [Nat.zero_add,j];omega)
  obtain ⟨Z,m,o,q₀,b,c⟩ := last_audible y₁ (Nat.zero_le k) (by omega) w
  refine ⟨Z,m,o,fun i p j r => q₀ i p j
    ((dom k le_rfl).closed i (b i p).2 j (.inl r)) r,b,?_⟩
  have y₀ : raw B Z = push ((r₀).basis (k+1)) (H₀.C (term F Z.reverse)) := by
    have e := g.tape.clean.built
    have w : (form B).C (term F Z.reverse) = H₀.C (term F Z.reverse) := by
      apply OnAxes.form_eq (Spin.term_in (L:=(r₀).zone k)
        (fun i d => (b i (List.mem_reverse.mp d)).2))
      intro i e j z
      change physical (form B) i j = physical H₀ i j
      have a₀ : (r₀).owner (k+1) i = (r₀).owner (k+1) j :=
        (owner_join (fun _ => by simp [Recording.label]) dom).mpr (.inr ⟨e,z⟩)
      exact (a _ _ ((g.same _ _).mp a₀)).trans (congrArg (fun f => f i j) l.symm)
    rw [raw,factor e.operator (vac_ne e.confined.one),e.confined.one,mul_one,w,g.basis]
  rw [← y₀]
  change Reaches (y.price n (k+1)) _ _
  rwa [q₁]


end NR15.Flag.RT
