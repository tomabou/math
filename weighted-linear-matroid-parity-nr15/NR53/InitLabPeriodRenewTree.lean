import NR53.InitLabPeriodClipping
import NR53.BranchOpen
import NR53.InitLabPeriodArmed

/-! Clipping both axes of a leaf removes the same layer. At every retained layer the two scalar corrections agree modulo two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}
variable {z₀ : Depot F} {stepCount : ℕ} {ρ₀ : Fin n → ℕ}
    {k₁ : Fin n} {h₁ h₂ g₁ g₂ : Pile F} {π₁ π₂ : ℤ} {a₂ : Bool}
    {u g : Fin n → Pile F} {v₁ : Fin n → Fin n → F}
    {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}

structure Paired (i k : Fin n) (h g : Pile F) : Prop where
  height : h.2.1 = g.2.1
  parity : ∀ (b : Bool) (j : Fin n) (p q : ℤ), p % 2 = q % 2 →
    originalPrice i j p (clipped i.val b h) % 2 =
    originalPrice k j q (clipped k.val b g) % 2

theorem Paired.empty (a : TrueDepth h₁) (b : TrueDepth h₂)
    (c : h₁.1 = 0) (d : h₂.1 = 0) : Paired i k₁ h₁ h₂ := by
  have e := a.head.mp c
  have f := b.head.mp d
  refine ⟨e.trans f.symm,fun v j p q u => ?_⟩
  rw [original_base (clip_depth _ _ a) (by rw [clip_height,e];simp),
    original_base (clip_depth _ _ b) (by rw [clip_height,f];simp)]
  exact u

theorem paired_price (i j k : Fin n) (p : ℤ)
    (a : 0 < h₁.2.1) (b : a₂ = true → 1 < h₁.2.1)
    (t : (Pile.top h₁).2.1 = k.val)
    (c : Pile.Same g₁ (Pile.pop h₁)) :
    originalPrice i j p (clipped i.val a₂ h₁) =
      originalPrice i k (p + adjust i.val j.val h₁.1) (clipped i.val a₂ g₁) := by
  obtain ⟨r,v⟩ := clip_above i.val a₂ a b
  have w := (clip_same i.val a₂ c).trans v
  have pin := (congrArg Prod.fst r.data).trans t
  rw [original_pop i j k p r.positive pin,r.len,original_eq i k _ w]

theorem adjusted_mod (i j k : Fin n) (x : ℕ) (e : π₁ % 2 = π₂ % 2) :
    (π₁ + adjust i.val j.val x) % 2 = (π₂ + adjust k.val j.val x) % 2 := by
  unfold adjust
  split <;> split <;> omega

/-! Corresponding columns in a physical leaf have the same height and the same parity after removal of the optional virtual marker. -/
theorem Paired.higher (a : 0 < h₁.2.1) (b : 0 < h₂.2.1)
    (t : (Pile.top h₁).2.1 = j.val) (r : (Pile.top h₂).2.1 = j.val)
    (c : Pile.Same g₁ (Pile.pop h₁)) (d : Pile.Same g₂ (Pile.pop h₂))
    (w : h₁.1 = h₂.1) (v : Paired i k₁ g₁ g₂) : Paired i k₁ h₁ h₂ := by
  have e : h₁.2.1 = h₂.2.1 := by
    have l : h₁.2.1-1 = h₂.2.1-1 := c.height.symm.trans (v.height.trans d.height)
    omega
  refine ⟨e,fun l k p q f => ?_⟩
  by_cases z : l = true → 1 < h₁.2.1
  · have y : l = true → 1 < h₂.2.1 := by rw [← e];exact z
    rw [paired_price i k j p a z t c,paired_price k₁ k j q b y r d,w]
    exact v.parity l j _ _ (adjusted_mod i k k₁ _ f)
  push Not at z
  have h : h₁.2.1 = 1 := by omega
  have m : h₂.2.1 = 1 := e.symm.trans h
  simp [clipped,z.1,h,m,replayUpper,scan,blankPile,originalPrice,adjust,buried,f]

theorem paired_old (a : TrueDepth h₁) (b : 0 < h₁.2.1)
    (r : Pile.Same g₁ (Pile.pop h₁)) : TrueDepth g₁ :=
  (a.below.pop b).same ⟨r.len.symm,r.height.symm,fun _ h =>
    (r.cells _ (h.trans_eq r.height.symm)).symm⟩

/-! A physical tree opens at the very same plate as its shelf. Therefore either member of a leaf follows the same path down to the common empty pile. -/
theorem paired_tree (q : Shelf s p u j L P)
    (v : Phys.Tree E root u j L v₁)
    (a : TrueDepth (u i)) (b : TrueDepth (u k₁))
    (l : i ∈ L) (eq : root i = root k₁) :
    Paired i k₁ (u i) (u k₁) := by
  induction q generalizing v₁ with
  | flat _ _ empty _ =>
    exact Paired.empty a b (empty i l) (empty _ (v.closed i l k₁ eq))
  | @high p u j L P d t _ _ _ len _ points info _ _ _ ih =>
    obtain ⟨r,h⟩ := v.opened points info
    have l' := v.closed i l k₁ eq
    have ch := info.child _ l
    have up := points.exists_at i l
    have uk := points.exists_at k₁ l'
    have pin : d.pin k₁ = d.pin i := (h.trees _ ch).closed i rfl k₁ eq
    have hi := points.from_old _ l
    have hk := points.from_old _ l'
    apply Paired.higher up uk (points.head _ l) ((points.head _ l').trans
      (congrArg Fin.val pin)) hi hk ((len _ l).trans (len _ l').symm)
    exact ih _ ch (h.trees _ ch) (paired_old a up hi) (paired_old b uk hk) rfl

theorem paired_view (q : Stacked R y pieces)
    (v : Phys.View E root (piles n y) (Wedge.home R) D₀.B v₁)
    (a : ∀ i, TrueDepth (piles n y i)) (eq : root i = root k₁) :
    Paired i k₁ (piles n y i) (piles n y k₁) := by
  have z := v.here i
  have e : {l | Wedge.home R l = Wedge.home R i} = {l | R.ofAxis l = R.ofAxis i} := by
    ext l
    change Wedge.home R l = Wedge.home R i ↔ R.ofAxis l = R.ofAxis i
    constructor
    · intro h
      simpa only [Wedge.home,R.own] using congrArg R.ofAxis h
    exact congrArg R.hub
  rw [e] at z
  exact paired_tree (q.saved (R.ofAxis i)) z (a _) (a _) rfl eq

end Bound

end NR53.Branched.Rescan.Period
