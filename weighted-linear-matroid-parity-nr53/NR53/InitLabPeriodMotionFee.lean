import NR53.InitLabPeriodRenewLive
import NR53.InitLabPeriodTileTime
import NR53.InitLabPeriodMotionFixed

/-! A virtual stop represents one genuine saved plate. Its support pin coincides with the stored owner on the initially blank level below it. -/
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
variable {rank : ℕ} {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

section
open Phys.Bands

theorem pop_saved (h : Pile F) (pin l : ℕ) (b : l < h.2.1) :
    savedName (Pile.pop h) (Pile.top h).2.1 l = savedName h pin l := by
  rw [savedName,savedName,ite_eq_right b.ne]
  change (if l = h.2.1-1 then (h.2.2 (h.2.1-1)).2.1 else (h.2.2 l).2.1) = _
  split
  next e => rw [e]
  rfl

theorem name_at_stop {μ : Fin n → ℕ}
    (w : Fenced (c.levels n) (Stops c α₀ γ s π H g) u L j)
    (o : Tier μ γ u L j) (e : i ∈ L)
    (v : c.virtual i.val = true) (level : c.mark i.val = 1)
    (same : (u i).2.2 0 = (g i).2.2 0) :
    savedName (u i) j.val 1 = savedName (u i) j.val 0 := by
  induction w with
  | @stop u L j t p =>
    cases p with
    | pair _ real => exact (real _ e v).elim
    | kept _ real => exact (real _ e v).elim
    | hidden _ _ _ saved =>
      have h : (u i).2.1 = 1 := (t _ e).symm.trans level
      rw [savedName,savedName,h,ite_eq_left rfl,ite_eq_right (by decide),same,saved _ e]
      rfl
  | @more u L j above _ ih =>
    have z (k) (b : k ∈ L) : 0 < (u k).2.1 := (Nat.zero_le _).trans_lt (above _ b)
    have l : (Pile.top (u i)).2.1 < n := by
      cases o with
      | flat _ _ y => exact ((z _ e).ne (y i e).symm).elim
      | more _ _ _ a => exact a _ e
    let k := (⟨_,l⟩ : Fin n)
    have a : i ∈ childAt u L k := ⟨e,rfl⟩
    have b : (childAt u L k).Nonempty := ⟨i,a⟩
    have p : 1 < (u i).2.1 := level.symm.trans_lt (above _ e)
    rw [← pop_saved _ _ _ p,← pop_saved _ _ _ (z _ e)]
    exact ih k b (o.down b z) a same

theorem virtual_name
    (v : Stationed c b α₀ D d H t N ρ₀ y₀ y)
    (p : c.virtual i.val = true) :
    savedName (piles n y i) (currentPin n y i).val 1 =
    savedName (piles n y i) (currentPin n y i).val 0 :=
  name_at_stop (v.partition i) (v.order i) rfl p (cutoff v p) rfl

end

/-! Undoing a virtual marker removes just the signed contribution of its current duration from the price of every axis above it. -/
def tallyAt (i : Fin n) (j : ℕ) (h : Pile F) :=
  adjust i.val j h.1 + buried i h

theorem tally_pop (i : Fin n) (h : Pile F) (r : 0 < h.2.1) :
    buried i h = tallyAt i (Pile.top h).2.1 (Pile.pop h) := by
  rw [buried_step i r,add_comm]
  rfl

theorem tally_clip (i : Fin n) (k : ℕ) (h : Pile F) (a : TrueDepth h)
    (r : 0 < h.2.1) :
    tallyAt i k (clipped i.val true h) = tallyAt i k h -
      adjust i.val (savedName h k 1) (lengthAt h (h.2.1-1)) := by
  generalize e : h.2.1-1 = d
  induction d generalizing h k with
  | zero =>
    have b : h.2.1 = 1 := by omega
    have v := (a.below 0 r).mpr rfl
    simp [tallyAt,clipped,replayUpper,b,scan,blankPile,buried,savedName,lengthAt,v,adjust]
  | succ d ih =>
    have l : 1 < h.2.1 := by omega
    have z : 0 < (Pile.pop h).2.1 := by change 0 < h.2.1-1;omega
    obtain ⟨top,w⟩ := clip_above i.val true r (fun _ => l)
    have old := ih (Pile.top h).2.1 _ (a.below.pop r) z
      (by change h.2.1-1-1 = d;omega)
    have n₀ : lengthAt (Pile.pop h) d = lengthAt h (d+1) := by
      unfold lengthAt
      rw [ite_eq_right (Nat.succ_ne_zero d)]
      change (if d = 0 then (h.2.2 (h.2.1-1)).1 else
        (h.2.2 (h.2.1-1-d)).1) = _
      split
      next e => rw [e]
      rw [show h.2.1-1-d = h.2.1-(d+1) by omega]
    rw [pop_saved _ k _ l,n₀] at old
    have same : tallyAt i (Pile.top (clipped i.val true h)).2.1
        (Pile.pop (clipped i.val true h)) =
        tallyAt i (Pile.top h).2.1 (clipped i.val true (Pile.pop h)) := by
      rw [tallyAt,tallyAt,congrArg Prod.fst top.data,← w.len,← buried_eq _ w]
    rw [tallyAt,tally_pop _ _ top.positive,top.len,same,old,
      show tallyAt i k h = adjust i.val k h.1 + buried i h from rfl,tally_pop _ _ r]
    omega

/-! The quoted price of a clipped virtual cell is exactly the old price stretched around its owner by its current, physically read duration. -/
theorem Live.entry_pin
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (h : c.virtual i.val = true) :
    savedName (piles n y i) (currentPin n y i).val 1 = (root i).val := by
  obtain ⟨_,w⟩ := v.stage.image.branches
  have u : i ∈ Stock.scope R (others R g₀) :=
    Classical.byContradiction fun e => v.stage.image.outside _ e h
  rw [virtual_name v.station h,(printed w.root.data).1]
  exact v.stage.image.pins _ u

theorem Live.cut_fee
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (h : c.virtual i.val = true) :
    leafPrice n (c.strip y) i = stretch (leafPrice n y) (root i) (currentLengths n y i.val) i := by
  have z : 0 < (piles n y i).2.1 :=
    (show 0 < c.levels n i from Nat.zero_lt_one.trans_eq (cutoff v.station h).symm).trans_le
      (v.station.clock.time i).held
  have price := tally_clip i (currentPin n y i).val _ (v.station.clock.depth i) z
  change tallyAt i (currentPin n y i).val (clipped i.val true (piles n y i)) =
    tallyAt i (currentPin n y i).val (piles n y i) -
    adjust i.val (savedName (piles n y i) (currentPin n y i).val 1)
      (lengthAt (piles n y i) ((piles n y i).2.1-1)) at price
  rw [v.entry_pin h] at price
  have eq : leafPrice n (c.strip y) i = leafPrice n y i -
      adjust i.val (root i).val (currentLengths n y i.val) := by
    rw [leafPrice,startPrices,Stock.strip_at v.stage.display.size,h,
      read_lengths n c y i h]
    change originalPrice i (currentPin n y i) (y.1.1.1.2 i.val)
      (clipped i.val true (piles n y i)) = originalPrice i (currentPin n y i)
      (y.1.1.1.2 i.val) (piles n y i) -
      adjust i.val (root i).val (lengthAt (piles n y i) ((piles n y i).2.1-1))
    unfold originalPrice
    unfold tallyAt at price
    omega
  rw [eq,adjust,stretch]
  simp only [Fin.val_inj]
  by_cases a : i = root i
  · rw [ite_eq_left a,ite_eq_left a.symm,sub_neg_eq_add]
  rw [ite_eq_right a,ite_eq_right (Ne.symm a)]

/-! The change on every hidden axis is the signed difference of the two read durations. This equality includes the final reset of the dummy entries. -/
theorem Motion.cut_change [Fintype V]
    (u : Motion z₀ root R pieces g₀ q₀ R' pieces')
    (v : Live (a₁:=a₁) τ₁ (Branched.start z₀ 0) c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (v' : Live (a₁:=a₁) τ₁ (Branched.start (moved z₀ 1) 0) c b root Y₁
      opt rank H N d D (t+2) ρ₀ y₀ R' g₀ q₀ e₀)
    (lt : t < D) (h : c.virtual i.val = true) :
    let y := Branched.start z₀ 0
    let y' := Branched.start (moved z₀ 1) 0
    leafPrice n (c.strip y') i = stretch (leafPrice n (c.strip y)) (root i)
      ((currentLengths n y' i.val:ℤ) - currentLengths n y i.val) i := by
  obtain ⟨l,w⟩ := v.stage.image.branches
  have w₁ : Stacked R (Branched.start z₀ 1) l :=
    ⟨⟨w.root.data,w.root.pair,w.root.base,w.root.same⟩,w.clean,w.saved⟩
  have k : Locked D t (c.levels n) ρ₀ (Branched.start z₀ 1) :=
    ⟨v.station.clock.depth,v.station.clock.time,v.station.clock.pin⟩
  have m : 0 < c.levels n i := Nat.zero_lt_one.trans_eq (cutoff v.station h).symm
  have time : t + leftTime (Branched.start z₀ 1) < D+2 :=
    show t+2 < D+2 from Nat.add_lt_add_right lt _
  have g : ¬g₀ i := by
    intro r
    have a : R.hub (R.ofAxis i) = i := v.stage.request.display.head _ r
    exact v.stage.image.outside _ (fun x => x (by rw [a]; exact r)) h
  have change₀ := locked_price k (by omega) (Front.walk w₁) time m
  have eq : leafPrice n (Branched.start (moved z₀ 1) 0) i =
      leafPrice n (Branched.start z₀ 0) i :=
    (closed_price u.raw g z₀.1.2).trans change₀
  dsimp only
  rw [v'.cut_fee h,stretch,stretch,eq,v.cut_fee h,stretch]
  split <;> omega

end Bound

end NR53.Branched.Rescan.Period
