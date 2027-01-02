import NR15.Tier.VbEdge
/-! A second query of a printed entry corrects for a persisting black pivot.
The exit stored in the directory is also its first separation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}

open NR53.Skew NR53.Wedge NR53.Packing
open NR53.Phys.Bands.Level
variable {i k : Fin n} {d : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Bands.Key n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}


abbrev slab (f : Print.File F) : Print.File F := (f.1,Uncut.thin f.2.1,f.2.2)
def light (x : Hand F) : Hand F := (x.1,Deal.root x,addr x,charge x,
    slab (Deal.file x),Deal.map x,(Q x,Deal.K x))

def delta (x : Hand F) (y : Evidence F) (f : Print.File F) (i k b : ℕ) :=
  let q := Print.wideId f k
  if Print.limit f k = b ∧ b < Print.last f q ∧ Print.pivot f q < Level.count f.2.1 ∧
    i ≠ Print.pivot f q then
    fund f.2.1 i (min b (Print.first f q)) b * contact x y (Print.pivot f q) k
  else 0

theorem thin_fund (X : Cabinet F) : fund (Uncut.thin X) = fund X :=
  Wave.thin_flow X

theorem thin_amount (X : Cabinet F) : amount (Uncut.thin X) = amount X := by
  funext i d
  simp only [amount,Fold.thin_label,show (Uncut.thin X).2 i = Uncut.thinPile (X.2 i) from rfl,
    thin_slice,thin_cash]
  rfl

theorem correction (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    (K : Grid F) (y : Fold.Full n X (Wave.survey X K))
    (v : currentPin n X k = j) (z : ¬Wave.ink X k) (h : 0 < d) (i : Fin n) :
    delta (light x) (evidence x X K) (slab (Print.file X)) i.val k.val d =
      Print.correction (Print.file X) i.val k.val d := by
  rw [c.fix]
  simp only [delta,slab,Print.wideId,Print.limit,c.memos,
    show (Print.file X).2.1 = X from rfl,thin_fund,drift,Nat.zero_max]
  change (if Level.extent X k.val = d ∧ d < Level.endAt X (Level.pick X k.val) ∧
    pivotOf X (Level.pick X k.val) < Level.count X ∧ i.val ≠ pivotOf X (Level.pick X k.val) then
      fund X i.val (min d (beginAt X (Level.pick X k.val))) d *
        contact x (evidence x X K) (pivotOf X (Level.pick X k.val)) k.val else 0) = _
  split
  next w =>
    have t : foundAt X k.val (Level.pick X k.val) := by
      by_contra r
      have l : Level.extent X k.val = 0 := by
        unfold Level.extent latest
        rw [show lowSlot X (directory X) k.val = Level.pick X k.val from rfl]
        exact ite_eq_right (fun l => r (by simpa [foundAt] using l))
      exact h.ne (l.symm.trans w.1)
    obtain ⟨m,q,_,b⟩ := latest_hit c.sound t
    have e : boundary X m.2.val k.val = d := by
      rw [symmetric c.sound]
      omega
    have g₀ : currentPin n X m.2 = j := by
      have u := ((slice_zero c.sound).common_iff c.sound m.2 k).mp
        (show 0 < boundary X m.2.val k.val from h.trans_eq e.symm)
      exact u.trans v
    have h₀ : Wave.ink X m.2 := by
      unfold Wave.ink
      rw [← q.name c.sound]
      exact w.2.2.1
    rw [q.name c.sound,contact_at a c K y g₀ v h₀ z,e]
  rfl

end NR15.Tier.Deal.Mini
