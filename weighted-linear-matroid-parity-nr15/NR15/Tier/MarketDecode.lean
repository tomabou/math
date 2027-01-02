import NR15.Tier.MarketSize
import NR15.Root.Export
/-! Recover the sparse flip sets and the singleton mask, both
in input order, after the numerical root call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Root
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

namespace Atlas
variable (a : Atlas F) (y : Port.Answer)

def picked (j : ℕ) :=
  let k := Market.mark (Vault.b a.1) j
  let i := y.2.1 (roots a k)
  if i = 0 then ((0,fun _ => 0) : Ids) else Vault.cost a.1 (src a (i-1))

def flip (j : ℕ) :=
  flagged (2*height a+2) (fun k => decide (k < (picked a y j).1) &&
    decide ((picked a y j).2 k = j))

def mask (p : ℕ) := tab false p (flip a y)
def sid := tab 0 (width a) (Tape.loc a.2)
def decode (x : Input F) (s : Frame F) :=
  Port.lift x.rows s.1.1.2 (warehouse s).1.2 (sid a) y (mask a y x.pairs)
end Atlas

namespace Desk
open NR53.Substitute.Pool
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)
  {y : Port.Answer} {u : ∀ i,d.Y α β i} {T : Selection d.t.rows}

abbrev returns (u : ∀ i,d.Y α β i) (T : Selection d.t.rows) (y : Port.Answer) :=
  Port.Returns (d.idAt α β) (d.o α β) u d.singles (Units.pending d.m d.g T) y.1 y

abbrev answer (y : Port.Answer) := Atlas.decode (d.atlas α β) y d.t.array d.x
abbrev success (G : ℕ) (y : Port.Answer) :=
  Port.Correct (d.matrix α β) d.m d.g (d.o α β) (d.rank α β) (d.idAt α β) G y

theorem label_read (b : d.returns α β u T y) (j : Fin d.t.pairs) :
    let L := Atlas.picked (d.atlas α β) y j.val
    L.1 ≤ 2*Digit.height d.x + 2 ∧
      Sparse.touched d.t.pairs L = d.labels α β (d.O j) (u (d.O j)) := by
  let i := d.O j
  have k : Market.mark (Vault.b (d.atlas α β).1) j.val = key i := d.correct.owner d.c j
  dsimp only [Atlas.picked]
  rw [k,d.root,b.arm,Port.chosen]
  split
  next eq =>
    rw [ite_eq_left rfl]
    refine ⟨Nat.zero_le _,?_⟩
    rw [(d.label_blank α β i _).mpr eq]
    ext
    simp [Sparse.mem_touch]
  next ne =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      d.reverse_id α β (.inr ⟨i,u i⟩) ne]
    change (Vault.cost (d.vault α β) (d.slot α β i (u i)).val).1 ≤ _ ∧
      Sparse.touched _ (Vault.cost (d.vault α β) (d.slot α β i (u i)).val) = _
    rw [d.cost_slot]
    exact ⟨d.slip_small α β i _,d.read_label α β i _⟩

theorem flips (b : d.returns α β u T y) :
    chosen d.t.pairs (d.answer α β y).2.1 = Slots.join d.O (d.labels α β) u := by
  ext j
  obtain ⟨a,e⟩ := d.label_read α β b j
  rw [chosen_iff]
  refine Iff.trans ?_ (Slots.mem_join (owner:=d.O) (L:=d.labels α β) (a:=u) (j:=j)).symm
  rw [← e]
  refine Iff.trans ?_ (Sparse.mem_touch (L:=Atlas.picked (d.atlas α β) y j.val) (j:=j)).symm
  change Atlas.mask (d.atlas α β) y d.t.pairs j.val = true ↔ _
  rw [Atlas.mask,tab_in _ _ j.isLt,Atlas.flip,flagged_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨i,_,h,t⟩ => ⟨i,h,t⟩,fun ⟨i,h,t⟩ => ⟨i,h.trans_le a,h,t⟩⟩

theorem remaining (b : d.returns α β u T y) (h : T ⊆ (d.t.read d.x).live) :
    chosen d.t.rows (d.answer α β y).2.2 = T := by
  apply b.left d.c.pins rfl h (sid:=Atlas.sid (d.atlas α β))
  intro i
  exact tab_in _ _ (d.m (d.g i)).isLt

theorem decode {G : ℕ} (b : d.success α β G y) :
    NR15.Root.Correct d.t d.x G (d.answer α β y) := by
  obtain ⟨T,u,r,e,z,w⟩ := b
  have k := NR15.Root.Tags.consumed d.deployed (d.candidates α β).choose_spec
    d.opened.unique d.opened.prepared.valid r e z
  unfold NR15.Root.Correct
  dsimp only
  rw [d.flips α β w,d.remaining α β w k.tie.sub]
  exact k

end Desk
end NR15.Tier.Market
