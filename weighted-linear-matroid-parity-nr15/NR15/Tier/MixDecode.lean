import NR15.Tier.MixMetadata
import NR15.Tier.MarketDecode
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root

namespace Gallery
variable (a : Gallery F) (y : Port.Answer)

def picked (j : ℕ) :=
  let k := Market.mark (Vault.b (Blend.vault a.1)) j
  let i := y.2.1 (roots a k)
  if i = 0 then ((0,fun _ => 0) : Ids) else Blend.labels a.1 (src a (i-1))

def flip (j : ℕ) :=
  flagged (2*Blend.cut a.1+2) (fun k => decide (k < (picked a y j).1) &&
    decide ((picked a y j).2 k = j))

def mask (p : ℕ) := tab false p (flip a y)
def sid := tab 0 (Blend.n a.1) (Tape.loc a.2)
def decode (x : Input F) (s : Frame F) :=
  Port.lift x.rows s.1.1.2 (warehouse s).1.2 (sid a) y (mask a y x.pairs)
end Gallery

namespace Hybrid
open NR53.Substitute.Pool
variable (d : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)
  {y : Port.Answer} {u : ∀ i,d.Y α β i} {T : Selection d.a.d.t.rows}

abbrev returns (u : ∀ i,d.Y α β i) (T : Selection d.a.d.t.rows) (y : Port.Answer) :=
  Port.Returns (d.idAt α β) (d.o α β) u d.a.d.singles (Units.pending d.a.d.m d.a.d.g T) y.1 y

abbrev answer (y : Port.Answer) := Gallery.decode (d.gallery α β) y d.a.d.t.array d.a.d.x
abbrev success (G : ℕ) (y : Port.Answer) :=
  Port.Correct (d.matrix α β) d.a.d.m d.a.d.g (d.o α β) (d.rank α β) (d.idAt α β) G y

theorem read_slot (i : d.J) (v : d.Y α β i) (ne : d.o α β i ≠ v) :
    let L := Blend.labels (d.blend α β) (d.slot α β i v).val
    L.1 ≤ 2*Digit.height d.a.d.x + 2 ∧
      Sparse.touched d.a.d.t.pairs L = d.labels α β i v := by
  dsimp only [Blend.labels]
  by_cases g : d.Big i
  · rw [ite_eq_right (mt (d.on_slot α β i v).mp g),labels,dite_eq_left g,Function.comp_apply]
    unfold slot
    rw [← switched α β g v]
    cases e : switch α β g v with
    | none =>
      have : d.o α β i = v := by rw [o,dite_eq_left g,← e,Equiv.symm_apply_apply]
      exact (ne this).elim
    | some j => exact d.marks α β g j
  have h : d.a.Small i := not_not.mp g
  rw [ite_eq_left ((d.on_slot α β i v).mpr h),labels,dite_eq_right g]
  have hh :
      Vault.cost (Blend.vault (d.blend α β)) (d.slot α β i v).val =
        (slips (d.a.d.data α β i) v.val).1 := d.costs α β h v
  rw [hh]
  exact ⟨d.a.d.slip_small α β i _,d.a.d.read_label α β i _⟩

theorem label_read (b : d.returns α β u T y) (j : Fin d.a.d.t.pairs) :
    let L := Gallery.picked (d.gallery α β) y j.val
    L.1 ≤ 2*Digit.height d.a.d.x + 2 ∧
      Sparse.touched d.a.d.t.pairs L = d.labels α β (d.a.d.O j) (u (d.a.d.O j)) := by
  let i := d.a.d.O j
  have k : Market.mark (Vault.b (Blend.vault (d.gallery α β).1)) j.val = key i := d.a.d.correct.owner d.a.d.c j
  dsimp only [Gallery.picked]
  rw [k,d.root,b.arm,Port.chosen]
  split
  next eq =>
    rw [ite_eq_left rfl]
    refine ⟨Nat.zero_le _,?_⟩
    rw [(d.empty α β i _).mpr eq]
    ext
    simp [Sparse.mem_touch]
  next ne =>
    have hh : Gallery.src (d.gallery α β) (d.idAt α β (.inr ⟨i,u i⟩)) =
        (d.slot α β i (u i)).val := d.reverse_id α β _ ne
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,hh]
    exact d.read_slot α β i (u i) ne

theorem flips (b : d.returns α β u T y) :
    NR53.Substitute.Pool.chosen d.a.d.t.pairs (d.answer α β y).2.1 = Slots.join d.a.d.O (d.labels α β) u := by
  ext j
  obtain ⟨a,e⟩ := d.label_read α β b j
  rw [chosen_iff]
  refine Iff.trans ?_ (Slots.mem_join (owner:=d.a.d.O) (L:=d.labels α β) (a:=u) (j:=j)).symm
  rw [← e]
  refine Iff.trans ?_ (Sparse.mem_touch (L:=Gallery.picked (d.gallery α β) y j.val) (j:=j)).symm
  change Gallery.mask (d.gallery α β) y d.a.d.t.pairs j.val = true ↔ _
  rw [Gallery.mask,tab_in _ _ j.isLt,Gallery.flip,flagged_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨i,_,h,t⟩ => ⟨i,h,t⟩,fun ⟨i,h,t⟩ => ⟨i,h.trans_le a,h,t⟩⟩

theorem remaining (b : d.returns α β u T y) (h : T ⊆ (d.a.d.t.read d.a.d.x).live) :
    NR53.Substitute.Pool.chosen d.a.d.t.rows (d.answer α β y).2.2 = T := by
  apply b.left d.a.d.c.pins rfl h (sid:=Gallery.sid (d.gallery α β))
  intro i
  exact tab_in _ _ (d.a.d.m (d.a.d.g i)).isLt

theorem decode {G : ℕ} (b : d.success α β G y) :
    NR15.Root.Correct d.a.d.t d.a.d.x G (d.answer α β y) := by
  obtain ⟨T,u,r,e,z,w⟩ := b
  have k := NR15.Root.Tags.consumed d.a.d.deployed (d.chosen α β)
    d.a.d.opened.unique d.a.d.opened.prepared.valid r e z
  unfold NR15.Root.Correct
  dsimp only
  rw [d.flips α β w,d.remaining α β w k.tie.sub]
  exact k

end Hybrid
end NR15.Tier.Market

