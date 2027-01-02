import NR15.Flag.WharfBase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

abbrev Input (F : Type) := Form F × ℕ
def width (u : Input F) := sizeOfCard u.1.1 u.2
def read (u : Input F) := item u.1 u.2

theorem fixed_arm : Fixed F (fun z : Input F × ℕ => arm z.1.1 z.1.2 z.2) := by
  have e := Fixed.var (F:=F) (X:=Input F × ℕ)
  have a := fixed_cardAt e.fst.snd e.fst.fst.fst
  have b : Fixed F (fun z : Input F × ℕ => lowerAt z.1.1.1.1 z.1.2) := by circuit
  exact (e.fst.fst.snd.pair ((e.fst.snd.pair e.snd).pair (b.pair a))).seq
    (show Fixed F (fun z : Route × (ℕ × ℕ) × ℕ × Card =>
      if z.2.1.1 = center z.1 ∧ last z.1 = 0 then copy z.1 z.2.1.2
      else if z.2.2.1 = 0 then Epoch.raw z.1.1 (z.2.2.2.2 z.2.1.2)
      else Bundle.name z.2.2.2.1 z.2.1.2) by simp_rw [ite_and];circuit)

theorem paid_read : Quick F (width (F:=F)) read := by
  have p := Fixed.var (F:=F) (X:=Input F)
  have b := fixed_cardAt p.snd p.fst.fst
  have c : Fixed F (width (F:=F)) := b.fst.fst.fst
  have r := c.payTab (Fixed.num 0) fixed_arm
    (fun u => u) (Quick.unit width) (fun _ => le_add_of_nonneg_right zero_le_one)
  have a : Fixed F (fun z : Input F => hub z.1.2 z.2) := by simp_rw [hub,ite_and];circuit
  exact ((a.pair (fixed_tipInfo p.snd p.fst.fst).snd).paid _ (Quick.unit width)).pair
    (((c.paid _ (Quick.unit width)).pair r).pair (b.fst.snd.paid _ (Quick.unit width)))

abbrev Work (F : Type) := Input F × Mem Deck.Entry
def point (v : Input F) := (roster v.1.1).2 v.2
def applyAt (v : Work F) := store v.2 (point v.1) (item v.1.1 (point v.1))
def setup (v : Input F) := sizeOfCard v.1.1 (point v)

theorem paid_apply : Quick F (fun u : Work F => setup u.1) applyAt := by
  have p := Fixed.var (F:=F) (X:=Work F)
  have a : Fixed F (fun v : Work F => point v.1) := by circuit
  have r := Quick.bind _ (p.fst.fst.pair a) paid_read (fun _ => rfl)
  exact Paid.thenFixed (((p.snd.pair a).paid _ (Quick.unit _)).pair r)
    (Fixed.var.fst.fst.put Fixed.var.fst.snd Fixed.var.snd) (Quick.unit _)

theorem cheap (u : Form F) :
    ∑ j ∈ range (roster u.1).1, (setup (u,j)+1) ≤ Deck.length (cargo u) := by
  apply sum_le_sum
  intro j m
  have h : point (u,j) ∈ RangeCheck.support (roster u.1) := mem_image_of_mem _ m
  change setup (u,j) + 1 ≤ Deck.size (Deck.row (cargo u) (point (u,j))) + 1
  rw [row h]
  exact Nat.le_succ _

theorem paid_cargo {a : ι → Form F} (t : Budget T)
    (r : ∀ i, (Deck.length (cargo (a i)):ℝ) ≤ T i) :
    Paid F a (cargo ∘ a) T := by
  have p : Fixed F (fun u : Form F => roster u.1) := by circuit
  exact (p.paid a t).pair (priced_inner (d:=setup) p.fst starter_fixed paid_apply t
    fun i => (Nat.cast_le.mpr (cheap (a i))).trans (r i))
end NR15.Flag.Aux.Wharf
