import NR15.Flag.ShelfFixed

/-! One row takes time linear in its number of arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
   {w : X → Place F} {j : X → ℕ} {u : X → Station F}
   (b : Fixed F w) (d : Fixed F j) (l : Fixed F u)


include l d in
theorem fixed_tagAt {k : X → ℕ} (a : Fixed F k) :
    Fixed F (fun x => tagAt (u x) (j x) (k x)) := by
  have h := (l.pair d).seq (show Fixed F (fun z : Station F × ℕ => held z.1.1 z.2) by circuit)
  have z := fixed_cardAt d l
  exact ((h.pair (z.fst.fst.snd.get a)).pair (l.snd.fst.inc (z.snd.get a))).seq
    (show Fixed F (fun u : (Bool × ℕ) × ℕ => if u.1.1 then u.1.2 else u.2) by circuit)

abbrev Query (F : Type) := Station F × ℕ
def inside (u : Query F) := sizeOfCard u.1 u.2
def request (u : Query F) := line u.1 u.2

theorem paid_line : Quick F (inside (F:=F)) request := by
  have p := Fixed.var (F:=F) (X:=Query F)
  have b := fixed_cardAt p.snd p.fst
  have c : Fixed F (inside (F:=F)) := b.fst.fst.fst
  have e := Fixed.var (F:=F) (X:=Query F × ℕ)
  have r := c.payTab (Fixed.num 0) (fixed_tagAt e.fst.snd e.fst.fst e.snd)
    (fun u => u) (Quick.unit inside) (fun _ => le_add_of_nonneg_right zero_le_one)
  exact ((fixed_tipInfo p.snd p.fst).paid _ (Quick.unit inside)).pair
    (((c.paid _ (Quick.unit inside)).pair r).pair (b.fst.snd.paid _ (Quick.unit inside)))

abbrev Item (F : Type) := Query F × Mem Deck.Entry
def atRow (v : Query F) := (roster v.1).2 v.2
def update (v : Item F) := store v.2 (atRow v.1) (line v.1.1 (atRow v.1))

theorem paid_update : Quick F (fun u : Item F => sizeOfCard u.1.1 (atRow u.1)) update := by
  have p := Fixed.var (F:=F) (X:=Item F)
  have a : Fixed F (fun v : Item F => atRow v.1) := by circuit
  have r := Quick.bind _ (p.fst.fst.pair a) paid_line (fun _ => rfl)
  exact Paid.thenFixed (((p.snd.pair a).paid _ (Quick.unit _)).pair r)
    (Fixed.var.fst.fst.put Fixed.var.fst.snd Fixed.var.snd) (Quick.unit _)

end NR15.Flag.Ordered.Bottom
