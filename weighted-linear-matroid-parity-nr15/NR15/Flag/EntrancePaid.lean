import NR15.Flag.Entrance

/-! The solver input is assembled from the chronological probes
and the retained children in linear additional time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
   {w : X → Place F} {j : X → ℕ} {u : X → Station F}
   (b : Fixed F w) (d : Fixed F j) (l : Fixed F u)


abbrev Job (F : Type) := Station F × ProbeData F × TagTree.Array
def pull (v : Job F) := requestAt v.1 v.2.1 v.2.2

include b in
theorem fixed_height : Fixed F (fun x => height (w x)) := by
  have p := b.seq (show Fixed F (fun z : Place F => pivot z) by circuit)
  exact (Pile.fixed_slice (b.fst.fst.fst.snd.get p) (fixed_depth b)).fst

theorem paid_pull {a : ι → Job F} (t : Budget T)
    (w : ∀ i, (order (a i).1:ℝ) ≤ T i)
    (v : ∀ i, ((Fold.core (lists (a i).1.1)).1:ℝ) ≤ T i)
    (r : ∀ i, (Deck.length (Deck.source (pull (a i))):ℝ) ≤ T i) :
    Paid F a (pull ∘ a) T := by
  have p := Fixed.var (F:=F) (X:=Job F)
  have y : Fixed F (fun z : Job F => order z.1) := by circuit
  have l := p.fst.fst.paid a t
  have u := (p.fst.paid a t).seq (paid_rows t r)
  have q := l.seq (paid_select t v)
  have b : Paid F a (fun i => rebase (a i).1.2.1 (order (a i).1)) T :=
    pay_scatter y (Fixed.var.fst.fst.snd.fst.inc Fixed.var.snd)
      Fixed.var.snd (Fixed.num 0).empty t w
  have h := ((p.fst.snd.fst.inc y).pair (fixed_height p.fst.fst)).pair p.snd.snd
  exact (u.pair q).pair (((b.pair (p.snd.fst.fst.paid a t)).pair
    (p.snd.fst.snd.paid a t)).pair (h.paid a t))

def Invoke (J : Relay.Solver F) (x : Job F) (B : Bundle.Block F) (t : ℝ) :=
  (order x.1:ℝ) ≤ t ∧ ((Fold.core (lists x.1.1)).1:ℝ) ≤ t ∧
    ∃ v, Deck.Solve J (pull x) B v ∧ v ≤ t

theorem bill (J : Relay.Solver F) : Bill F (Invoke J) := by
  apply Bill.uniform
  intro I a b T h
  choose v s p using fun i => (h i).2.2
  have t : Budget T := fun i => (s i).1.trans (p i)
  have q := paid_pull t (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (s i).2.1.trans (p i))
  exact q.seq (((Deck.bill J).paid s).mono p)

end NR15.Flag.Ordered.Bottom
