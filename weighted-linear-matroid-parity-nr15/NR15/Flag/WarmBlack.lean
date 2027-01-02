import NR15.Flag.Hearth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Warm
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ}

variable {δ : ℝ}
open Hearth Station.Menu

/-- A black step reuses the numerical sheet of the earlier calculation.
The non-truncated trial coordinates are recomputed from the present table.
The packet, the tag indices and the two stored programs are unchanged. -/
abbrev Request (F : Type) := Demand F × Copper.Reply F
variable (a : Request F)

def job := a.1.1.1
def order := Hearth.order (job a)
def reply : Copper.Reply F :=
  ((a.2.1.1,Copper.basis (order a).1),a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,(job a).1.2.2.2.2)
def command := Copper.command (order a,reply a)
def ready := (reply a,Copper.entry (order a,reply a))
def post := close (job a) (ready a)
def base := applyBlack a.1 (post a)
def dark := (sealOut (base a),reply a)

structure Price (δ w : ℝ) : Prop where
  one : 1 ≤ w
  order : (Copper.cost (Warm.order a).1:ℝ) ≤ w
  frame : ∃ y ≤ w, 1 ≤ y ∧ Copper.Within (command a) y
  seats : ((Torch.seats (Warm.order a).2.1).1:ℝ) ≤ w
  trial : ∃ y ≤ w, 1 ≤ y ∧ Chamber.ok δ y (refresh (base a))

variable (x : ι → Request F) (e : ∀ i, Price (x i) δ (T i))
include e
theorem deck_size (i : ι) :
    (Deck.length (Wharf.cargo (job (x i)).1.1):ℝ) ≤ T i := by
  have h (u : Copper.Bench F) : Deck.length (Copper.source u) ≤ Copper.cost u := by
    unfold Copper.cost;omega
  exact (Nat.cast_le.mpr (h (order (x i)).1)).trans (e i).order

theorem paid_order : Paid F x (order ∘ x) T := by
  have b : Budget T := fun i => (e i).one
  have p := (Fixed.var.paid (F:=F) x b).fst.fst.fst
  have g : Fixed F (fun j : Hearth.Job F => Wharf.pin j.1.1.2) := by circuit
  exact (p.fst.seq (Wharf.paid_bench b (deck_size x e))).pair
    (p.fst.snd.fst.pair (p.snd.fst.pair (p.snd.snd.pair (p.thenFixed g b))))

theorem paid_reply : Paid F x (reply ∘ x) T := by
  have b : Budget T := fun i => (e i).one
  have p := Fixed.var.paid (F:=F) x b
  have q := p.snd
  have r := (paid_order x e).fst.seq (Copper.paid_deliver b (fun i => (e i).order))
  have a₀ := p.fst.fst.fst.fst.snd.snd.snd.snd
  exact (q.fst.fst.pair r.snd).pair
    (q.snd.fst.pair (q.snd.snd.fst.pair (q.snd.snd.snd.fst.pair a₀)))

theorem paid_ready : Paid F x (ready ∘ x) T := by
  have b : Budget T := fun i => (e i).one
  have u := paid_order x e
  have r := paid_reply x e
  have d := (u.pair r).thenFixed Copper.fixed_command b
  choose y h k j using fun i => (e i).frame
  have z := d.seq ((Copper.paid_frames k j).mono h)
  have t := (u.pair z).thenFixed
    (show Fixed F (fun v : Copper.Order F × Torch.Pair F => Copper.transfer v.1 v.2) by circuit) b
  exact r.pair (t.seq (Torch.paid_issue b (fun i => (e i).seats)))

theorem paid_post : Paid F x (post ∘ x) T := by
  have b : Budget T := fun i => (e i).one
  have q := paid_order x e
  have z := paid_ready x e
  have k : Paid F x (fun i => offer (job (x i))) T :=
    q.fst.fst.fst.pair (q.fst.fst.snd.pair q.fst.snd.fst.fst)
  have p := k.seq (paid_black b (fun i =>
    (Nat.cast_le.mpr (Wharf.short _)).trans (deck_size x e i)))
  have r := z.fst.snd.snd
  have g := Fixed.var (X:=Hearth.Job F) (F:=F)
  have y := (Fixed.var.paid (F:=F) x b).fst.fst.fst
  have s := y.thenFixed (g.snd.snd.plus
    ((Torch.fixed_rise g.fst.snd.fst).minus (Torch.fixed_base g.fst.snd.fst))) b
  have u : Fixed F (fun x : Hearth.Job F × Bundle.Packet =>
    Wharf.beginAt x.1.1.1.2 + Bundle.count x.2) := by circuit
  exact (z.snd.pair (p.pair r.fst)).pair
    (r.snd.snd.pair (s.pair ((y.pair r.fst).thenFixed u b)))

theorem paid_dark (d : 0 < δ) : Paid F x (dark ∘ x) T := by
  have b : Budget T := fun i => (e i).one
  have r := Fixed.var.paid (F:=F) x b
  have l : Fixed F (fun j : Demand F × Effect F => applyBlack j.1 j.2) := by circuit
  have z := (r.fst.pair (paid_post x e)).thenFixed l b
  choose y h k m using fun i => (e i).trial
  exact (z.seq ((paid_seal d k m).mono h)).pair (paid_reply x e)

end NR15.Flag.Aux.Vessel.Warm
