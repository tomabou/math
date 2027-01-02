import NR15.Flag.CopperStage
import NR15.Flag.WharfBench
import NR15.Flag.ChamberCharge
import NR15.Flag.MenuBlackPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Hearth
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical NR15.Flag.Ordered NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open Station.Menu

abbrev Job (F : Type) := Wharf.Desk F × Mem ℕ × ℤ
abbrev Effect (F : Type) := Chamber.Output F × TagTree.Array × ℤ × ℕ

def order (a : Job F) : Copper.Order F :=
  (Wharf.bench a.1,a.1.2.1,a.2.1,a.2.2,Wharf.pin a.1.1.2)

def offer (a : Job F) : Black :=
  ((order a).1.1.1,(order a).1.1.2,(order a).1.2.1.1)

def close (a : Job F) (w : Copper.Yield F) : Effect F :=
  let p := w.1.2.2.1
  ((w.2,Station.Menu.black F (offer a),p),w.1.2.2.2.2,a.2.2 + Torch.swing a.1.2.1,
    Wharf.beginAt a.1.1.2 + Bundle.count p)

def costs (J : Relay.Solver F) (a : Job F) (b : Effect F) (t : ℝ) :=
  ∃ w u, Copper.Built J (order a) w u ∧ u ≤ t ∧ b = close a w

variable {a : ι → Job F} {w : ι → Copper.Yield F} (J : Relay.Solver F)
    (run : ∀ i, Copper.Built J (order (a i)) (w i) (T i))
include run
theorem budget : Budget T := by
  intro i
  obtain ⟨_,_,_,_,_,p,_⟩ := (run i).1
  exact p.lo

theorem length (i : ι) : (Deck.length (Wharf.cargo (a i).1.1):ℝ) ≤ T i := by
  obtain ⟨_,_,_,_,_,_,p,_⟩ := (run i).1
  have h (u : Copper.Bench F) : Deck.length (Copper.source u) ≤ Copper.cost u := by
    unfold Copper.cost
    omega
  exact (Nat.cast_le.mpr (h (order (a i)).1)).trans p

theorem paid_order : Paid F a (order ∘ a) T := by
  have t := budget J run
  have p := (Fixed.var (F:=F)).paid a t
  have g : Fixed F (fun j : Job F => Wharf.pin j.1.1.2) := by circuit
  exact (p.fst.seq (Wharf.paid_bench t (length J run))).pair
    (p.fst.snd.fst.pair (p.snd.fst.pair (p.snd.snd.pair (g.paid a t))))

theorem paid_close : Paid F a (fun i => close (a i) (w i)) T := by
  have b := budget J run
  have q := paid_order J run
  have z := q.seq ((Copper.total J).paid run)
  have k : Paid F a (offer ∘ a) T :=
    q.fst.fst.fst.pair (q.fst.fst.snd.pair q.fst.snd.fst.fst)
  have p := k.seq (paid_black b (fun i =>
    (Nat.cast_le.mpr (Wharf.short _)).trans (length J run i)))
  have r := z.fst.snd.snd
  have g := Fixed.var (X:=Job F) (F:=F)
  have s := (g.snd.snd.plus
    ((Torch.fixed_rise g.fst.snd.fst).minus (Torch.fixed_base g.fst.snd.fst))).paid a b
  have u := (show Fixed F (fun x : Job F × Bundle.Packet =>
    Wharf.beginAt x.1.1.1.2 + Bundle.count x.2) by circuit).paid (fun i => (a i,(w i).1.2.2.1)) b
  exact (z.snd.pair (p.pair r.fst)).pair
    (r.snd.snd.pair (s.pair ((Paid.input.pair r.fst).seq u)))

omit run in
theorem bill : Bill F (costs J) := by
  apply Bill.uniform
  intro I a b U h
  choose w u y g e using h
  exact ((paid_close J y).mono g).congr (fun i => (e i).symm)


abbrev Apply (F : Type) := Torch.Page F × Mem ℕ × Ids × ℕ × ℕ
abbrev Trial (F : Type) := Apply F × Grid F × Effect F

def refresh (a : Trial F) : Chamber.Request F × Grid F :=
  (((a.2.2.1,a.1.1,a.1.2.1),a.1.2.2),a.2.1)

/-- The three pieces emitted by either colour. -/
abbrev Seal (F : Type) := Effect F × Grid F

def sealOut (a : Trial F) : Seal F := (a.2.2,Chamber.applyStage (refresh a))

omit run in
theorem paid_seal (d : 0 < δ) {g : ι → Trial F} (b : Budget T)
    (h : ∀ i, Chamber.ok δ (T i) (refresh (g i))) :
    Paid F g (sealOut ∘ g) T := by
  have e : Fixed F (refresh (F:=F)) := by circuit
  exact ((Fixed.var (F:=F)).paid g b).snd.snd.pair ((e.paid g b).seq
    (Chamber.paid_apply (X:=refresh ∘ g) d b h))

abbrev BlackJob (F : Type) := Job F × Ids × ℕ × ℕ
abbrev Demand (F : Type) := BlackJob F × Grid F

def applyBlack (a : Demand F) (z : Effect F) : Trial F :=
  ((a.1.1.1.2.1,a.1.1.2.1,a.1.2),a.2,z)

def submitted (J : Relay.Solver F) (δ : ℝ) (a : Demand F) (v : Seal F) (t : ℝ) :=
  ∃ z u p, costs J a.1.1 z u ∧ u ≤ t ∧ 1 ≤ p ∧ p ≤ t ∧
    Chamber.ok δ p (refresh (applyBlack a z)) ∧ v = sealOut (applyBlack a z)

omit run in
theorem compute (d : 0 < δ) : Bill F (submitted J δ) := by
  apply Bill.uniform
  intro I a b U h
  choose z u p k e m v g q using h
  have t : Budget U := fun i => le_trans (m i) (v i)
  let w (i) := applyBlack (a i) (z i)
  have y : Paid F a z U := (Paid.input.fst.fst).seq (((bill J).paid k).mono e)
  have l : Fixed F (fun j : Demand F × Effect F => applyBlack j.1 j.2) := by circuit
  have p₁ : Paid F a w U := (Paid.input.pair y).seq (l.paid _ t)
  exact (p₁.seq ((paid_seal d (g:=w) m g).mono v)).congr (fun i => (q i).symm)

end NR15.Flag.Aux.Hearth
