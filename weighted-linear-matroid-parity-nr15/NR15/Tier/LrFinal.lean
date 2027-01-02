import NR15.Tier.LrSweep
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


/-- The two compressed row passes share one marked schedule and its offsets.
True transports by the chronological product, false by its inverse. -/
theorem paid_engine (d : 0 < δ)
    (h : ∀ i, RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (g i))
    (e : ι → Bool) (U : ι → Grid F × Grid F) :
    Paid F (fun i => ((((n₀ i,d₀ i),h₀ i),(f i,g i)),(e i,U i)))
      (fun i => response (n₀ i) (d₀ i) (h₀ i) (f i) (g i) (e i) (U i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  let A := fun i => ((((n₀ i,d₀ i),h₀ i),(f i,g i)),(e i,U i))
  have q : Budget T := fun i => ((h i).funding d.le).budget
  have s := fun i => (h i).area d.le
  have p := Paid.input (F:=F) (a:=A) (T:=T)
  have n := p.fst.fst.fst.fst
  have r := p.fst.fst.fst.snd
  have w₀ := p.fst.fst.snd
  have a := p.fst.snd
  have cv := ((n.pair a.fst).pair a.snd).seq (prepared d.le h)
  have b := (a.fst.pair cv.fst).pair cv.snd
  have l := n.pair (b.pair ((w₀.pair r).pair (n.pair p.snd.fst)))
  have y := (l.pair p.snd.snd.fst).seq (pay_sweep d (fun i => (h i).left) e _)
  have t₀ := Transmit.pay_mirror q n r y (fun i => (s i).swap)
  have v := n.pair (b.pair ((w₀.pair n).pair (r.pair p.snd.fst)))
  have c := (v.pair t₀).seq (pay_sweep d (fun i => (h i).right) e _)
  exact (Transmit.pay_mirror q r n c s).pair c

theorem paid (d : 0 < δ)
    (h : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (g i))
    (e : ι → Bool) (U : ι → Grid F × Grid F) :
    Paid F (fun i => ((((n₀ i,d₀ i),h₀ i),(f i,g i)),(e i,U i)))
      (fun i => response (n₀ i) (d₀ i) (h₀ i) (f i) (g i) (e i) (U i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) :=
  paid_engine d (fun i => (h i).route) e U

end NR15.Spur

