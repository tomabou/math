import NR15.Tier.VbCost
/-! Every local rectangular request can be charged to one compressed
format. The result function postprocesses each raw entry in constant time. -/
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
open NR53.Phys.Bands.Level.Print (search search_pos)
open NR15.Tier.Sector (Format priceOut)


abbrev Desk (F : Type) := Hand F × Evidence F × Format F
abbrev Position (F : Type) := (Desk F × ℕ) × ℕ

structure AxisPlan (F : Type) [Field F] [DecidableEq F] where
  len : Format F → ℕ
  atCell : Format F → ℕ → Roll.Addr
  cost : Fixed F len
  pos : Fixed F (fun t : Format F × ℕ => atCell t.1 t.2)

structure Edit (F : Type) [Field F] [DecidableEq F] where
  apply : Format F → ℕ → ℕ → F → F
  cost : Fixed F (fun t : ((Format F × ℕ) × ℕ) × F =>
    apply t.1.1.1 t.1.1.2 t.1.2 t.2)

variable (A B : AxisPlan F) (L : Edit F)
def readCell (d : Desk F) (i k : ℕ) :=
  let h := d.2.2
  L.apply h i k (entry d.1 d.2.1 h.2.2.2.2 (A.atCell h i) (B.atCell h k))

def panel (d : Desk F) :=
  rectangle (A.len d.2.2) (B.len d.2.2) (readCell A B L d)

theorem emit_paid :
    Paid F (@id (Position F)) (fun k => readCell A B L k.1.1 k.1.2 k.2)
      (fun k => search k.1.1.2.2.2.2.2.2.2.1) := by
  have w := Fixed.var (F:=F) (X:=Position F)
  have x := w.fst.fst
  have y := x.snd.snd
  have m := paid_entry x.fst x.snd.fst y.snd.snd.snd.snd
    ((y.pair w.fst.snd).seq A.pos) ((y.pair w.snd).seq B.pos) id
  have b : Budget (fun k : Position F => search k.1.1.2.2.2.2.2.2.2.1) :=
    fun _ => search_pos _
  exact ((((y.pair w.fst.snd).pair w.snd).paid id b).pair m).thenFixed L.cost b

theorem pay_panel (u : ∀ h, A.len h ≤ Sector.height h)
    (v : ∀ h, B.len h ≤ Sector.width h) :
    Paid F (@id (Desk F)) (panel A B L) (fun k => priceOut k.2.2) := by
  let h := fun k : Desk F => A.len k.2.2
  let a := fun k : Tick h => (k.1,k.2.val)
  let d := fun k : Tick h => B.len k.1.2.2
  let g := fun k : Desk F => k.2.2
  have r := Sector.line_bound.pull (fun k : Tick h => g k.1)
  have b : Budget (fun k : Tick h => search k.1.2.2.2.2.2.2.2.1) := fun _ => search_pos _
  have z := Sector.out_bound.pull g
  have w := ((Fixed.var (F := F) (X := Desk F × ℕ)).fst.snd.snd.seq B.cost).paid a r
  refine Paid.tabulate (n:=h) (f:=fun x i => tab 0 (B.len x.2.2)
      (readCell A B L x i)) z (Sector.line_bound.pull g) 1 ?_
    ((Fixed.var.snd.snd.seq A.cost).paid id z) ((Fixed.lit 0).empty.paid id z) ?_
  · intro i
    rw [Nat.cast_one,one_mul,priceOut]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (u _)).trans
      (le_add_of_nonneg_right zero_le_one)) (Sector.line_bound.nonneg _)
  apply Paid.tabulate (n:=d) (f:=fun k => readCell A B L k.1 k.2.val)
    r b 1 _ w ((Fixed.lit 0).paid a r)
  · exact (emit_paid A B L).pull (fun k : Tick d => (a k.1,k.2.val))
  intro k
  simp only [Nat.cast_one,one_mul,Sector.line,d]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (v _)).trans
    (le_add_of_nonneg_right zero_le_one)) (zero_le_one.trans (search_pos _))

end NR15.Tier.Deal.Mini
