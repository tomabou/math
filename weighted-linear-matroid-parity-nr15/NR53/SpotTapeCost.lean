import NR53.SpotWorkData
import NR53.SpotWorkCost
import NR53.StairsCost

/-! Resolve all page indices in one forward pass over the postorder record sequence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs.Short
open Finset Nested Postorder Postorder.Split PartialMove Elim Branched
variable {F : Type} [Field F] [DecidableEq F]
  {x : Branched.Shrink F} {d : Table} {a b i j k m n o r t : ℕ} {s : Mem ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

section
open Pages

theorem block_index {w : Mem ℕ} (g : Runs.Blocks n w d) (h : o < n) :
    posAt d o < d.1 ∧ cut d (posAt d o) ≤ o ∧ o < cut d (posAt d o+1) := by
  induction o with
  | zero =>
    have z : 0 < d.1 := by
      by_contra e
      have s := g.last
      rw [Nat.eq_zero_of_not_pos e,g.zero] at s
      omega
    change 0 < d.1 ∧ cut d 0 ≤ 0 ∧ 0 < cut d (0+1)
    exact ⟨z,g.zero.le,g.zero.symm.trans_lt (g.step 0 z)⟩
  | succ o ih =>
    obtain ⟨b,u,v⟩ := ih (by omega)
    change advance d o (posAt d o) < _ ∧ cut d (advance d o (posAt d o)) ≤ _ ∧
      _ < cut d (advance d o (posAt d o)+1)
    unfold Pages.advance
    simp only [decide_eq_true_eq]
    split
    next e =>
      have z : posAt d o + 1 < d.1 := by
        by_contra t
        have r : posAt d o + 1 = d.1 := by omega
        rw [r,g.last] at e; omega
      exact ⟨z,e.le,e.symm.trans_lt (g.step _ z)⟩
    exact ⟨b,by omega,by omega⟩

theorem owner_index {w : Mem ℕ} (g : Runs.Blocks n w d) (h : o < n) :
    let k := assign d n o
    k < d.1 ∧ cut d k ≤ o ∧ o < cut d (k+1) := by
  simp only [has_index d h.le]
  exact block_index g h

theorem pay_assign (a : ι → ℕ × Table) (b : Budget T) (u : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => assign (a i).2 (a i).1) T := by
  have w := Fixed.var (F:=F) (X:=ℕ × Table)
  have r := Fixed.var (F:=F) (X:=((ℕ × Table) × ℕ) × Mem ℕ)
  have k := r.snd.get r.fst.snd
  have next := k.inc (.num 1)
  have l := (r.fst.fst.snd.snd.get next).snd
  have step := r.fst.snd.inc (.num 1)
  have g := r.snd.put step ((l.eq step).branch next k)
  exact w.fst.payScan (Fixed.num 0).empty g a b u

end

/-! Each run is represented by its persistent suffix masks and just one possible value per non-pivot coordinate. -/
section

abbrev Stripe (F : Type) := Grid Bool × Grid F

def layer (x : Branched.Shrink F) (s : Mem ℕ) (k : ℕ) : Grid F :=
  Packing.striped (position x s k) (fun _ _ => 0)
    (fun i => coef x (position x s k i) i) x.width

def zone (x : Branched.Shrink F) (s : Mem ℕ) (g : Grid ℕ) (k : ℕ) : Stripe F :=
  (Stairs.masks x.width x.count (g k),layer x s k)

def stripes (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) :=
  tab ((fun _ _ => false),fun _ _ => 0) d.1 (zone x s (grid x d))

def header (x : Branched.Shrink F) (z : Stripe F) (o : ℕ) : Replace.Directive :=
  let u := x.entries o
  (point x o,fun _ => 0,u.2.2.1,u.2.2.2.1,z.1 o)

def column (x : Branched.Shrink F) (z : Stripe F) (o : ℕ) := store (z.2 o) (point x o) 1

namespace Sound
variable (v : Sound x d s)
include v

theorem header_at (b : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1)) :
    header x (stripes x d s k) o = x.note o := by
  have y : o < x.count := u.trans_le (v.valid.blocks.upper b)
  have e : (stripes x d s k).1 o = tab false x.width (bit x o) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [stripes,tab_in _ _ b]
    change Stairs.masks x.width x.count (grid x d k) o i = true ↔ _
    rw [Stairs.read _ _ y]
    by_cases a : i < x.width
    · rw [tab_in _ _ a,and_iff_right a,grid_read b a,v.entrance b l u a]
    simp [a,tab_out _ _ (le_of_not_gt a)]
  rw [header,e];rfl

theorem column_at (b : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1)) :
    column x (stripes x d s k) o = x.archive.2.2 o := by
  have y : o < x.count := u.trans_le (v.valid.blocks.upper b)
  funext i
  rw [column]
  by_cases r : i = point x o
  · rw [r,store_same,← center y]
    exact (v.valid.unit _ y).symm
  rw [store_other _ _ r,stripes,tab_in _ _ b]
  change layer x s k o i = rectangle x.count x.width (coef x) o i
  rw [layer,Packing.stripe_at]
  by_cases a : i < x.width
  · simp only [rectangle_in _ y a,a,true_and]
    split
    next h => rw [h]
    next h => exact (v.off_peak b l u a (fun t => r (t.trans (v.equal b l u).symm)) h).symm
  simp only [a,false_and,↓reduceIte,rectangle,tab_in _ _ y,tab_out _ _ (le_of_not_gt a)]

end Sound

end

/-! Tie each record to its page with one index. Reconstruct both arrays pointwise, including the unallocated defaults. -/
abbrev Catalog (F : Type) := Branched.Shrink F × Mem ℕ × Mem (Stripe F)

def catalog (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) : Catalog F :=
  (x,Pages.assign d x.count,stripes x d s)

def directive (q : Catalog F) (o : ℕ) := header q.1 (q.2.2 (q.2.1 o)) o
def vectorAt (q : Catalog F) (o : ℕ) := column q.1 (q.2.2 (q.2.1 o)) o

def packet (q : Catalog F) : Replace.Packet F :=
  (q.1.count,(q.1.width,tab emptyNote q.1.count (directive q)),
    tab (fun _ => 0) q.1.count (vectorAt q))

theorem Sound.packet_eq (v : Sound x d s) :
    packet (catalog x d s) = x.archive := by
  have f : tab emptyNote x.count (directive (catalog x d s)) = x.archive.2.1.2 := by
    funext o
    change _ = tab emptyNote x.count x.note o
    by_cases b : o < x.count
    · obtain ⟨y,l,u⟩ := owner_index v.valid.blocks b
      rw [tab_in _ _ b,tab_in _ _ b]
      exact v.header_at y l u
    rw [tab_out _ _ (le_of_not_gt b),tab_out _ _ (le_of_not_gt b)]
  have g : tab (fun _ => 0) x.count (vectorAt (catalog x d s)) = x.archive.2.2 := by
    funext o
    by_cases b : o < x.count
    · obtain ⟨y,l,u⟩ := owner_index v.valid.blocks b
      rw [tab_in _ _ b]
      exact v.column_at y l u
    change _ = rectangle x.count x.width (coef x) o
    rw [rectangle,tab_out _ _ (le_of_not_gt b),tab_out _ _ (le_of_not_gt b)]
  exact congrArg₂ (fun m n => (x.count,(x.width,m),n)) f g

theorem paid_packet (q : ι → Catalog F) (b : Budget T) (e : ∀ i, ((q i).1.count:ℝ) ≤ T i) :
    Paid F q (fun i => packet (q i)) T := by
  have v := Fixed.var (F:=F) (X:=Catalog F)
  have n := v.fst.snd.snd.fst
  have w := Fixed.var (F:=F) (X:=Catalog F × ℕ)
  have a := w.fst.fst
  have z := w.fst.snd.snd.get (w.fst.snd.fst.get w.snd)
  have p := fix_point a w.snd
  have h := (a.snd.snd.snd.fst.snd.get w.snd).snd.snd
  have t := p.pair ((Fixed.int 0).empty.pair
    (h.fst.pair (h.snd.fst.pair (z.fst.get w.snd))))
  have k := n.payTab ((Fixed.num 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))) t q b e
  have g := n.payTab (Fixed.lit 0).empty ((z.snd.get w.snd).put p (.lit 1)) q b e
  exact (n.paid q b).pair (((v.fst.fst.fst.fst.paid q b).pair k).pair g)

/-! Build every layer from one activation array and one coefficient address per coordinate. -/
abbrev Layers (F : Type) := Issue F × Grid ℕ

def layerTime (x : Branched.Shrink F) := Stairs.price x.width x.count

def stripeTime (x : Branched.Shrink F) (d : Table) := ((d.1:ℝ)+1)*layerTime x

theorem layer_pos (x : Branched.Shrink F) : 1 ≤ layerTime x := Stairs.budget _ _

theorem stripe_pos (x : Branched.Shrink F) (d : Table) : 1 ≤ stripeTime x d :=
  one_le_mul_of_one_le_of_one_le (by simp) (layer_pos _)

theorem paid_zone (a : ι → Layers F × ℕ) :
    Paid F a (fun i => zone (a i).1.1.1 (a i).1.1.2.2 (a i).1.2 (a i).2)
      (fun i => layerTime (a i).1.1.1) := by
  let U := fun i => layerTime (a i).1.1.1
  have h : Budget U := fun _ => layer_pos _
  have v := Fixed.var (F:=F) (X:=Layers F × ℕ)
  have u := v.fst.fst.fst
  have n := u.fst.fst.fst
  have m := u.snd.snd.fst
  have q := ((n.pair m).pair (v.fst.snd.get v.snd)).paid a h
  have w := Fixed.var (F:=F) (X:=(Layers F × ℕ) × ℕ)
  have z := w.fst.fst.fst.fst
  have r := fix_position z w.fst.fst.fst.snd.snd w.fst.snd w.snd
  have y := (z.snd.snd.snd.snd.get r).get (z.fst.snd.fst.get w.snd)
  have c := Packing.stripes_paid n r (Fixed.lit 0).empty.empty y a h (fun i =>
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))
  exact (q.seq (Stairs.paid_masks _)).pair c

def stripeSet (y : Layers F) :=
  tab ((fun _ _ => false),fun _ _ => 0) y.1.2.1.1 (zone y.1.1 y.1.2.2 y.2)

theorem paid_set (a : ι → Layers F) :
    Paid F a (fun i => stripeSet (a i)) (fun i => stripeTime (a i).1.1 (a i).1.2.1) := by
  have b : Budget (fun i => stripeTime (a i).1.1 (a i).1.2.1) := fun _ => stripe_pos _ _
  have y := Fixed.var (F:=F) (X:=Layers F)
  have e := ((Fixed.bit false).empty.empty.pair (Fixed.lit 0).empty.empty).paid (F:=F) a b
  refine Paid.tabulate (n:=fun i => (a i).1.2.1.1)
    (f:=fun i => zone (a i).1.1 (a i).1.2.2 (a i).2)
    (U:=fun i => layerTime (a i).1.1) b (fun _ => layer_pos _) 1 ?_
    (y.fst.snd.fst.fst.paid a b) e (paid_zone _)
  intro i
  rw [Nat.cast_one,one_mul,stripeTime]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (layer_pos _))

/-! Reconstruct exactly the translated packet, including the flags, with persistent activations. -/
def tapeTime (x : Branched.Shrink F) (d : Table) :=
  gridTime x d + stripeTime x d

theorem tape_room (x : Branched.Shrink F) (d : Table) :
    gridTime x d ≤ tapeTime x d ∧ stripeTime x d ≤ tapeTime x d ∧
    (x.count:ℝ) ≤ tapeTime x d := by
  have a : stripeTime x d ≤ tapeTime x d := le_add_of_nonneg_left (zero_le_one.trans (grid_pos x d))
  have l : (x.count:ℝ) ≤ layerTime x :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨le_add_of_nonneg_right (zero_le_one.trans (stripe_pos _ _)),a,
    l.trans ((le_mul_of_one_le_left (zero_le_one.trans (layer_pos _)) (by simp)).trans a)⟩

theorem pay_catalog (a : ι → Issue F) :
    Paid F a (fun i => catalog (a i).1 (a i).2.1 (a i).2.2)
      (fun i => tapeTime (a i).1 (a i).2.1) := by
  let T := fun i => tapeTime (a i).1 (a i).2.1
  have l := fun i => tape_room (a i).1 (a i).2.1
  have b : Budget T := fun i => (grid_pos _ _).trans (l i).1
  have u := Paid.input (F:=F) (a:=a) (T:=T)
  have e := (u.fst.pair u.snd.fst).seq ((paid_grid _).mono (fun i => (l i).1))
  have z := (u.pair e).seq ((paid_set _).mono (fun i => (l i).2.1))
  have q := (u.fst.snd.snd.fst.pair u.snd.fst).seq (pay_assign _ b (fun i => (l i).2.2))
  exact u.fst.pair (q.pair z)

theorem pay_tape (a : ι → Issue F) (g : ∀ i, Sound (a i).1 (a i).2.1 (a i).2.2) :
    Paid F a (fun i => (a i).1.archive)
      (fun i => tapeTime (a i).1 (a i).2.1) := by
  have l := fun i => tape_room (a i).1 (a i).2.1
  have b : Budget (fun i => tapeTime (a i).1 (a i).2.1) :=
    fun i => (grid_pos _ _).trans (l i).1
  have t := (pay_catalog a).seq (paid_packet _ b (fun i => (l i).2.2))
  exact t.congr (fun i => (g i).packet_eq)

end NR53.Contacts.Remap.Runs.Short
