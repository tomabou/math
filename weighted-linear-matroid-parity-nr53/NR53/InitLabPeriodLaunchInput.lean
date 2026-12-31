import NR53.InitLabPeriodLists
import NR53.InitLabPeriodCurrent
import NR53.TieLabHidden
import NR53.InitLabPeriodTables
import NR53.BranchedMove
import NR53.RatioNatural
import NR53.RescanSize
import NR53.InitLabPeriodPositioned
import NR53.InitLabPeriodUpperStack

/-! The visible subset is taken before recovery. Its input mask may already exclude the private pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}

section
open Matrix Skew Skew.Hubs Wedge
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {B : Plate F n} {P : FamilyOut F (Fin n)}
variable {H : ℕ}
open Tables
open scoped Classical

def entryTables (a : Settings) (z : State F) :=
  tables (width z) (height z) (a.2.1.1^2) (a.2.1.1^4) (cabinet z)

def leg (z : State F) := z.2.1.2.2.1

def screen (a : Settings) (z : State F) (b : Tables) :=
  tab false a.1.2 (fun i => a.2.2.2 i && !inVirtual b (leg z i))

def screened (a : Settings) (z : State F) : Settings :=
  (a.1,a.2.1,a.2.2.1,screen a z (entryTables a z))

theorem screened_iff {a : Settings} {z : State F} {i : Fin a.1.2} :
    i ∈ visible (screened a z) ↔
      i ∈ visible a ∧ inVirtual (entryTables a z) (leg z i.val) = false := by
  change i ∈ Substitute.Pool.chosen a.1.2 (screen a z (entryTables a z)) ↔ _
  simp [visible,screen,tab,i.isLt]

theorem sizes {a : Settings} {A : Mat F a.1.1 a.1.2}
    {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d} {z : State F} (q : Current a A w L z) :
    height z ≤ width z := by
  obtain ⟨M,_,_,_,_,_,_,_,_,_,_,c⟩ := q.full.ready
  have v : width z = M := c.length
  rw [v]
  exact c.stack.root.data.bound

theorem leg_bound {a : Settings} {A : Mat F a.1.1 a.1.2}
    {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d} {z : State F} (q : Current a A w L z)
    (i : Fin a.1.2) : leg z i.val < width z := by
  obtain ⟨_,_,_,_,_,_,y⟩ := from_current q
  rw [leg,y.tip]
  exact Fin.isLt _

end

/-! Only a fixed number of linear passes are needed to separate the scalar columns, group the axes and count the rows. -/
section
open Nested.Seats

theorem column {Y : Type} {e : Y} {f : Item → Y} (h : Fixed F f)
    (x : I → Line F) (z : Fixed F (fun _ : ℕ × Mem Item => e)) (b : Budget T)
    (l : ∀ i, ((x i).1.1:ℝ) ≤ T i) (p : Paid F x (fun i => points (x i)) T) :
    Paid F x (fun i => tab e (x i).1.1 (fun j => f (point (x i) j))) T := by
  have a := Fixed.var (F:=F) (X:=(ℕ × Mem Item) × ℕ)
  have r := Fixed.var (F:=F) (X:=Line F)
  refine (((r.fst.fst.paid x b).pair p).seq (Fixed.left.payTab z
    ((a.fst.snd.get a.snd).seq h) _ b l)).congr ?_
  intro i
  funext j
  by_cases e : j < (x i).1.1 <;> simp [tab,points,e]

theorem pay_counts (x : I → ℕ × Mem ℕ) (b : Budget T) (u : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => (counts (x i).2 (x i).1).1) T := by
  have v := Fixed.var (X:=((ℕ × Mem ℕ) × ℕ) × Pair) (F:=F)
  have k := v.fst.fst.snd.get v.fst.snd
  have e := v.snd.fst.get k
  exact (Fixed.left.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
    ((v.snd.fst.put k (e.inc (Fixed.num 1))).pair (v.snd.snd.put v.fst.snd e)) x b u).fst

end

/-! A single uniform executable produces the tables. Both unbounded stack heights and the number of selected roots are absent from the price bound. -/
theorem pay_prepare (x : I → Query F) (b : Budget T)
    (w : ∀ i, ((x i).1.1.1:ℝ) * ((4*(x i).1.1.2+2:ℕ):ℝ) ≤ T i)
    (u : ∀ i, ((x i).2.1:ℝ) ≤ T i) :
    Paid F x (fun i => prepare (x i)) T := by
  have l (i) : ((x i).1.1.1:ℝ) ≤ T i :=
    (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ (4*(x i).1.1.2+2:ℕ) by
      exact_mod_cast (by omega : 1 ≤ 4*(x i).1.1.2+2))).trans (w i)
  have m := Paid.input (F:=F) (a:=x) (T:=T)
  have p := pay_points (fun i => (x i).1) b w
  have z := Fixed.var (F:=F) (X:=Item)
  have a := m.fst.seq (column z.fst _ (.num 0) b l p)
  have f := m.fst.seq (column z.snd.fst _ (.num 0) b l p)
  have d := m.fst.seq (column z.snd.snd.fst _ (.num 0) b l p)
  have o := m.fst.seq (column z.snd.snd.snd.fst _ (.int 0) b l p)
  have e := m.fst.seq (column z.snd.snd.snd.snd _ (.int 0) b l p)
  have c := (m.snd.fst.pair f).seq (pay_counts _ b u)
  have n := m.fst.fst.fst
  have v := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ) × ℕ)
  have g := (n.pair f).seq (Fixed.left.payTab (.bit false)
    ((v.fst.snd.get v.snd).eq v.snd) _ b l)
  have t := Fixed.var (F:=F) (X:=(ℕ × ℕ × Mem ℕ × Mem ℕ) × ℕ)
  have y := (n.pair (m.snd.snd.pair (f.pair c))).seq (Fixed.left.payTab (.bit false)
    (((t.fst.snd.snd.fst.get t.snd).eq t.snd).both
      (((Fixed.num 4).times t.fst.snd.fst).leN (t.fst.snd.snd.snd.get t.snd))) _ b l)
  have j := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  have h := (n.pair g).seq (Fixed.left.enumerate (j.fst.snd.get j.snd) _ b l)
  have k := (n.pair y).seq (Fixed.left.enumerate (j.fst.snd.get j.snd) _ b l)
  have r := (n.pair f).seq (Fixed.left.preimages (v.fst.snd.get v.snd) _ b l)
  exact a.pair (f.pair (d.pair (o.pair (e.pair (c.pair (g.pair (y.pair (h.pair (k.pair r)))))))))

/-! Charged selection from the actual state. The starting settings contain the mask of original pair numbers. -/
section
open Tables
open scoped Classical
variable {a : Settings} {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ}
  {L : Prices a.1.1 d} {z : State F} {V : Selection a.1.2}
  {k : ℕ} {δ : ℝ} {reader : Reader F}

abbrev Entrance (F : Type) := Settings × State F

def args (y : Entrance F) : Query F :=
  (((width y.2,y.1.2.1.1^2),cabinet y.2),height y.2,y.1.2.1.1^4)

def storeEntry (y : Entrance F) : Tables × Settings := (entryTables y.1 y.2,screened y.1 y.2)

theorem fixed_args : Fixed F (fun y : Entrance F => args y) := by
  have z := Fixed.var (F:=F) (X:=Entrance F)
  have v := z.snd.snd.fst.fst
  have b := (v.pair (.num 0)).seq Branched.fixed_start
  have u := z.fst.snd.fst.fst
  have a := v.fst.fst.fst.fst
  exact ((a.fst.pair (u.seq (Interval.fixed_power 2))).pair b).pair
    (a.snd.pair (u.seq (Interval.fixed_power 4)))

theorem pay_entry (x : I → Entrance F) (b : Budget T)
    (w : ∀ i, (width (x i).2:ℝ) * ((4*(x i).1.2.1.1^2+2:ℕ):ℝ) ≤ T i)
    (u : ∀ i, (height (x i).2:ℝ) ≤ T i) (m : ∀ i, ((x i).1.1.2:ℝ) ≤ T i) :
    Paid F x (fun i => storeEntry (x i)) T := by
  have h : Paid F x (fun i => entryTables (x i).1 (x i).2) T :=
    (fixed_args.paid x b).seq (pay_prepare _ b w u)
  have a := Fixed.var (F:=F) (X:=Entrance F × Tables)
  have j := Fixed.var (F:=F) (X:=(Entrance F × Tables) × ℕ)
  have v := j.fst.snd
  have i := j.fst.fst.snd.snd.fst.snd.snd.fst.get j.snd
  have y := v.snd.snd.snd.snd.snd.snd.snd.fst.get (v.snd.fst.get i)
  have c := (j.fst.fst.fst.snd.snd.snd.get j.snd).both y.neg
  have t := Paid.input (F:=F) (a:=x) (T:=T)
  have g := (t.pair h).seq (a.fst.fst.fst.snd.payTab (.bit false) c _ b m)
  exact h.pair (t.fst.fst.pair (t.fst.snd.fst.pair (t.fst.snd.snd.fst.pair g)))

/-! Compare the charged entrance calculation with one restoration allowance in the units of the ordinary controller. -/
def entryCost (δ : ℝ) (a : Settings) (N : ℕ) :=
  ((a.2.1.1^15:ℕ):ℝ) * Interval.rate δ a.2.1.1 N

theorem entry_floor (e : 0 < δ) (r : Room a z N) :
    1 ≤ entryCost δ a N ∧
    (width z:ℝ)*((4*a.2.1.1^2+2:ℕ):ℝ) ≤ entryCost δ a N ∧
    (height z:ℝ) ≤ entryCost δ a N ∧ (a.1.2:ℝ) ≤ entryCost δ a N := by
  obtain ⟨v,b,c,f,k⟩ := r
  have p : 0 < a.2.1.1 := by
    by_contra! u
    rw [Nat.eq_zero_of_le_zero u] at v
    simp at v
  have d : 0 < a.2.1.1^12 := pow_pos p _
  have h : 0 < N := by omega
  have l := Rounds.page_input e d N
  rw [page_eq p] at l
  have z' : (N:ℝ) ≤ entryCost δ a N :=
    (le_mul_of_one_le_left (Nat.cast_nonneg N) (Nat.one_le_cast.mpr d)).trans l
  refine ⟨(Nat.one_le_cast.mpr h).trans z',?_ ,
    (Nat.cast_le.mpr (by omega : height z ≤ N)).trans z',
    (Nat.cast_le.mpr (by omega : a.1.2 ≤ N)).trans z'⟩
  have y : a.2.1.1^2 ≤ a.2.1.1^12 := Nat.pow_le_pow_right p (by decide)
  have w : width z * (4*a.2.1.1^2+2) ≤ a.2.1.1^12 * N := by
    calc
      _ ≤ width z * (6*a.2.1.1^12) := Nat.mul_le_mul_left _ (by omega)
      _ = a.2.1.1^12 * (6*width z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact (by exact_mod_cast w : (width z:ℝ)*((4*a.2.1.1^2+2:ℕ):ℝ) ≤
    ((a.2.1.1^12:ℕ):ℝ)*N).trans l

theorem prepare_entry (x : I → Entrance F) (N : I → ℕ) (e : 0 < δ)
    (r : ∀ i, Room (x i).1 (x i).2 (N i)) :
    Paid F x (fun i => storeEntry (x i)) (fun i => entryCost δ (x i).1 (N i)) :=
  pay_entry x (fun i => (entry_floor e (r i)).1) (fun i => (entry_floor e (r i)).2.1)
    (fun i => (entry_floor e (r i)).2.2.1) (fun i => (entry_floor e (r i)).2.2.2)

/-! Build the initial stock and virtual depot from the ordinary input within one restoration budget. -/
section
open Matrix Skew Skew.Hubs Wedge Wedge.Recover Packing
variable {A₀ : Mat F a.1.1 a.1.2} {V₀ : Type} [Fintype V₀]
  {j₀ : V₀ → Fin (width z)} {k₀ : V₀ → ℕ}

def limit (a : Settings) := 5*a.2.1.1^2+2
def smallLimit (a : Settings) := 4*a.2.1.1^4+2

def entryStock (a : Settings) (z : State F) :=
  Stock.create (width z) a.1.2 (limit a) (cabinet z) (entryTables a z)
    z.2.1.2.2 z.2.2

def firstDepot (a : Settings) (z : State F) :=
  upperDepot z.2.1.1 (entryTables a z)

structure Supports (z : State F) (N : ℕ) : Prop where
  count : Phys.Reader.Collect.mass (width z) (Roll.layer (cabinet z)) ≤ 120*N
  height : ∀ i : Fin (width z), ((cabinet z).2 i.val).2.1 ≤ 200*(N+1)^2

def Launched (a : Settings) (z : State F) (N : ℕ)
    (τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)) :=
  Positioned (entryStock a z) z.2.1.2.2 (ticket τ) (a.2.1.1^2) (limit a)
    (smallLimit a) 0 N (firstLabel (width z) (a.2.1.1^2) (cabinet z))
    (cabinet z) (start (firstDepot a z) 0)

abbrev InitialState (F : Type) := (Tables × Settings) × Stock F × Depot F

def startPeriod (y : Entrance F) : InitialState F :=
  (storeEntry y,entryStock y.1 y.2,firstDepot y.1 y.2)

theorem launch_input (e : 0 < δ) (x : I → Entrance F) (r : I → ℕ)
    (w : ∀ i, Room (x i).1 (x i).2 (r i))
    (v : ∀ i, ∀ j < width (x i).2, depths (entryTables (x i).1 (x i).2) j ≤
      4*(x i).1.2.1.1^2) :
    Paid F x (fun i => startPeriod (x i)) (fun i => entryCost δ (x i).1 (r i)) := by
  let U := fun i => entryCost δ (x i).1 (r i)
  have h : Budget U := fun i => (entry_floor e (w i)).1
  have z₁ := Paid.input (F:=F) (a:=x) (T:=U)
  have a₀ := prepare_entry x r e w
  have g := fixed_args.paid x h
  have n := g.fst.fst.fst
  have b := g.fst.fst.snd
  have cb := g.fst.snd
  have d₀ := b.thenFixed (((Fixed.num 5).times Fixed.var).inc (.num 2)) h
  have u (i) : (width (x i).2:ℝ)*((4*(x i).1.2.1.1^2+2:ℕ):ℝ) ≤ U i :=
    (entry_floor e (w i)).2.1
  have a₁ (i) : (width (x i).2:ℝ) ≤ U i :=
    (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ (4*(x i).1.2.1.1^2+2:ℕ) by
      exact_mod_cast (by omega : 1 ≤ 4*(x i).1.2.1.1^2+2))).trans (u i)
  have ma := z₁.fst.fst.snd
  have stock := ((n.pair (ma.pair d₀)).pair
    (cb.pair (a₀.fst.pair (z₁.snd.snd.fst.snd.snd.pair z₁.snd.snd.snd)))).seq
    (Stock.paid_create _ h a₁ (fun i => (entry_floor e (w i)).2.2.2))
  have depot := z₁.snd.snd.fst.fst.fst.pair ((n.pair (a₀.fst.pair cb)).seq
    (pay_trimmed _ (fun i => (x i).1.2.1.1^2) h v u)).snd
  exact a₀.pair (stock.pair depot)

end

end

end NR53.Branched.Rescan.Period
