import NR53.TieLabObserveMounted
import NR53.FrameRunThin
import NR53.FrameRunApply
import NR53.NeedleFile
import NR53.SliceFeeSelection
import NR53.UncutLongMove

/-! Extract the whole normalized input for the next traversal, including the two-by-two leaf operators. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}
open Postorder.Split Contacts.Remap Branched.Refill
variable {cuts : Postorder.Split.Table} {i j k o : ℕ} {pos : Mem ℕ}
  {sites : ι → Postorder.Split.Table} {p₀ : ι → Mem ℕ} {packets : ι → Replace.Packet F}
  {vs : Fast.Ranges}
variable {labels₀ : ι → Mem ℕ} {fees₀ : ι → Mem ℤ} {vs₀ : ι → Fast.Ranges}
  {c₀ : ι → Mem F} {α₀ : ι → ℤ} {args : ι → Fast.Input F} {dim : ι → ℕ}
  {J₀ : Type} {h : ι → J₀}

theorem paid_post (s : ∀ i, Full (n₀ i) (a₀ i) (Z i)) (labels₀ : ι → Mem ℕ) :
    Paid F (fun i => (labels₀ i,Uncut.thin (Z i)))
      (fun i => post (n₀ i) (a₀ i) (labels₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  let T := fun i => rate (n₀ i) (a₀ i)
  let t := fun i => result (n₀ i) (Z i)
  have b : Budget T := fun _ => rate_pos _ _
  have m (i) : (n₀ i:ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans (rate_room _ _)
  have p := Paid.input (F:=F) (a:=fun i => (labels₀ i,Uncut.thin (Z i))) (T:=T)
  have dim := p.snd.fst.fst.fst.fst.fst.congr (fun i => (s i).start.size)
  have u := p.snd.seq (paid s)
  have f := (dim.fst.pair u.snd.snd).seq (pay_copy n₀ (fun i => (t i).2.2) b m)
  have page := pay_page dim.fst dim.snd p.fst f u.fst b
  exact ((page.pair (p.snd.seq (paid_dir s))).pair (p.snd.seq (paid_keys s))).pair u.snd.fst

/-! The first station presents zero records. It has an empty interval map, the input prices, and the identity leaf operator. -/
def noneAt : Fast.Ranges := ((0,fun _ => (0,0)),fun _ _ => 0,fun _ _ => 0)

theorem first_indexed (F : Type) [Field F] [DecidableEq F] (n a : ℕ) :
    Indexed n a (firstTape F n) noneAt := by
  refine ⟨Nat.zero_le _,Nat.zero_le _,fun labels fees => ?_⟩
  exact ⟨⟨rfl,rfl,fun k h => (Nat.not_lt_zero _ h).elim,fun k h => (Nat.not_lt_zero _ h).elim⟩,
    fun k h => (Nat.not_lt_zero _ h).elim,fun k h => (Nat.not_lt_zero _ h).elim,
    fun k h => (Nat.not_lt_zero _ h).elim⟩

theorem first_resume (F : Type) [Field F] [DecidableEq F] (π : Fin n → ℤ) :
    Gauge.resume (firstTape F n) π = firstTape F n := by
  let w := Gauge.fresh (firstTape F n) π
  let x := Retie.job n w.1 w.2.2
  have c : x.count = 0 := rfl
  change x.refreshed = _
  refine Prod.ext c (Prod.ext (Prod.ext rfl ?_) ?_)
  · funext i
    change x.newFlags i = _
    rw [Postorder.Job.newFlags,c,tab_out _ _ (Nat.zero_le _)]
    rfl
  funext i
  change x.newCols i = _
  rw [Postorder.Job.newCols,c,rectangle,tab_out _ _ (Nat.zero_le _)]
  rfl

theorem first_charges (F : Type) [Field F] [DecidableEq F] (π : Fin n → ℤ) :
    Gauge.charges (firstTape F n) π = π :=
  funext fun i => pad_axis π 0 i

theorem first_turn [NeZero n] (F : Type) [Field F] [DecidableEq F] (τ : Reprice.Task X n)
    (π : Fin n → ℤ) : Gauge.turn τ (firstTape F n) π 1 = 1 := by
  rw [Gauge.turn,Matrix.mul_one]
  exact Gauge.byPair_id (Gauge.peer τ)

def initial (F : Type) [Field F] [DecidableEq F] (n a : ℕ) (labels : Mem ℕ) (π : Fin n → ℤ) :=
  mount n a (firstTape F n) labels π noneAt

/-! The empty station is constructed by a single axis scan and constant empty memories. -/
theorem paid_initial (n a : ι → ℕ) (labels : ι → Mem ℕ) (init : ∀ i, Fin (n i) → ℤ)
    (b : Budget time) (u : ∀ i, (n i:ℝ) ≤ time i) :
    Paid F (fun i => ((n i,a i),labels i,padAxes (init i) 0))
      (fun i => initial F (n i) (a i) (labels i) (init i)) time := by
  let t := fun i => ((n i,a i),labels i,padAxes (init i) 0)
  have v := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Mem ℕ × Mem ℤ)
  have x := Fixed.var (F:=F) (X:=((ℕ × ℕ) × Mem ℕ × Mem ℤ) × ℕ)
  have e := v.fst.fst.payTab (.num 0) x.snd t b u
  have w := Fixed.num (F:=F) (X:=(ℕ × ℕ) × Mem ℕ × Mem ℤ) 0
  have q : Fixed F (fun _ : (ℕ × ℕ) × Mem ℕ × Mem ℤ => noneAt) :=
    (w.pair (w.pair w).empty).pair (w.empty.empty.pair w.empty.empty)
  have j : Fixed F (fun t : (ℕ × ℕ) × Mem ℕ × Mem ℤ => firstTape F t.1.1) := by
    have f := Fixed.int (F:=F) (X:=(ℕ × ℕ) × Mem ℕ × Mem ℤ) 0
    have d := (w.pair (f.empty.pair (f.pair (f.pair (Fixed.bit false).empty)))).empty
    exact w.pair ((v.fst.fst.pair d).pair (Fixed.lit 0).empty.empty)
  have y := Paid.input (F:=F) (a:=t) (T:=time)
  exact ((pay_page y.fst.fst y.fst.snd y.snd.fst y.snd.snd (j.paid t b) b).pair
    (q.paid t b)).pair e

/-! Build only the numerical launch data and the compact index of old tower cells. Every later tower read is charged its search time. -/
abbrev Package (F : Type) := Fast.Input F × Mem F × ℤ × ℕ

def screen (w : Package F) :=
  (localInput w.1.1 w.2.1 w.2.2.1 w.2.2.2,
    Fast.Frozen.projected (Fast.cache w.1.1 w.1.2))

theorem paid_visible (a : ι → Fast.Input F) (b : ∀ i, Fast.Good (a i).1 (a i).2) :
    Paid F a (fun i => ((a i).1.heads,(a i).1.fees)) (fun i => Fast.timing (a i)) := by
  let T := fun i => Fast.timing (a i)
  have r (i) : ((a i).1.width:ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans (Fast.time_room _).2.1
  have t : Budget T := fun _ => Fast.time_pos _
  exact ((Fast.paid_cache a).seq (Fast.paid_headers _ t r)).congr
    (fun i => Prod.ext (b i).heads_eq (b i).fees_eq)

theorem paid_board (w : ι → Package F) (b : ∀ i, Fast.Good (w i).1.1 (w i).1.2) :
    Paid F w (fun i => (screen (w i)).1.1) (fun i => Fast.timing (w i).1) := by
  let T := fun i => Fast.timing (w i).1
  have t : Budget T := fun _ => Fast.time_pos _
  have v := Fixed.var (F:=F) (X:=Package F)
  have a := v.fst.fst.fst.fst
  have e := (v.fst.fst.fst.snd.get a.snd.snd.fst).paid w t
  have z := (((Fixed.int 0).minus v.snd.snd.fst).congr (fun x => zero_sub x.2.2.1)).paid w t
  have x := Paid.input (F:=F) (a:=w) (T:=T)
  have u := x.fst.seq (paid_visible _ b)
  have l := (a.snd.fst.fst.fst.pair a.fst).paid w t
  have m := (Fixed.num (F:=F) 0).empty.paid w t
  exact ((((l.pair (u.fst.pair (e.pair x.snd.fst))).pair u.snd).pair
    (z.pair (x.snd.snd.snd.pair m))).pair ((Fixed.num 0).paid w t |>.pair
      ((Fixed.lit 0).empty.empty.paid w t)))

theorem paced_screen (w : ι → Package F) (b : ∀ i, Fast.Good (w i).1.1 (w i).1.2) :
    Paced F w (fun i => screen (w i)) (fun i => Fast.timing (w i).1)
      (fun i => logFactor (w i).1.2.1.1) := by
  have y := Fast.Frozen.from_file (fun i => (w i).1) b
  have d := (Fast.paid_cache (fun i => (w i).1)).seq (Fast.Frozen.pay_projected _)
  exact (((paid_board w b).paced _).pair (Paced.input.fst.seq y)).pair
    ((Paid.input.fst.seq d).paced _)

/-! The row and column dimensions suffice for a full uncut launch, including its old-stack directory. -/
def allot (n : ℕ) := 20*(n+1)

theorem allot_pad (s : a ≤ n) : Uncut.Padding a n (allot a) (allot n) 1 :=
  Uncut.Padding.twenty s (by omega) (by omega)

theorem Indexed.sparse (v : Indexed n a κ vs)
    (e : Uncut.thin z = localInput (emptyPage n a labels fees κ) c α l) :
    Uncut.Extra.LowInk z n (allot a) := by
  intro i
  change Pile.inked ((Uncut.thin z).2 i.val) ≤ _
  rw [e]
  exact ((v.good labels fees).ink_towers i.val).trans
    (v.count.trans (by unfold allot;omega))

theorem Indexed.space (v : Indexed n a κ vs) (labels : Mem ℕ) (fees : Mem ℤ) :
    (Fast.Frozen.projected (Fast.cache (emptyPage n a labels fees κ) vs)).2.2.1 ≤
    10000 * allot n * allot a := by
  change n*(vs.1.1+1)+κ.1 ≤ _
  refine (Nat.add_le_add (Nat.mul_le_mul_left n (Nat.succ_le_succ v.count)) v.length).trans ?_
  unfold allot
  nlinarith [Nat.zero_le (n*a)]

theorem Indexed.timing (v : Indexed n a κ vs) (labels : Mem ℕ) (fees : Mem ℤ) :
    Fast.timing (emptyPage n a labels fees κ,vs) ≤ 20*rate n a := by
  change (κ.1:ℝ)+((vs.1.1:ℝ)+1)*((n:ℝ)+1) ≤ _
  refine le_trans (b:= (↑(10*n:ℕ):ℝ)+((↑(4*a+2:ℕ):ℝ)+1)*((n:ℝ)+1))
    (by have := v.count;have := v.length;gcongr) ?_
  unfold rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

/-! A request carries only the visible file, two interval directories, origin, budget, and the exposed rectangular grid with its stored order. -/
section
open Phys.Uncut
variable {e : ℕ}

section

abbrev Call (F : Type) := Package F × RankedGrid F

def seed (w : Call F) := (screen w.1).2

def step (n a : ℕ) (w : Call F) (z : Cabinet F) :=
  post n a w.1.1.1.root (conclude z)

structure Permitted (n a : ℕ) (w : Call F) (z : Cabinet F) : Prop where
  indexed : ∃ labels fees κ, w.1.1.1 = emptyPage n a labels fees κ ∧ Indexed n a κ w.1.1.2
  rows : a ≤ n
  input : Uncut.thin z = (screen w.1).1
  ready : Uncut.Extra.Prepared n z w.2
  report : ∀ J root ans, Uncut.Completed (n:=n) J root z ans → Full n a (conclude z)

def setup (u : Mounted F) (c : Mem F) (α : ℤ) (l : ℕ) (grid : Grid F) : Call F :=
  ((u.1,c,α,l),grid,u.2)

theorem permission [NeZero n]
    (h : Result τ q a s P d K D f W color κ π p labels (padAxes π 0) c l z)
    (v : Uncut.Depicts a (transport D (adjusted s d K f)) (D *ᵥ center s f) grid)
    (b : Restitch.Numbered (emptyPage n a labels (padAxes π 0) κ) n (Retie.keys n κ))
    (r : a ≤ n) (i : Indexed n a κ vs) (t : 0 < l) :
    Permitted n a (setup (mount n a κ labels π vs) c (P s) l grid) z := by
  have j := h.prepare _ _ t v b
  exact ⟨⟨labels,padAxes π 0,κ,rfl,i⟩,r,h.input,j,
    fun _ _ _ y => full j y h.input i.length h.next⟩

variable {w : Call F}

theorem Permitted.padding (b : Permitted n a w z) :
    Padding z.1.1.1.1.1.2 n (allot a) (allot n) 1 := by
  obtain ⟨_,_,_,m,_⟩ := b.indexed
  have h := congrArg (fun v : Cabinet F => v.1.1.1.1.1.2) b.input
  change z.1.1.1.1.1.2 = w.1.1.1.rows at h
  rw [h,m]
  exact allot_pad b.rows

theorem Permitted.size (b : Permitted n a w z) :
    (w.1.1.1.width,w.1.1.1.rows) = (n,a) := by
  obtain ⟨_,_,_,m,_⟩ := b.indexed
  rw [m]
  rfl

theorem Permitted.timing (b : Permitted n a w z) :
    Fast.timing w.1.1 ≤ 20*rate n a := by
  obtain ⟨labels,fees,_,m,i⟩ := b.indexed
  change Fast.timing (w.1.1.1,w.1.1.2) ≤ _
  rw [m]
  exact i.timing labels fees

theorem Permitted.low (b : Permitted n a w z) :
    logFactor w.1.1.2.1.1 ≤ logFactor (allot n) := by
  obtain ⟨_,_,_,_,i⟩ := b.indexed
  apply logFactor_mono
  have := i.count
  have := b.rows
  unfold allot;omega

theorem Permitted.good (b : Permitted n a w z) :
    Fast.Good w.1.1.1 w.1.1.2 := by
  obtain ⟨labels,fees,_,m,i⟩ := b.indexed
  rw [m]; exact i.good _ _

end

/-! Install the local state and construct the full numerical arguments on the padded dimensions. -/
section
variable {w : Call F} {X₀ : ι → Call F}

theorem paid_limits (s : ∀ i, Permitted (n₀ i) (a₀ i) (X₀ i) (Z i)) (b : Budget time) :
    Paid F X₀ (fun i => ((allot (a₀ i),allot (n₀ i)),n₀ i,1)) time := by
  have y := Paid.input (F:=F) (a:=X₀) (T:=time)
  have p := y.fst.fst.fst.fst.fst
  have t := (p.snd.fst.fst.fst.pair p.fst).congr (fun i => (s i).size)
  have h := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have l := (Fixed.num 20).times (h.fst.inc (.num 1))
  have r := (Fixed.num 20).times (h.snd.inc (.num 1))
  exact t.thenFixed ((r.pair l).pair (h.fst.pair (.num 1))) b

theorem paced_launch (s : ∀ i, Permitted (n₀ i) (a₀ i) (X₀ i) (Z i)) :
    Paced F X₀ (fun i => (arguments (Z i) (n₀ i) (allot (a₀ i)) (allot (n₀ i)) 1 (X₀ i).2,
      seed (X₀ i))) (fun i => rate (n₀ i) (a₀ i)) (fun i => logFactor (allot (n₀ i))) := by
  let T := fun i => rate (n₀ i) (a₀ i)
  let Q := fun i => logFactor (allot (n₀ i))
  have y := Paced.input (F:=F) (a:=X₀) (T:=T) (Q:=Q)
  have b : Budget T := fun _ => rate_pos _ _
  have u := ((paced_screen (fun i => (X₀ i).1) (fun i => (s i).good)).grow
    (U:=T) 20 (fun i => by rw [Nat.cast_ofNat];exact (s i).timing)).cap
      (P:=Q) (fun i => (s i).low)
  have t := y.fst.seq u
  have r := t.fst.congr (fun i => (s i).input.symm)
  exact (((paid_limits s b).paced Q).pair (r.pair y.snd)).pair t.snd

end

end

end NR53.Repair.Actual.Observed
