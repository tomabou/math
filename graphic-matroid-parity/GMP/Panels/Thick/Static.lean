import GMP.Panels.Thick.TimeTable
import GMP.Panels.Thick.Scatter

/-!
# One common initialization of the ancestry arrays
-/

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

abbrev Header := ℕ × ℕ
abbrev Static := Header × Sparse × Sparse

def depth (n : ℕ) := 12 * (Time.width n+1)
def span (n m : ℕ) := 64 * Tree.capacity n m

def header (n m : ℕ) : Header := (depth n,span n m)
def static (n m : ℕ) (z : Trail.Source) : Static :=
  let j := Lift.plan (depth n) z.2.2
  (header n m,j,dates n m z (depth n) j)

def amount (n m : ℕ) (z : Trail.Source) := z.2.2.1.size + records n m

def widthCode {N : X → ℕ} (n : View Bit N) :
    Code (fun x => Time.width (N x)) (fun x => Time.width (N x)) where
  run x := Outer.bits (N x)
  checked := Outer.checkedBits n
  value x := (Outer.bits_spec _).1
  time := ⟨9,1,fun x => by
    simp only [pow_one]
    have := (Outer.bits_spec (N x)).2
    omega⟩

def depthCode {N : X → ℕ} (n : View Bit N) :
    Code (fun x => Time.width (N x)) (fun x => depth (N x)) :=
  (Code.number _ 12).mul ((widthCode n).add (.number _ 1))

theorem depth_small (N : X → ℕ) :
    Poly (fun x => Time.width (N x)) (fun x => depth (N x)) :=
  ⟨12,1,fun _ => by rw [pow_one]; exact le_rfl⟩

def buildCode {N M : X → ℕ} {src : X → Trail.Source}
    (n : View Bit N) (m : View Bit M) (source : View Bit src) :
    Linear (fun x => Time.width (N x)) (fun x => amount (N x) (M x) (src x))
      (fun x => static (N x) (M x) (src x)) := by
  let rate x := Time.width (N x)
  let cost x := amount (N x) (M x) (src x)
  let lengths := (Code.fixed rate (.pure .index n)).both (Code.fixed rate (.pure .index m))
  let size := lengths.map (g := fun x => span x.1 x.2)
    (by unfold span Tree.capacity; fixed_formula)
  let boot := Linear.simple cost ((depthCode n).both size)
  let chart : View Bit (fun x => (src x).2.2) := .snd (.snd source)
  let j := (Lift.planCode (depthCode n) (depth_small N) chart).expand
    (n := cost) (fun _ => Nat.le_add_right _ _)
  let d := dateCode (.comp (.fst .arg) source) (T := Prod.snd) (.snd .arg)
    ((depthCode n).left Sparse) ((depth_small N).change Prod.fst (fun _ => le_rfl))
    ((Code.fixed rate (.pure .index n)).left Sparse) ((Code.fixed rate (.pure .index m)).left Sparse)
  let dd := d.expand (n := fun x => cost x.1) (fun _ => Nat.le_add_left _ _)
  exact boot.both (j.extend dd)
end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

abbrev Init (W : Type) := Plugs.Source W × ℕ
def words (x : Init W) := x.1.1.2.2.1.1
def order (x : Init W) := x.1.1.1.1
def pairs (x : Init W) := x.1.1.1.2

def initCode (W : Type) :
    Linear (fun x : Init W => Time.width (order x))
      (fun x => amount (order x) (pairs x) (words x))
      (fun x => static (order x) (pairs x) (words x)) :=
  buildCode (N := order) (M := pairs) (src := words)
    (by unfold order; certify_cost) (by unfold pairs; certify_cost) (by unfold words; certify_cost)

def init (W : Type) : Routine Bit (Init W) (Kit W Static) :=
  ⟨fun x => GMP.Reduction.ArrayCode.keep x.1 ((initCode W).run x),
    .output (initCode W).checked (.split .fst .arg)⟩

def Known (h : FrozenChart G s t k a) (v : Static) := v = static n m (Trail.source h)

theorem Cap (sh : Budget.Shape n m k) : span n m ≤ 2 ^ depth n := by
  have p := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp sh.depth
  have lim : 10*Time.width n + 5 ≤ depth n := by unfold depth; omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) lim)
  rw [pow_add]
  unfold span
  norm_num
  omega

theorem span_room (n m : ℕ) : Tour.room n m + 1 < span n m := by
  unfold Tour.room span Tree.capacity
  omega

theorem span_chart (n m : ℕ) : 6*Tree.capacity n m + 1 < span n m := by
  unfold span Tree.capacity; omega

theorem Known.header {v : Static} (know : Known h v) :
    v.1 = Navigation.header n m := by rw [know]; rfl

theorem Known.jumps {v : Static} (know : Known h v) (sh : Budget.Shape n m k) :
    Jumps h (depth n) v.2.1 := by
  rw [know]
  exact ⟨Lift.standard (parent_bound h),
    (show Tree.capacity n m ≤ span n m by have := span_chart n m; omega).trans (Cap sh)⟩

theorem Known.days {v : Static} (know : Known h v) (sh : Budget.Shape n m k) :
    Dated h v.2.2 := by
  rw [know]
  exact (Known.jumps (h := h) (v := static n m (Trail.source h)) rfl sh).dates_ok

theorem init_value (base : Base h L P) (w : W) :
    ((init W).run (h.stems L a.rows P w,k)).1 =
      (h.stems L a.rows P w,static n m (Trail.source h)) := by
  change (_,((initCode W).run (h.stems L a.rows P w,k)).1) = _
  rw [(initCode W).value]
  change (_,static n m L.1) = _
  rw [base.lib.source]

theorem init_price (W : Type) : ∃ c d, ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L P}, Base h L P → ∀ w : W,
    ((init W).run (h.stems L a.rows P w,k)).2 ≤ price c d n * m := by
  obtain ⟨B,⟨c,d,b⟩,pay⟩ := (initCode W).time
  refine ⟨c*60,d,?_⟩
  intro n m k G s t a h L P base w
  let x : Init W := (h.stems L a.rows P w,k)
  have dense := base.size.dense
  have pos := base.size.pairs
  have num : amount (order x) (pairs x) (words x) + 1 ≤ 60*m := by
    change L.1.2.2.1.size + records n m + 1 ≤ 60*m
    rw [base.lib.source]
    change h.charts.1.size + records n m + 1 ≤ _
    rw [h.table_size]
    unfold Tree.capacity records
    omega
  refine (pay x).trans ((Nat.mul_le_mul (b x) num).trans ?_)
  change c * (Time.width n + 1)^d * (60*m) ≤ _
  rw [price]
  exact le_of_eq (by ring)
end GMP.Panels.Thick.Navigation
