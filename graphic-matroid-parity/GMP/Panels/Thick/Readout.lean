import GMP.Panels.Thick.Measurements
import GMP.Plugs.Select

/-!
# One occupied cut

The decoder supplies the cofactor and lifted units in the order of the
provided pair array. This operation preserves that array, counts the
pairs by descendant and determines the reader. Its charged cost is
linear in the length of the pair array with polynomial width overhead.
-/

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


abbrev Start := Header × Sparse
abbrev Call := Start × Decoder.Input
abbrev Work := Call × Array Bit × ℕ × ℕ
abbrev Report := Array Bit × (ℕ × ℕ) × Sparse × ℕ

def inspect (q : Work) := q.1.2.2.2.1.1
def list (q : Work) := q.1.2.2.2.2
def base (q : Work) := q.1.2.1.2.1
def limit (q : Work) := q.1.2.1.2.2
def height (q : Work) := q.1.1.1.1
def size (q : Work) := q.1.1.1.2
def jumper (q : Work) := q.1.1.2
def data (q : Work) := counter (inspect q).2.2 (height q) (size q) (list q)
def address (q : Work) (s : Sparse) :=
  supplied (inspect q) (height q) (size q) (jumper q) s (base q) (limit q) (list q) q.2.1

def measure : Linear height (fun q => (list q).size)
    (fun q => (data q,address q (data q))) := by
  let top : Code height height := .fixed _ (by unfold height; fixed_formula)
  let cap : Code height size := .fixed _ (by unfold size; fixed_formula)
  let src : View Bit inspect := by unfold inspect; certify_cost
  let arr : View Bit list := by unfold list; certify_cost
  let jump : View Bit jumper := by unfold jumper; certify_cost
  let cnt := counterCode (c := fun q => (inspect q).2.2) top (.param _) cap
    (.snd (.snd src)) arr
  let id : Code height base := .fixed _ (by unfold base; fixed_formula)
  let goal : Code height limit := .fixed _ (by unfold limit; fixed_formula)
  let last := suppliedCode (top.left Sparse) (.param _) (cap.left Sparse)
    (.comp (.fst .arg) src) (.comp (.fst .arg) jump) (R := Prod.snd) (.snd .arg)
    (id.left Sparse) (goal.left Sparse) (.comp (.fst .arg) arr)
    (B := fun z => z.1.2.1) (.fst (.snd (.fst .arg)))
  exact cnt.extend last

def decode (q : Call) : Run Work :=
  let u := frame Decoder.run ((q.1,q.2.1),q.2)
  (((u.1.1.1,u.1.1.2,u.1.2.1),u.1.2.2),u.2)

theorem checkedDecode : Checked Bit decode := by
  certify_cost [Decoder.run_checked]

def work (q : Call) : Run (Call × Report) :=
  Cost.bind (decode q) fun w =>
    let z := GMP.Reduction.ArrayCode.keep w (measure.run w)
    ((z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.1.2),z.2)

theorem checkedWork : Checked Bit work := by
  have a := Checked.output measure.checked
    (q := fun z : Work × Sparse × ℕ => (z.1.1,z.1.2.1,z.1.2.2,z.2)) (by certify_cost)
  exact checkedDecode.pipe a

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


open GMP.Near.Micro

variable {X : Array ℕ} {r₀ : Report}

def submit (D : Start) (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points)
    (i : ℕ) (Q : UMP.Selection m) (X : Array ℕ) : Call :=
  (D,((n,m),h.CutId i,h.target i Q),(a.rows,P),L,X)

structure Complete (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (X : Array ℕ) (r : Report) : Prop where
  bits : Decoder.Beta h i Q X r.1
  lift : h.Shows (Plugs.restrict ((n,m),r.2.1)) (h.lifted i Q)
  counts : r.2.2.1 = counter h.charts (depth n) (span n m) X
  reads : ∃ x, h.Readable i Q x ∧ r.2.2.2 = num x

theorem Complete.height (good : Complete h i Q X r₀) (sh : Budget.Shape n m k)
    (hj : h.family.keep k j) (sub : h.members j ⊆ h.members i)
    (read : Decoder.Recorded (Q ∩ h.pairs i) X) :
    loadOf h.charts (depth n) (span n m) r₀.2.2.1 (h.CutId j) = h.target j Q := by
  rw [good.counts]
  exact inside_count sh hj sub read

theorem shows_lift (hi : h.family.keep k i) (p : Plugs.Units)
    (eq : ∀ v, unitOf p.1 v + unitOf p.2 v = h.lifted i Q v) :
    h.Shows (Plugs.restrict ((n,m),p)) (h.lifted i Q) := by
  apply h.restrict_column p (funext eq)
  intro y nz
  obtain ⟨v,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  have mv := (mem_inter.mp (h.projection (left_ne_zero_of_mul hit)).2.1).1
  exact h.glyph_major (.inl (h.member_known hi.1 mv)) (glyph_uses (right_ne_zero_of_mul hit))

theorem finished (lib : Valid h L) (sh : Budget.Shape n m k) (hi : h.family.keep k i)
    (lit : h.Illuminated Q) (active : h.used Q i)
    (jump : Jumps h (depth n) table) (read : Decoder.Recorded (Q ∩ h.pairs i) X)
    {z : Array Bit × ℕ × ℕ} (bits : Decoder.Beta h i Q X z.1)
    (unit : ∀ v, unitOf z.2.1 v + unitOf z.2.2 v = h.lifted i Q v) (P : Tour.Points) :
    let call := submit (header n m,table) h L P i Q X
    Complete h i Q X (z.1,z.2,(measure.run (call,z)).1) := by
  dsimp only
  rw [measure.value]
  refine ⟨bits,shows_lift hi _ unit,?_,?_⟩
  · change counter L.1.2.2 (depth n) (span n m) X = _
    rw [lib.source]; rfl
  change ∃ x, h.Readable i Q x ∧ supplied L.1 (depth n) (span n m) table
    (counter L.1.2.2 (depth n) (span n m) X) (h.CutId i) (h.target i Q) X z.1 = num x
  rw [lib.source]
  exact supplied_ok sh hi lit active jump read bits

def Solves (fee : ℕ → ℕ) := ∀ {n m k i : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L P} {Q : UMP.Selection m} {table : Sparse} {X : Array ℕ},
    Base h L P → h.family.keep k i → h.Illuminated Q → h.used Q i →
    Jumps h (depth n) table → Decoder.Recorded (Q ∩ h.pairs i) X →
    let call := submit (header n m,table) h L P i Q X
    (work call).1.1 = call ∧ Complete h i Q X (work call).1.2 ∧
      (work call).2 ≤ fee n * (X.size+1)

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


open GMP.Near.Micro

theorem charge_poly (C c e : ℕ) :
    Poly Time.width (fun n => C*(10*Time.width n+1) + c*(depth n+1)^e + 1) := by
  have p := Poly.param Time.width
  exact (((Poly.const _ C).mul (((Poly.const _ 10).mul p).plus 1)).add
    ((Poly.const _ c).mul (((depth_small id).plus 1).power e))).plus 1

attribute [local irreducible] Decoder.run measure counter

theorem solve : ∃ fee, Poly Time.width fee ∧ Solves fee := by
  obtain ⟨C,decoder⟩ := Decoder.run_price
  obtain ⟨B,⟨c,e,b⟩,time⟩ := measure.time
  refine ⟨_,charge_poly C c e,?_⟩
  intro n m k i G s t a h L P Q table X ready hi lit active jump read
  obtain ⟨x,vis⟩ := lit.exits i hi active
  obtain ⟨nz,free⟩ := h.visible_iff.mp vis
  obtain ⟨rot,display⟩ := ready.first
  let data : Decoder.Data := ((a.rows,P),L,X)
  let arg : Decoder.Input := (((n,m),h.CutId i,h.target i Q),data)
  let z := Decoder.run arg
  let call : Call := ((header n m,table),arg)
  obtain ⟨back,bits,lift,pay⟩ := decoder ready.lib h.chart display hi read (h.projection nz).2.2 free
  have dq : decode call = ((call,z.1.2),z.2) := by
    change (((call.1,call.2.1,z.1.1),z.1.2),z.2) = _
    rw [show z.1.1 = data from back]
  change (work call).1.1 = call ∧ Complete h i Q X (work call).1.2 ∧
    (work call).2 ≤ (C*(10*Time.width n+1) + c*(depth n+1)^e + 1)*(X.size+1)
  simp only [work,dq,Cost.bind,GMP.Reduction.ArrayCode.keep]
  refine ⟨trivial,finished (z := z.1.2) ready.lib ready.size hi lit active jump read bits lift P,?_⟩
  have d : z.2 ≤ C*(10*Time.width n+1)*(X.size+1) := by
    refine pay.trans ?_
    rw [Nat.mul_right_comm C]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ ready.size.depth))
  have a : (measure.run (call,z.1.2)).2 ≤ c*(depth n+1)^e*(X.size+1) :=
    (time (call,z.1.2)).trans (Nat.mul_le_mul_right _ (b (call,z.1.2)))
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

end GMP.Panels.Thick.Navigation
