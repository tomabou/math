import GMP.Panels.Thick.Rapid

/-!
# A common, logarithmic-time-per-input-item ancestry index

This is the static index used in both regimes. The more expensive
ancestor searches occur only while preparing the occupied shells.
All junction queries in the resulting service use range maxima.
-/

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


def stampDay (z : Trail.Source) (r : Maxima.Table) (N : ℕ) (a : Twin) : Pair :=
  prepareDay ((z,a),rapid z.2.2 r N a.1 a.2.1)

def calendar (n m : ℕ) (z : Trail.Source) (r : Maxima.Table) :=
  batch z.2.2.1.size (fun i => stampDay z r (span n m) (twin n m i)) (records n m)

def oracle (h : FrozenChart G s t k a) := ranges (span n m) (depth n) h.charts

attribute [local irreducible] Maxima.get rapid

theorem stamped (sh : Budget.Shape n m k) (hi : h.family.keep k i) {v : Twin}
    (src : Names v x y) (direct : h.direct i x y) :
    stampDay (Trail.source h) (oracle h) (span n m) v = (h.CutId i,h.day i) := by
  have eq := rapid_value sh (show h.Junction i x y i from ⟨hi,Subset.rfl,direct⟩)
  have yes := (contains_iff hi x).mpr direct.1
  have other := (contains_iff hi y).mpr direct.2.1
  obtain ⟨l,r⟩ := src.numbers
  simp only [stampDay,prepareDay,oracle,l,r,show (Trail.source h).2.2 = h.charts from rfl,
    eq,yes,other,Bool.and_self,ite_true,age_at,src.dated hi direct]

theorem all_dates (sh : Budget.Shape n m k) (hi : h.family.keep k i) {v : Twin}
    (src : Names v x y)
    (hit : (stampDay (Trail.source h) (oracle h) (span n m) v).1 = h.CutId i) :
    (stampDay (Trail.source h) (oracle h) (span n m) v).2 = h.day i := by
  obtain ⟨l,r⟩ := src.numbers
  simp only [stampDay,prepareDay,oracle,l,r,show (Trail.source h).2.2 = h.charts from rfl] at hit
  split at hit
  next both =>
    dsimp only at hit
    rw [hit] at both
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp both
    obtain ⟨j,meet⟩ := h.junction_exists hi ((contains_iff hi _).mp a) ((contains_iff hi _).mp b)
    obtain rfl := h.frame.date.cid_inj hi meet.keep (hit.symm.trans (rapid_value sh meet))
    rw [stamped sh hi src meet.meet]
  exact ((cid_pos h.family k i).ne hit).elim

theorem calendar_ok (sh : Budget.Shape n m k) :
    Dated h (calendar n m (Trail.source h) (oracle h)) := by
  rintro i hi ⟨p,lt,x,y,src,direct⟩
  have room : h.CutId i < (Trail.source h).2.2.1.size := by
    change h.CutId i < h.charts.1.size
    rw [h.table_size]; exact h.cut_lt hi
  unfold calendar
  refine batch_eq room ?_ ⟨p,lt,congrArg Prod.fst (stamped sh hi src direct)⟩
  intro q hq
  obtain ⟨x',y',source⟩ := names_exist hq
  exact all_dates sh hi source

end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


variable {z : X → Trail.Source} {r : X → Maxima.Table}

def closesCode (w : X → ℕ) (size : View Bit n) (data : View Bit c) :
    Linear w (fun x => (c x).1.size) (fun x => atEnd (n x) (c x)) := by
  let arg : View Bit (fun x : X × ℕ => (c x.1,n x.1,x.2)) :=
    .pair (.comp (.fst .arg) data) (.pair (.comp (.fst .arg) size) (.snd .arg))
  exact batchCode (row := fun x i => event (n x) (c x) i)
    (.fixed w (.pure .index size)) (.fixed _ (.length (.fst data)))
    (.fixed _ (.focus arg eventCode))

def speedCode (w : X → ℕ) (height : View Bit H) (size : View Bit n) (data : View Bit c) :
    Linear w (fun x => (c x).1.size + Maxima.size (n x) (H x))
      (fun x => ranges (n x) (H x) (c x)) := by
  let a := closesCode w size data
  let b := Maxima.tableCode (fun s : X × Sparse => w s.1)
    (.comp (.fst .arg) size) ((Code.fixed w (.pure .index height)).left Sparse)
    (a := Prod.snd) (.snd .arg)
  exact (a.expand (n := fun x => (c x).1.size + Maxima.size (n x) (H x))
    (fun _ => Nat.le_add_right _ _)).pass (b.expand (fun _ => Nat.le_add_left _ _))

def liftCode (w : X → ℕ) (height : View Bit H) (data : View Bit c) :
    Linear w (fun x => H x * (c x).1.size) (fun x => Lift.plan (H x) (c x)) := by
  let cap := (Code.fixed w (.pure .index height)).mul (.fixed w (.length (.fst data)))
  let call : View Bit (fun z : (X × ℕ) × Sparse => ((c z.1.1,z.1.2),z.2)) :=
    .pair (.pair (.comp (.fst (.fst .arg)) data) (.snd (.fst .arg))) (.snd .arg)
  let act : Edit (fun z : X × ℕ => w z.1)
      (fun z => Lift.assign (Lift.parent (c z.1.1)) (c z.1.1).1.size z.1.2 z.2) :=
    .write (.fixed _ (Formula.focus call Lift.issueFormula))
  exact Linear.build (Linear.reserve cap) cap act

def fastCalendar (w : X → ℕ) (N : View Bit n) (M : View Bit m)
    (src : View Bit z) (data : View Bit r) :
    Linear w (fun x => records (n x) (m x))
      (fun x => calendar (n x) (m x) (z x) (r x)) := by
  let inputs := (Code.fixed w (.pure .index N)).both (.fixed _ (.pure .index M))
  let count := inputs.map (g := fun z => records z.1 z.2) (by unfold records; fixed_formula)
  let cap := Code.fixed w (Formula.length (.fst (.snd (.snd src))))
  let size := inputs.map (g := fun x => span x.1 x.2) (by unfold span Tree.capacity; fixed_formula)
  let row := (inputs.left ℕ).after
    (g := fun s : (X × ℕ) × ℕ × ℕ => twin s.2.1 s.2.2 s.1.2) (by unfold twin; fixed_formula)
  let together : View Bit (fun a : (X × ℕ) × ℕ × Twin =>
      (((z a.1.1).2.2,r a.1.1),a.2.1,a.2.2.1,a.2.2.2.1)) :=
    .pair (.pair (.snd (.snd (.comp (.fst (.fst .arg)) src))) (.comp (.fst (.fst .arg)) data))
      (.pair (.fst (.snd .arg)) (.pair (.fst (.snd (.snd .arg))) (.fst (.snd (.snd (.snd .arg))))))
  let jq := ((size.left ℕ).both row).after (Formula.focus together rapidCode)
  let proj : View Bit (fun s : (X × ℕ) × Twin × ℕ => ((z s.1.1,s.2.1),s.2.2)) :=
    .pair (.pair (.comp (.fst (.fst .arg)) src) (.fst (.snd .arg))) (.snd (.snd .arg))
  exact batchCode cap count (row := fun x i =>
    stampDay (z x) (r x) (span (n x) (m x)) (twin (n x) (m x) i))
      ((row.both jq).after (Formula.focus proj prepareFormula))

end GMP.Panels.Thick.Navigation

namespace GMP.Panels.Thick.Navigation

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}


variable {z : X → Trail.Source} {r : X → Maxima.Table}

abbrev Atlas := Header × Sparse × Maxima.Table × Sparse

def room (z : Trail.Source) (n m H N : ℕ) :=
  H * z.2.2.1.size + (z.2.2.1.size + Maxima.size N H + records n m)

def assemble (z : Trail.Source) (n m H N : ℕ) :=
  let t := ranges N H z.2.2
  (Lift.plan H z.2.2,t,calendar n m z t)

def assembleCode (w : X → ℕ) (a : View Bit n) (b : View Bit m) (src : View Bit z)
    (h : View Bit H) (N : View Bit u) :
    Linear w (fun x => room (z x) (n x) (m x) (H x) (u x))
      (fun x => assemble (z x) (n x) (m x) (H x) (u x)) := by
  let c := liftCode w h (.snd (.snd src))
  let d := speedCode w h N (.snd (.snd src))
  let t := fastCalendar (fun s : X × Maxima.Table => w s.1) (.comp (.fst .arg) a)
    (.comp (.fst .arg) b) (.comp (.fst .arg) src) (r := Prod.snd) (.snd .arg)
  let amount x := room (z x) (n x) (m x) (H x) (u x)
  let up := c.expand (n := amount) (fun _ => Nat.le_add_right _ _)
  let map := d.expand (n := amount)
    (fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  let endAt := t.expand (n := fun s => amount s.1)
    (fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  exact up.both (map.extend endAt)

variable {W : Type}

def chooseSize (z : Init W × ℕ) : Header :=
  (12*(z.2+1),span (order z.1) (pairs z.1))

def roundCode (W : Type) : Code (fun _ : Init W × ℕ => 0) chooseSize :=
  .fixed _ (by unfold chooseSize span Tree.capacity order pairs; fixed_formula)

def books (W : Type) :
    Linear (fun _ : (Init W × ℕ) × Header => 0)
      (fun x => room (words x.1.1) (order x.1.1) (pairs x.1.1) x.2.1 x.2.2)
      (fun x => assemble (words x.1.1) (order x.1.1) (pairs x.1.1) x.2.1 x.2.2) :=
  assembleCode (X := (Init W × ℕ) × Header) _ (n := fun x => order x.1.1) (m := fun x => pairs x.1.1)
    (z := fun x => words x.1.1) (H := fun x => x.2.1) (u := fun x => x.2.2)
    (by unfold order; certify_cost) (by unfold pairs; certify_cost)
    (by unfold words; certify_cost) (by certify_cost) (by certify_cost)

def shelves (W : Type) (x : Init W × ℕ) : Run Atlas :=
  Cost.bind ((roundCode W).run x) (fun q => GMP.Reduction.ArrayCode.keep q ((books W).run (x,q)))

def buildAtlas (W : Type) (x : Init W) : Run Atlas :=
  Fixed.pass (fun z => Outer.bits (order z)) (shelves W) x

theorem checkedAtlas (W : Type) :
    Checked Bit (fun x => GMP.Reduction.ArrayCode.keep x (buildAtlas W x)) := by
  have h : Checked Bit (fun x => GMP.Reduction.ArrayCode.keep x (shelves W x)) := by
    have e := Checked.pipe (roundCode W).checked
      (Checked.output (books W).checked (Move.comp .assoc .arg))
    simpa only [shelves,Cost.bind,GMP.Reduction.ArrayCode.keep] using e
  exact checkedPass (Outer.checkedBits (n := order) (by unfold order; certify_cost)) h

def startAtlas (W : Type) : Routine Bit (Init W) (Kit W Atlas) :=
  ⟨fun x => GMP.Reduction.ArrayCode.keep x.1 (buildAtlas W x),
    .output (checkedAtlas W) (.split .fst .arg)⟩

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


structure Built (h : FrozenChart G s t k a) (D : Navigation.Atlas) : Prop where
  init : D.1 = header n m
  jumps : Jumps h (depth n) D.2.1
  fast : D.2.2.1 = oracle h
  days : Dated h D.2.2.2

attribute [local irreducible] Maxima.get rapid assemble

theorem complete (sh : Budget.Shape n m k) :
    Built h (header n m,assemble (Trail.source h) n m (depth n) (span n m)) := by
  unfold assemble
  refine ⟨rfl,⟨Lift.standard (parent_bound h),?_⟩,rfl,calendar_ok sh⟩
  exact le_trans (by have := span_chart n m; omega) (Cap sh)

theorem Built.fast_eq {D : Navigation.Atlas} (s : Built h D) (sh : Budget.Shape n m k)
    (p : h.Junction i x y j) :
    rapid h.charts D.2.2.1 D.1.2 (num x) (num y) = h.CutId j := by
  rw [s.fast,s.init]
  exact rapid_value sh p

theorem atlas_value (base : Base h L P) (w : W) :
    ((startAtlas W).run (h.stems L a.rows P w,k)).1 =
      (h.stems L a.rows P w,header n m,
        assemble (Trail.source h) n m (depth n) (span n m)) := by
  let x : Init W := (h.stems L a.rows P w,k)
  change (_, (buildAtlas W x).1) = _
  rw [buildAtlas,GMP.Near.Fixed.pass,Cost.bind_val,(Outer.bits_spec _).1,
    shelves,Cost.bind_val,(roundCode W).value]
  change (_,_,((books W).run _).1) = _
  rw [(books W).value]
  change (_,header n m,assemble L.1 n m (depth n) (span n m)) = _
  rw [base.lib.source]

theorem room_le (base : Base h L P) :
    room (Trail.source h) n m (depth n) (span n m) + 1 ≤
      100000*(Time.width n+1)*m := by
  have dense := base.size.dense
  have pos := base.size.pairs
  unfold room Maxima.size
  change depth n * h.charts.1.size + (h.charts.1.size + _ + _) + 1 ≤ _
  rw [h.table_size]
  unfold span Tree.capacity records depth
  have a := Nat.mul_le_mul_right (Time.width n) dense
  have b := Nat.mul_le_mul_right (Time.width n) pos
  ring_nf at a b ⊢
  omega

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


theorem start_price (W : Type) : ∃ c, ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L P}, Base h L P → ∀ w : W,
    ((startAtlas W).run (h.stems L a.rows P w,k)).2 ≤ c * (Time.width n+1) * m := by
  obtain ⟨B,⟨c,d,b⟩,pay⟩ := (books W).time
  obtain ⟨A,e,f⟩ := (roundCode W).time
  refine ⟨c*100000+A+12,?_⟩
  intro n m k G s t a h L P base w
  let x : Init W := (h.stems L a.rows P w,k)
  let z := (x,Time.width n)
  let y := (z,chooseSize z)
  have bit := (Outer.bits_spec n).2
  have c₀ : B y ≤ c := by simpa using b y
  have c₁ : ((roundCode W).run z).2 ≤ A := by simpa using f z
  have atMost : room (words x) n m (depth n) (span n m) + 1 ≤
      100000*(Time.width n+1)*m := by
    change room L.1 _ _ _ _ + _ ≤ _
    rw [base.lib.source]
    exact room_le base
  have store : ((books W).run y).2 ≤ c * (100000*(Time.width n+1)*m) :=
    (pay y).trans (Nat.mul_le_mul c₀ atMost)
  change (buildAtlas W x).2 ≤ _
  rw [buildAtlas,GMP.Near.Fixed.pass,Cost.bind_cost,(Outer.bits_spec _).1,
    shelves,Cost.bind_cost,(roundCode W).value]
  change (Outer.bits n).2 + (((roundCode W).run z).2 + ((books W).run y).2 + 1) + 1 ≤ _
  have p := base.size.pairs
  have a := Nat.mul_le_mul_right A p
  have w := Nat.mul_le_mul_right (Time.width n) p
  ring_nf at store a w ⊢
  omega

end GMP.Panels.Thick.Navigation
