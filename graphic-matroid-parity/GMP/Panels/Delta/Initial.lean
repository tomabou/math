import GMP.Panels.Delta.Submit
import GMP.Panels.Schedule.Registration

/-!
# Paid initialization of the edit writer

A second, independently owned word index is built from the preserved
archive. The metadata and physical positions are copied cell by cell.
The writer retains the two terminal ledgers, a reusable mark array, and
a buffer for the inputs of the current day.
-/

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open GMP.Reduction.ArrayCode

variable {W : Type}

abbrev Pool (W : Type) := Shelf.Office W × W
abbrev Copy (W : Type) := Pool W × Array Shell.Meta × Frozen.Grid

def chart (z : Shelf.Office W) : Frozen.Archive := z.2.1.2.2.2

def additional (prep : Shelf.ReadWords W) (z : Shelf.Office W) : Run (Pool W) :=
  let v := prep.run (chart z)
  let f := z.2.1.2
  (((z.1,(z.2.1.1,(f.1,f.2.1,v.1.1)),z.2.2),v.1.2),v.2)

theorem additional_checked (prep : Shelf.ReadWords W) : Checked Bit (additional prep) := by
  let X := Shelf.Prepared W × GMP.Input × (Kernel.Params × Bool) × Array Bool × Tour.History.Data
  have first : Move Bit (fun z : Shelf.Office W =>
      ((z.1,z.2.1.1,z.2.1.2.1,z.2.1.2.2.1,z.2.2),z.2.1.2.2.2)) := by
    certify_cost
  have last : Move Bit (fun v : X × Frozen.Archive × W =>
      ((v.1.1,(v.1.2.1,(v.1.2.2.1,v.1.2.2.2.1,v.2.1)),v.1.2.2.2.2),v.2.2)) := by
    unfold X
    certify_cost
  exact Checked.output (.input first (.frame prep.checked)) last

def copies (z : Pool W) : Run (Copy W) :=
  Reduction.ArrayCode.keep z (Kernel.two
    (fun v => Kernel.duplicate Shell.Meta.blank (Shelf.ledger v.1.1))
    (fun v => Kernel.duplicate Shell.Position.blank (chart v.1).positions) z)

theorem copies_checked : Checked Bit (copies (W := W)) := by
  have l : View Bit (fun z : Pool W => Shelf.ledger z.1.1) := by
    unfold Shelf.ledger
    certify_cost
  have r : View Bit (fun z : Pool W => (chart z.1).positions) := by
    unfold chart
    certify_cost
  exact Kernel.two_checked (Kernel.duplicate_checked _ l (by certify_cost))
    (Kernel.duplicate_checked _ r Shell.Position.scalar)

theorem copies_spec (z : Pool W) :
    (copies z).1 = (z,Shelf.ledger z.1.1,(chart z.1).positions) ∧
    (copies z).2 ≤ 12+8*((Shelf.ledger z.1.1).size+(chart z.1).positions.size) := by
  obtain ⟨l,cl⟩ := Kernel.duplicate_spec Shell.Meta.blank (Shelf.ledger z.1.1)
  obtain ⟨r,cr⟩ := Kernel.duplicate_spec Shell.Position.blank (chart z.1).positions
  simp only [copies,Reduction.ArrayCode.keep,Kernel.two,Cost.bind,ret,l,r]
  exact ⟨trivial,by omega⟩

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


variable {W : Type}

abbrev Shape := (Bool × ℕ) × ℕ × ℕ
abbrev Fresh := (Ledger × Ledger) × Array Bool × Stack.Buffer

def sizes (z : Copy W) : Run Shape :=
  Cost.bind (Cost.size z.2.2) fun n =>
  Cost.bind (Cost.add (chart z.1.1).round 1) fun h =>
    ret ((z.1.1.2.1.2.1.2,h),n,z.1.1.1.2.1.1.1.2)

theorem sizes_expr : Expr Bit (sizes (W := W)) := by
  unfold sizes chart
  certify_cost

def fresh (z : Copy W × Shape) : Run Fresh :=
  let record := fun v : Copy W × Shape => Cost.alloc v.2.2.1 vacant
  Kernel.two (Kernel.two record record)
    (Kernel.two (fun v => Cost.alloc v.2.2.2 false) (fun _ => Cost.alloc 0 (0,0))) z

theorem fresh_checked : Checked Bit (fun z : Copy W × Shape =>
    Reduction.ArrayCode.keep z (fresh z)) := by
  have book : Checked Bit (fun z : Copy W × Shape => Cost.extend z z.2.2.1 vacant) :=
    .extend (by certify_cost) (.fst (.snd (.snd .arg))) (.lit (by certify_cost) vacant)
  have marks : Checked Bit (fun z : Copy W × Shape => Cost.extend z z.2.2.2 false) :=
    .extend .bit (.snd (.snd (.snd .arg))) (.lit .bit false)
  have buf : Checked Bit (fun z : Copy W × Shape => Cost.extend z 0 (0,0)) :=
    .extend (.pair .index .index) (.lit .index 0) (.lit (.pair .index .index) (0,0))
  let R := fun z : Copy W × Shape => Cost.alloc z.2.2.1 vacant
  let M := fun z : Copy W × Shape => Cost.alloc z.2.2.2 false
  let A := fun _ : Copy W × Shape => Cost.alloc 0 (0,0)
  exact Kernel.two_checked (Kernel.two_checked (f := R) (g := R) book book)
    (Kernel.two_checked (f := M) (g := A) marks buf)

def assign (z : (Copy W × Shape) × Fresh) : Shelf.Office W × Room W :=
  let d := z.1.1
  let v := z.2
  (d.1.1,((z.1.2.1,(d.2.1,d.2.2,v.1),d.1.2),v.2.1),v.2.2)

theorem assign_move : Move Bit (assign (W := W)) := by unfold assign; certify_cost

def reserve (z : Copy W) : Run (Shelf.Office W × Room W) :=
  Cost.bind (sizes z) fun d =>
  let v := fresh (z,d)
  (assign ((z,d),v.1),v.2)

theorem reserve_checked : Checked Bit (reserve (W := W)) :=
  Checked.bind sizes_expr (.output fresh_checked assign_move)

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


variable {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W}
  {w : W} {lib : Trail.Library} {v : Tour.History.Data} {V : Shelf.FixedStore}
  {cmd : Kernel.Params}

def opening (h : FrozenChart G s t k a) (lib : Trail.Library) (w : W)
    (v : Tour.History.Data) (V : Shelf.FixedStore) (cmd : Kernel.Params) (ε : Bool) :
    Shelf.Office W :=
  (Shelf.static h lib w v V,Shelf.resident h cmd ε v)

def base (h : FrozenChart G s t k a) (ε : Bool) (u : W) : Room W :=
  start h ε h.blankLedger h.blankLedger u (Array.replicate m false) #[]

theorem sizes_opening (h : FrozenChart G s t k a) (w' : W) :
    sizes ((opening h lib w v V cmd ε,w'),h.pack.1.1,a.positions) =
      (((ε,k+1),Tree.capacity n m,m),4) := by
  simp only [sizes,opening,Shelf.static,Shelf.source,chart,Shelf.resident,feed,
    Cost.bind,Cost.size,Cost.add,ret,h.positions.size,h.round]

theorem reserve_opening (h : FrozenChart G s t k a) (w' : W) :
    let x := opening h lib w v V cmd ε
    reserve ((x,w'),h.pack.1.1,a.positions) =
      ((x,base h ε w'),15+6*Tree.capacity n m+3*m) := by
  simp only [reserve,sizes_opening,fresh,Kernel.two,Cost.bind,Cost.alloc,ret,assign,base,start,
    home,blankLedger,h.raw_size,Prod.mk.injEq,true_and]
  exact ⟨rfl,by omega⟩

def initial (prep : Shelf.ReadWords W) : Outer.Code (Shelf.Office W) (Shelf.Office W × Room W) :=
  ⟨fun x => Cost.bind (additional prep x) fun z => Cost.bind (copies z) reserve,
    .pipe (additional_checked prep) (.pipe copies_checked reserve_checked)⟩

def initRate (c : ℕ) := 242*c+800

theorem startup_cost (sh : Budget.Shape n m k) (c : ℕ) :
    Shelf.capacityCharge c n m + (12+8*(Shell.Meta.numRows n m+Tree.capacity n m) +
      (15+6*Tree.capacity n m+3*m)+1)+1 ≤ initRate c*(m*Time.width n) := by
  have cost := sh.prepare c
  rw [add_comm 1,add_comm 1] at cost
  have major := sh.bound
  have paid := sh.charged
  have pos := sh.pairs
  unfold Shell.Meta.numRows Shell.Meta.numRecords at major ⊢
  unfold Shelf.capacityCharge
  rw [initRate,add_mul]
  omega

end GMP.Panels.Delta

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


variable {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W}

theorem initial_spec (read : Shelf.WordLaw prep ask c) (sh : Budget.Shape n m k)
    (h : FrozenChart G s t k a) (named : Routes.Named a.paths t)
    (lib : Trail.Library) (w : W) (v : Tour.History.Data) (V : Shelf.FixedStore)
    (cmd : Kernel.Params) (ε : Bool) :
    let x := (Shelf.static h lib w v V,Shelf.resident h cmd ε v)
    let q := (initial prep).run x
    q.1.1 = x ∧ State h.emptyBag ε ask c q.1.2 ∧ q.2 ≤ initRate c*(m*Time.width n) := by
  let x := opening h lib w v V cmd ε
  obtain ⟨u,eq,cost,kn⟩ := read h named
  have wEq : additional prep x = ((x,u),(prep.run a).2) := by
    have archive : chart x = a := rfl
    simp only [additional,archive,eq]
    rfl
  obtain ⟨copiesEq,fee⟩ := copies_spec (x,u)
  change (copies (x,u)).1 = ((x,u),h.pack.1.1,a.positions) at copiesEq
  change (copies (x,u)).2 ≤ 12+8*(h.pack.1.1.size + a.positions.size) at fee
  rw [h.row_count,h.positions.size] at fee
  change ((initial prep).run x).1.1 = x ∧ State _ ε ask c ((initial prep).run x).1.2 ∧
    ((initial prep).run x).2 ≤ _
  have openEq := reserve_opening (lib := lib) (w := w) (v := v) (V := V) (cmd := cmd) (ε := ε) h u
  change reserve ((x,u),h.pack.1.1,a.positions) = ((x,_),_) at openEq
  simp only [initial,Cost.bind,wEq,copiesEq,openEq]
  have bound := startup_cost sh c
  exact ⟨trivial,⟨⟨_,_,u,_,rfl,sh,kn,h.empty_ledger ε,h.empty_ledger ε,clear_marks _⟩,rfl⟩,
    by omega⟩

end GMP.Panels.Delta
