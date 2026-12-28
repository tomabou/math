import GMP.Panels.Delta.Process
import GMP.Panels.Delta.Parity
import GMP.Panels.Delta.Edits

/-!
# Composing all passes of a day

The two ledgers start in agreement. Advancing one suffices to identify
the final requested row for each touched group. The two indexed path
reads then refer to the previous and new terminal separately. Both
ledgers agree again before control returns to the next descriptor.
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


abbrev Cabinet (W : Type) := (Commit.Policy × Delta.Sheet × W) × Array Bool
abbrev Room (W : Type) := Cabinet W × Stack.Buffer

variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {buf : Stack.Buffer} {d : Array Bool}

def home (h : FrozenChart G s t k a) (ε : Bool) (U L : Ledger)
    (w : W) (d : Array Bool) : Cabinet W :=
  (((ε,k+1),(h.pack.1.1,a.positions,U,L),w),d)

def start (h : FrozenChart G s t k a) (ε : Bool) (U L : Ledger)
    (w : W) (d : Array Bool) (buf : Stack.Buffer) : Room W :=
  (home h ε U L w d,buf)

def file (z : Room W) : Run (Room W) :=
  let p := z.1.1.1
  let u := z.1.1.2.1
  let q := frame (scan mark)
    (((u.2.1,u.2.2.1),z.1.1.2.2,z.1.2),p.2,z.2,(p,u.1),u.2.2.2)
  let v := q.1
  ((((v.2.2.1.1,(v.2.2.1.2,v.1.1.1,v.1.1.2,v.2.2.2),v.1.2.1),v.1.2.2),v.2.1),q.2)

def transpose (z : Room W) : Room W :=
  let x := z.1.1.2.1
  (((z.1.1.1,(x.1,x.2.1,x.2.2.2,x.2.2.1),z.1.1.2.2),z.1.2),z.2)

theorem transpose_move : Move Bit (transpose (W := W)) := by
  unfold transpose
  certify_cost

theorem file_checked : Checked Bit (file (W := W)) := by
  let X := ((Frozen.Grid × Ledger) × W × Array Bool)
  have first : Move Bit (fun z : Room W =>
      let p := z.1.1.1
      let u := z.1.1.2.1
      (((u.2.1,u.2.2.1),z.1.1.2.2,z.1.2),p.2,z.2,(p,u.1),u.2.2.2)) := by certify_cost
  have last : Move Bit (fun v : X × Stack.Buffer × Table =>
      (((v.2.2.1.1,(v.2.2.1.2,v.1.1.1,v.1.1.2,v.2.2.2),v.1.2.1),v.1.2.2),v.2.1)) := by
    certify_cost
  exact Checked.output (.input first (.frame (scan_checked _ mark_checked))) last

theorem file_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (old : B.LedgerOK ε L) (ok : Holds buf Z (k+1))
    (U : Ledger) (w : W) (d : Array Bool) :
    let q := file (start h ε U L w d buf)
    ∃ V, (B.next Y).LedgerOK ε V ∧
      q.1 = start h ε U V w d buf ∧ q.2 ≤ 5+74*(k+2) := by
  obtain ⟨V,valid,eq,fee⟩ := update_ledger Y paired old ok
  refine ⟨V,valid,?_,fee⟩
  simp only [file,start,home,Cost.frame,eq]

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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {buf : Stack.Buffer} {d : Array Bool}

def recover (ask : Shelf.Get W) (b : Bool) (z : Room W) : Run (Room W × Labels) :=
  let q := frame (readAll ask b) ((z.1.1.1.1,z.1.2),(z.1.1.1.2,z.2),z.1.1.2)
  let v := q.1
  ((((((v.1.1,v.2.1.1.1),v.2.1.2),v.1.2),v.2.1.1.2),v.2.2),q.2)

theorem recover_checked (ask : Shelf.Get W) (b : Bool) :
    Checked Bit (recover ask b) := by
  have first : Move Bit (fun z : Room W =>
      ((z.1.1.1.1,z.1.2),(z.1.1.1.2,z.2),z.1.1.2)) := by certify_cost
  have last : Move Bit (fun v : (Bool × Array Bool) × Drafting W × Labels =>
      (((((v.1.1,v.2.1.1.1),v.2.1.2),v.1.2),v.2.1.1.2),v.2.2)) := by certify_cost
  exact Checked.output (.input first (.frame (readAll_checked ask b))) last

theorem recover_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (kn : Shelf.Knows h ask w₀ c) (old : B.LedgerOK ε U)
    (fresh : (B.next Y).LedgerOK ε L) (ok : Holds buf Z (k+1)) (b : Bool) (d : Array Bool) :
    let z := start h ε U L w₀ d buf
    let q := recover ask b z
    let T := labels (if b then B else B.next Y) L (sequenceOf Z (k+1))
    ∃ y, Decoder.Recorded T y ∧ q.1 = (z,y) ∧
      q.2 ≤ 7+(61+price c n m)*(T.card+2*(k+2)) := by
  obtain ⟨y,ry,eq,fee⟩ := readAll_spec Y paired kn old fresh ok b
  refine ⟨_,ry,?_,fee⟩
  unfold desk at eq
  simp only [recover,start,home,Cost.frame,eq]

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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {buf : Stack.Buffer} {d : Array Bool}

def readPair (ask : Shelf.Get W) (z : Room W) : Run (Room W × Labels × Labels) :=
  Cost.bind (recover ask true z) fun v =>
  let q := frame (recover ask false) (v.2,v.1)
  ((q.1.2.1,q.1.1,q.1.2.2),q.2)

theorem readPair_checked (ask : Shelf.Get W) : Checked Bit (readPair ask) := by
  have right : Move Bit (fun q : Labels × Room W × Labels => (q.2.1,q.1,q.2.2)) := by
    certify_cost
  exact Checked.pipe (recover_checked ask true) (.output
    (.input Move.swap (.frame (recover_checked ask false))) right)

theorem readPair_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (kn : Shelf.Knows h ask w₀ c) (old : B.LedgerOK ε U)
    (fresh : (B.next Y).LedgerOK ε L) (ok : Holds buf Z (k+1)) (d : Array Bool) :
    let z := start h ε U L w₀ d buf
    let q := readPair ask z
    ∃ x y, Decoder.Recorded (labels B L (sequenceOf Z (k+1))) x ∧
      Decoder.Recorded (labels (B.next Y) L (sequenceOf Z (k+1))) y ∧
      q.1 = (z,x,y) ∧
      q.2 ≤ 15+(61+price c n m)*(units ε B.days k + 4*(k+2)) := by
  obtain ⟨x,rx,l,cl⟩ := recover_spec Y paired kn old fresh ok true d
  obtain ⟨y,ry,r,cr⟩ := recover_spec Y paired kn old fresh ok false d
  refine ⟨x,y,rx,ry,?_⟩
  have charge := Nat.mul_le_mul_left (61+price c n m) (work_bound Y paired fresh)
  simp only [readPair,Cost.bind,frame,l,r]
  have both := Nat.add_le_add cl cr
  simp only [Bool.false_eq_true,ite_false,ite_true,Nat.mul_add,
    Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 4] at both charge ⊢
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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {buf : Stack.Buffer}
  {d : Array Bool} {x y : Labels}

/-- At the end of both reads, file the path in the other ledger too.
The ledgers can be interchanged because both now represent the same day. -/
def reconcile (z : Room W × Labels × Labels) : Run (Room W × Labels × Labels) :=
  let q := frame file (z.2,transpose z.1)
  ((q.1.2,q.1.1),q.2)

theorem reconcile_checked : Checked Bit (reconcile (W := W)) :=
  Checked.output (.input (.comp Move.swap (Move.split .arg transpose_move))
    (.frame file_checked)) Move.swap

def settle (z : Room W × Labels × Labels) : Run (Cabinet W × Array ℕ) :=
  Cost.bind (frame cancel ((z.1.1.1,z.1.2),z.2.1,z.2.2,z.1.1.2)) fun v =>
    frame output ((v.1.1,v.2.1),v.1.2,v.2.2)

theorem settle_checked : Checked Bit (settle (W := W)) := by
  have pre : Move Bit (fun z : Room W × Labels × Labels =>
      ((z.1.1.1,z.1.2),z.2.1,z.2.2,z.1.1.2)) := by certify_cost
  have post : Move Bit (fun v : ((Commit.Policy × Delta.Sheet × W) × Stack.Buffer) ×
      Array Bool × Labels => ((v.1.1,v.2.1),v.1.2,v.2.2)) := by certify_cost
  exact Checked.pipe (.input pre (.frame cancel_checked)) (.input post (.frame output_checked))

theorem settle_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (fresh : (B.next Y).LedgerOK ε L) (ok : Holds buf Z (k+1))
    (clean : Marks (∅ : UMP.Selection m) d)
    (rx : Decoder.Recorded (labels B L (sequenceOf Z (k+1))) x)
    (ry : Decoder.Recorded (labels (B.next Y) L (sequenceOf Z (k+1))) y)
    (P R : Ledger) (w : W) :
    let q := settle (start h ε P R w d buf,x,y)
    ∃ e, Marks (∅ : UMP.Selection m) e ∧ q.1.1 = home h ε P R w e ∧
      Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt q.1.2 ∧
      q.1.2.size ≤ 4*units ε B.days k ∧ q.2 ≤ 85+72*units ε B.days k := by
  obtain ⟨e,z,clear,record,eq,fee⟩ := cancel_spec clean rx ry
  have le := work_bound Y paired fresh
  have small := (size_recorded record).trans_le ((smaller _ _).trans le)
  rw [difference Y paired fresh] at record
  obtain ⟨edits,len,cost⟩ := output_spec Y ok record
  have pos : 0 < units ε B.days k := by unfold units; positivity
  refine ⟨e,clear,?_⟩
  simp only [settle,start,home,Cost.bind,frame,eq]
  exact ⟨trivial,edits,by omega,by omega⟩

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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {buf : Stack.Buffer}
  {d : Array Bool} {x y : Labels}

/-- All tables in this predicate are owned by the writer. The permanent
vertex and edge records are immutable, and the reusable mark array is
clear at every boundary between days. -/
def Maintained (B : h.Bag) (ε : Bool) (ask : Shelf.Get W) (c : ℕ) (p : Cabinet W) :=
  ∃ U L w d, p = home h ε U L w d ∧ Budget.Shape n m k ∧ Shelf.Knows h ask w c ∧
    B.LedgerOK ε U ∧ B.LedgerOK ε L ∧ Marks (∅ : UMP.Selection m) d

def finish (ask : Shelf.Get W) (z : Room W) : Run (Cabinet W × Array ℕ) :=
  Cost.bind (file z) fun v =>
  Cost.bind (readPair ask v) fun u =>
  Cost.bind (reconcile u) settle

theorem finish_checked (ask : Shelf.Get W) : Checked Bit (finish ask) :=
  Checked.pipe file_checked (.pipe (readPair_checked ask) (.pipe reconcile_checked settle_checked))

def fee (c : ℕ) := 2000+100*c

theorem fee_bound (sh : Budget.Shape n m k) (c : ℕ) (ε : Bool) (days : ℕ) :
    let z := units ε days k
    200 + 150*(k+2) + (61+price c n m)*(z + 4*(k+2)) + 72*z ≤
      fee c * z * Time.width n := by
  let z := units ε days k
  have lt : 2*k+1 ≤ z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have large : z ≤ z * Time.width n := Nat.le_mul_of_pos_right _ (Time.width_pos sh.vertices)
  have base : Time.width (Tree.capacity n m)+1 ≤ 11*Time.width n := by
    have := sh.depth
    have := Time.width_pos sh.vertices
    omega
  have term : price c n m * (z+4*(k+2)) ≤ 99*c*z*Time.width n := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left c base)
      (show z+4*(k+2) ≤ 9*z by omega)).trans
    exact le_of_eq (by ring)
  dsimp only [fee]
  change 200 + 150*(k+2) + (61+price c n m)*(z + 4*(k+2)) + 72*z ≤
    (2000+100*c)*z*Time.width n
  rw [add_mul 61,add_mul 2000,add_mul]
  have norm : 99*c*z*Time.width n = 99*(c*z*Time.width n) := by ring
  have norm' : 100*c*z*Time.width n = 100*(c*z*Time.width n) := by ring
  have norm'' : 2000*z*Time.width n = 2000*(z*Time.width n) := by ring
  rw [norm] at term
  rw [norm',norm'']
  omega

theorem reconcile_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (old : B.LedgerOK ε U) (ok : Holds buf Z (k+1))
    (L : Ledger) (w : W) (d : Array Bool) (x y : Labels) :
    let q := reconcile (start h ε U L w d buf,x,y)
    ∃ V, (B.next Y).LedgerOK ε V ∧
      q.1 = (start h ε L V w d buf,x,y) ∧ q.2 ≤ 5+74*(k+2) := by
  obtain ⟨V,valid,eq,fee⟩ := file_spec Y paired old ok L w d
  exact ⟨V,valid,Prod.ext eq rfl,fee⟩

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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {buf : Stack.Buffer}
  {d : Array Bool} {x y : Labels} {p₀ : Cabinet W}

theorem finish_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (maintained : Maintained B ε ask c p₀) (ok : Holds buf Z (k+1)) :
    let q := finish ask (p₀,buf)
    Maintained (B.next Y) ε ask c q.1.1 ∧
      Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt q.1.2 ∧
      q.1.2.size ≤ 4*units ε B.days k ∧
      q.2+50 ≤ fee c*units ε B.days k*Time.width n := by
  obtain ⟨U,L,w,d,rfl,sh,kn,old,u,clean⟩ := maintained
  obtain ⟨P,v,out,c₁⟩ := file_spec Y paired u ok U w d
  obtain ⟨x,y,rx,ry,ids,c₂⟩ := readPair_spec Y paired kn old v ok d
  obtain ⟨R,t,both,c₃⟩ := reconcile_spec Y paired old ok P w d x y
  obtain ⟨e,clear,eq,list,small,c₄⟩ := settle_spec Y paired v ok clean rx ry P R w
  have bound := fee_bound sh c ε B.days
  rw [show (home h ε U L w d,buf) = start h ε U L w d buf from rfl]
  simp only [finish,Cost.bind,out,ids,both]
  exact ⟨⟨P,R,w,e,eq,sh,kn,v,t,clear⟩,list,small,by omega⟩

end GMP.Panels.Delta
