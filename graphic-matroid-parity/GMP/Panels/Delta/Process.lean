import GMP.Panels.Delta.Support
import GMP.Panels.Delta.Reader
import GMP.Panels.Delta.Append

/-!
# Scanning an owned array of descriptors

The two row passes below recover the old and new contributions
separately. The price is linear in the number of slots plus the
actual number of emitted labels, with the word index price per label.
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


open Stack

variable {X : Type} (f : X × ℕ → Run X)

def tick (z : ℕ × Buffer × X) : Run (Buffer × X) :=
  Cost.bind (arrival (z.2.1,z.1)) fun r => frame f (z.2.1,z.2.2,r)

def scan (z : ℕ × Buffer × X) : Run (Buffer × X) :=
  Cost.bind (Cost.add z.1 1) fun n =>
  Cost.bind (Cost.mul 2 n) fun count =>
  bounded (tick f) (count,z.2)

theorem tick_checked (ok : Checked Bit f) : Checked Bit (tick f) := by
  certify_cost [arrival_expr,Checked.frame (W := Buffer) ok]

theorem scan_checked (ok : Checked Bit f) : Checked Bit (scan f) := by
  certify_cost [bounded_checked (tick_checked f ok)]

/-- This list of slots occurs only in the proof. The program fetches
both positions of every level from the descriptor buffer in order. -/
def walk (xs : List (Fin n)) (x : X) : Run X :=
  match xs with
  | [] => (x,1)
  | r::ys =>
    let z := f (x,r.val)
    let t := walk ys z.1
    (t.1,z.2+11+t.2)

theorem walk_eq {a : Buffer} {xs : List (Fin n)} (q : Queued a i xs) (x : X) :
    let out := walk f xs x
    loopFrom (fun i s => tick f (i,s)) xs.length i (a,x) = ((a,out.1),out.2) := by
  induction xs generalizing x i with
  | nil => rfl
  | cons r xs ih =>
    have call : tick f (i,a,x) = ((a,(f (x,r.val)).1),8+(f (x,r.val)).2+1) := by
      simp only [tick,Cost.bind,q.head,frame]
    simp only [walk,List.length_cons,loopFrom,call,ih q.tail,Prod.mk.injEq,true_and]
    omega

theorem scan_spec {a : Buffer} {p : Positions (Fin n)} (v : Holds a p k) (x : X) :
    let out := walk f (sequenceOf p k) x
    scan f (k,a,x) = ((a,out.1),out.2+4) := by
  have eq := walk_eq f v.queued x
  rw [show (sequenceOf p k).length = 2*(k+1) by simp [sequenceOf]] at eq
  simp only [scan,bounded,Cost.loop,Cost.bind,Cost.add,Cost.mul,eq,Prod.mk.injEq,true_and]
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


open Stack

abbrev Table := (Commit.Policy × Array Shell.Meta) × Ledger

def mark (z : Table × ℕ) : Run Table :=
  Cost.bind (Cost.read z.1.1.2 z.2 Shell.Meta.blank) fun b =>
  let q := frame stamp (z.1.1,z.1.2,z.1.1.1,b,z.2)
  ((q.1.1,q.1.2.1),q.2)

theorem mark_checked : Checked Bit mark := by
  have left : Expr Bit (fun z : Table × ℕ =>
      Cost.read z.1.1.2 z.2 Shell.Meta.blank) := by certify_cost
  have mv : Move Bit (fun z : (Table × ℕ) × Shell.Meta =>
      (z.1.1.1,z.1.1.2,z.1.1.1.1,z.2,z.1.2)) := by certify_cost
  exact Checked.bind left (.output (.input mv (.frame stamp_checked)) (Move.split .arg .fst))

theorem mark_eq (b : Book) (p : Commit.Policy) (L : Ledger) (r : Fin n) :
    mark (((p,b.1.1),L),r.val) =
      (((p,b.1.1),record L p (b.info r.val) r.val),stampCost L (b.info r.val)+2) := by
  have reading : Cost.read b.1.1 r.val Shell.Meta.blank = (b.info r.val,1) := rfl
  simp only [mark,Cost.bind,reading,frame,stamp_eq,Prod.mk.injEq,true_and]
  omega

theorem mark_walk (b : Book) (p : Commit.Policy) (xs : List (Fin n)) (L : Ledger) :
    let q := walk mark xs ((p,b.1.1),L)
    q.1 = ((p,b.1.1),logs b p L xs) ∧ q.2 ≤ 1+37*xs.length := by
  induction xs generalizing L with
  | nil => exact ⟨rfl,le_refl _⟩
  | cons r xs ih =>
    obtain ⟨eq,fee⟩ := ih (record L p (b.info r.val) r.val)
    have bill := stampCost_le L (b.info r.val)
    simp only [walk,mark_eq b p L r,eq,logs,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem update_ledger (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (old : B.LedgerOK ε L) {buf : Buffer} (ok : Holds buf Z (k+1)) :
    let q := scan mark (k+1,buf,((ε,k+1),h.pack.1.1),L)
    ∃ V, (B.next Y).LedgerOK ε V ∧
      q.1 = (buf,((ε,k+1),h.pack.1.1),V) ∧ q.2 ≤ 5+74*(k+2) := by
  let p := (ε,k+1)
  have first := mark_walk (h.book #[]) p (sequenceOf Z (k+1)) L
  obtain ⟨eq,fee⟩ := first
  rw [show (sequenceOf Z (k+1)).length = 2*(k+2) by simp [sequenceOf]] at fee
  refine ⟨_,B.ledger_next Y paired old #[],?_⟩
  rw [scan_spec mark ok]
  exact ⟨congrArg (Prod.mk buf) eq,by
    change (walk mark (sequenceOf Z (k+1)) ((p,(h.book #[]).1.1),L)).2+4 ≤ _
    omega⟩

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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {b : Bool}

abbrev Bundle (W : Type) := Setup W × Labels

def grow (ask : Shelf.Get W) (z : Bundle W × ℕ) : Run (Bundle W) :=
  Cost.bind (frame (decode ask) (z.1.2,z.1.1,z.2)) fun v =>
    frame join (v.2.1,v.2.2,v.1)

theorem grow_checked (ask : Shelf.Get W) : Checked Bit (grow ask) := by
  have head : Move Bit (fun z : Bundle W × ℕ => (z.1.2,z.1.1,z.2)) := by certify_cost
  have tail : Move Bit (fun v : Labels × Bundle W => (v.2.1,v.2.2,v.1)) := by certify_cost
  exact Checked.pipe (.input head (.frame (decode_checked ask))) (.input tail (.frame join_checked))

theorem grow_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (mem : r ∈ sequenceOf Z (k+1)) (kn : Shelf.Knows h ask w₀ c)
    (old : B.LedgerOK ε U) (fresh : (B.next Y).LedgerOK ε L) (b : Bool) (x : Labels) :
    let v := config h U L b w₀
    let q := grow ask ((v,x),r.val)
    let T := labels (if b then B else B.next Y) L [r]
    ∃ y, Decoder.Recorded T y ∧ q.1 = (v,x++y) ∧
      q.2 ≤ (50+price c n m)*(T.card+1) := by
  obtain ⟨eq,ok,bill⟩ := decode_spec Y paired mem kn old fresh b
  obtain ⟨out,fee⟩ := join_spec x (decode ask (config h U L b w₀,r.val)).1.2
  rw [size_recorded ok] at fee
  refine ⟨_,ok,?_⟩
  simp only [grow,Cost.bind,frame,eq,out]
  rw [add_mul,Nat.mul_add 50]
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


open Stack

variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {b : Bool}

theorem grow_walk (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (sub : xs ⊆ sequenceOf Z (k+1)) (unique : xs.Nodup)
    (kn : Shelf.Knows h ask w₀ c) (old : B.LedgerOK ε U)
    (fresh : (B.next Y).LedgerOK ε L) (b : Bool) (x : Labels) :
    let v := config h U L b w₀
    let q := walk (grow ask) xs (v,x)
    let T := labels (if b then B else B.next Y) L xs
    ∃ y, Decoder.Recorded T y ∧ q.1 = (v,x++y) ∧
      q.2 ≤ 1+(61+price c n m)*(T.card+xs.length) := by
  induction xs generalizing x with
  | nil =>
    simp only [labels_nil,card_empty,List.length_nil,add_zero,mul_zero,walk]
    exact ⟨#[],nil_recorded,by simp⟩
  | cons r xs ih =>
    have next : xs ⊆ sequenceOf Z (k+1) := fun _ e => sub (List.mem_cons_of_mem _ e)
    obtain ⟨y,record,eq,cost⟩ := grow_spec Y paired (sub List.mem_cons_self) kn old fresh b x
    obtain ⟨z,ok,res,fee⟩ := ih next unique.of_cons (x++y)
    let T := if b then B else B.next Y
    have disj := labels_disjoint Y (List.nodup_cons.mp unique).1 sub T L
    simp only [walk,eq,res,List.length_cons]
    rw [labels_cons,card_union_of_disjoint disj]
    refine ⟨_,union_recorded record ok disj,by simp [Array.append_assoc],?_⟩
    dsimp only [T]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at cost fee ⊢
    omega

abbrev Drafting (W : Type) := (ℕ × Buffer) × Delta.Sheet × W

def readAll (ask : Shelf.Get W) (b : Bool) (z : Drafting W) : Run (Drafting W × Labels) :=
  Cost.bind (Cost.extend z 0 0) fun v =>
  let q := frame (scan (grow ask)) (v.1.1.1,v.1.1.1,v.1.1.2,((v.1.2.1,b),v.1.2.2),v.2)
  ((((q.1.1,q.1.2.1),q.1.2.2.1.1.1,q.1.2.2.1.2),q.1.2.2.2),q.2)

theorem readAll_checked (ask : Shelf.Get W) (b : Bool) : Checked Bit (readAll ask b) := by
  have left : Move Bit (fun v : Drafting W × Labels =>
      (v.1.1.1,v.1.1.1,v.1.1.2,((v.1.2.1,b),v.1.2.2),v.2)) := by certify_cost
  have right : Move Bit (fun q : ℕ × Buffer × Bundle W =>
      (((q.1,q.2.1),q.2.2.1.1.1,q.2.2.1.2),q.2.2.2)) := by certify_cost
  exact Checked.pipe (.extend .index (.lit .index 0) (.lit .index 0))
    (.output (.input left (.frame (scan_checked _ (grow_checked ask)))) right)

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


open Stack

variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {b : Bool} {buf : Buffer}

def desk (h : FrozenChart G s t k a) (U L : Ledger) (w₀ : W) (buf : Buffer) : Drafting W :=
  ((k+1,buf),(h.pack.1.1,a.positions,U,L),w₀)

theorem readAll_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (kn : Shelf.Knows h ask w₀ c) (old : B.LedgerOK ε U)
    (fresh : (B.next Y).LedgerOK ε L) (ok : Holds buf Z (k+1)) (b : Bool) :
    let v := desk h U L w₀ buf
    let q := readAll ask b v
    let T := labels (if b then B else B.next Y) L (sequenceOf Z (k+1))
    ∃ y, Decoder.Recorded T y ∧ q.1 = (v,y) ∧
      q.2 ≤ 7+(61+price c n m)*(T.card+2*(k+2)) := by
  obtain ⟨y,record,eq,fee⟩ :=
    grow_walk Y paired (List.Subset.refl _) Y.unique_rows kn old fresh b #[]
  rw [show (sequenceOf Z (k+1)).length = 2*(k+2) by simp [sequenceOf]] at fee
  rw [Array.empty_append] at eq
  have work := scan_spec (grow ask) ok (config h U L b w₀,#[])
  simp only [eq] at work
  refine ⟨_,record,?_⟩
  simp only [readAll,desk,Cost.bind,Cost.extend,alloc,frame]
  unfold config at work
  rw [show (Array.replicate 0 0 : Labels) = #[] from rfl,work]
  exact ⟨rfl,by unfold config at fee;omega⟩

end GMP.Panels.Delta
