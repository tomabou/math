import GMP.Panels.Delta.Recorded

/-!
# Recovering a realized row's original label IDs

The row address, ledger and path index determine a single request.
The extraction pass is run once against the new ledger and once
against its predecessor. No intermediate terminal on a path is read.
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


abbrev Sheet := Array Shell.Meta × Frozen.Grid × Ledger × Ledger
abbrev Pointer := Bool × ℕ × Bool × ℕ × ℕ × ℕ

/-- With flag true we read the *previous* contribution. The test
identifying the representative row always uses the new table. -/
def point (z : Sheet × Bool × ℕ) : Run Pointer :=
  Cost.bind (Cost.read z.1.1 z.2.2 Shell.Meta.blank) fun b =>
  Cost.bind (Cost.read z.1.2.2.2 b.shell vacant) fun leader =>
  Cost.bind (branch (ret z.2.1)
    (fun _ => Cost.read z.1.2.2.1 b.shell vacant)
    (fun _ => Cost.read z.1.2.2.2 b.shell vacant)) fun row =>
  Cost.bind (Cost.div row.2.1 2) fun id =>
  Cost.bind (Cost.read z.1.2.1 id Shell.Position.blank) fun p =>
  Cost.bind (Cost.eq b.kind 1) fun direct =>
  Cost.bind (Cost.mod z.2.2 2) fun bit =>
  Cost.bind (Cost.eq bit 0) fun first =>
  Cost.bind (Cost.conj direct first) fun picked =>
  Cost.bind (Cost.neg z.2.1) fun now =>
  Cost.bind (Cost.conj picked now) fun chosen =>
  Cost.bind (Cost.div z.2.2 4) fun loose =>
  Cost.bind (Cost.eq b.kind 3) fun atUnit =>
  Cost.bind (Cost.eq leader.2.1 z.2.2) fun top =>
  Cost.bind (Cost.lt 0 row.1) fun positive =>
  Cost.bind (Cost.conj atUnit top) fun head =>
  Cost.bind (Cost.conj head positive) fun read =>
  ret (chosen,loose,read,id,b.shell,p.level)

theorem point_expr : Expr Bit point := by certify_cost

def needle (h : FrozenChart G s t k a) (U L : Ledger) (b : Bool) (r : Row n m) : Pointer :=
  let q := h.word r
  let row := terminal (if b then U else L) q.shell
  let id := row.2.1 / 2
  (decide (q.kind = 1) && decide (r.val % 2 = 0) && !b,r.val / 4,
    decide (q.kind = 3) && decide ((terminal L q.shell).2.1 = r.val) &&
      decide (0 < row.1),id,q.shell,(Shell.Position.readAt a.positions id).level)

theorem point_eq (h : FrozenChart G s t k a) (U L : Ledger) (b : Bool) (r : Row n m) :
    point ((h.pack.1.1,a.positions,U,L),b,r.val) = (needle h U L b r,35) := by
  cases b <;>
    simp only [point,needle,word,terminal,Shell.Meta.readAt,Shell.Position.readAt,
      Cost.bind,Cost.read,Cost.eq,Cost.lt,Cost.div,Cost.mod,Cost.conj,Cost.neg,
      branch,ret,Bool.false_eq_true,ite_false,ite_true] <;> rfl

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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W}

def fetch (ask : Shelf.Get W) (z : W × Pointer) : Run (W × Array ℕ) :=
  branch (ret z.2.1)
    (fun _ => Cost.extend z.1 1 z.2.2.1)
    (fun _ => branch (ret z.2.2.2.1)
      (fun _ => ask.run (z.1,z.2.2.2.2))
      (fun _ => Cost.extend z.1 0 0))

theorem fetch_checked (ask : Shelf.Get W) : Checked Bit (fetch ask) := by
  have a : Checked Bit (fun z : W × Pointer => Cost.extend z.1 1 z.2.2.1) := by
    have cut := Checked.extend (F := Bit) (X := W × Pointer) .index
      (.lit .index 1) (.fst (.snd (.snd .arg)))
    exact Checked.output cut (Move.split .fst .arg)
  have b : Checked Bit (fun z : W × Pointer => Cost.extend z.1 0 0) := by
    have cut := Checked.extend (F := Bit) (X := W × Pointer) .index
      (.lit .index 0) (.lit .index 0)
    exact Checked.output cut (Move.split .fst .arg)
  have mv : Move Bit (fun z : W × Pointer => (z.1,z.2.2.2.2)) := by certify_cost
  exact .branch (.value .bit (.fst (.snd .arg))) a
    (.branch (.value .bit (.fst (.snd (.snd (.snd .arg))))) (.input mv ask.checked) b)

theorem fetch_blank (ask : Shelf.Get W) (w : W) (p : Pointer)
    (left : p.1 = false) (right : p.2.2.1 = false) :
    fetch ask (w,p) = ((w,#[]),3) := by
  simp only [fetch,branch,left,right,ret,Bool.false_eq_true,ite_false]
  rfl

theorem fetch_one (ask : Shelf.Get W) (w : W) (p : Pointer) (left : p.1 = true) :
    fetch ask (w,p) = ((w,#[p.2.1]),5) := by
  simp only [fetch,branch,left,ret,ite_true]
  rfl

theorem fetch_path (ask : Shelf.Get W) (w : W) (p : Pointer)
    (left : p.1 = false) (right : p.2.2.1 = true) :
    let q := ask.run (w,p.2.2.2)
    fetch ask (w,p) = (q.1,q.2+2) := by
  simp only [fetch,branch,left,right,ret,Bool.false_eq_true,ite_false,ite_true,
    zero_add,add_assoc]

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


variable {b : Bool}

theorem needle_left :
    (needle h U L b r).1 = true ↔
      (h.word r).kind = 1 ∧ second r = false ∧ b = false := by
  simp only [needle,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',second,
    decide_eq_false_iff_not]
  rw [and_assoc]
  apply and_congr_right
  intro _
  exact and_congr_left (fun _ => by omega)

theorem needle_right :
    (needle h U L b r).2.2.1 = true ↔
      (h.word r).kind = 3 ∧ (terminal L (h.word r).shell).2.1 = r.val ∧
        0 < (terminal (if b then U else L) (h.word r).shell).1 := by
  simp only [needle,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem no_direct (high : (h.word r).kind ≠ 1) : (needle h U L b r).1 = false :=
  Bool.eq_false_iff.mpr (fun x => high (needle_left.mp x).1)

theorem blank_cell (live : h.allocatedRow r) (empty : ∀ g, ¬Claim h L r g) :
    (needle h U L b r).1 = false ∧ (needle h U L b r).2.2.1 = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨kind,side,_⟩ := needle_left.mp hit
    obtain ⟨p,_,id⟩ := (direct_iff live).mp ⟨kind,side⟩
    exact empty (.inr p) ⟨kind,side,id⟩
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨kind,leader,_⟩ := needle_right.mp hit
  obtain ⟨J,_,e⟩ := h.shell_owner kind.ge
  rw [e] at leader
  exact empty (.inl J) ⟨kind,e,leader⟩

theorem claim_peak (hit : Claim h L r (.inl J)) (v : A.LedgerOK ε (if b then U else L)) :
    (needle h U L b r).2.2.1 = true ↔ 0 < A.count (.inl J) := by
  rw [needle_right,hit.1,hit.2.1,hit.2.2,v.count]
  simp

theorem claim_path (hit : Claim h L r (.inl J)) (v : A.LedgerOK ε (if b then U else L))
    (used : 0 < A.count (.inl J)) :
    (needle h U L b r).2.2.2 =
      (num (A.anchor J used),h.topID J,h.level (A.anchor J used)) := by
  change ((terminal _ (h.word r).shell).2.1/2, (h.word r).shell,
    (Shell.Position.readAt _ ((terminal _ (h.word r).shell).2.1/2)).level) = _
  rw [hit.2.1,v.name J used,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rfl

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


open Decoder UMP.HI.Face.Stair

abbrev price (c n m : ℕ) := c*(Time.width (Tree.capacity n m)+1)

variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {b : Bool}

def Copied (w : W) (Q : UMP.Selection m) (c n : ℕ) (q : Run (W × Array ℕ)) :=
  q.1.1 = w ∧ Recorded Q q.1.2 ∧ q.2 ≤ 5+price c n m*(Q.card+1)

theorem copied_empty (w : W) (c n m : ℕ) :
    Copied w (∅ : UMP.Selection m) c n ((w,#[]),3) :=
  ⟨rfl,nil_recorded,by exact (by decide : 3 ≤ 5).trans (Nat.le_add_right _ _)⟩

theorem copied_direct (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (mem : r ∈ sequenceOf Z (k+1)) (hit : Claim h L r (.inr p))
    (U : Ledger) (ask : Shelf.Get W) (w : W) (b : Bool) (c : ℕ) :
    Copied w (labels (if b then B else B.next Y) L [r]) c n
      (fetch ask (w,needle h U L b r)) := by
  have tag := (Claim.direct ((B.view ε).issued r (Y.available mem))).mp hit
  obtain ⟨q,eq,entry⟩ := (Y.tagged paired p.val).mp ⟨r,mem,tag⟩
  have same : q = p := Subtype.ext eq
  subst q
  obtain ⟨never,new⟩ := (B.next_direct Y p).mp entry
  rw [label_at _ hit,h.loose_part]
  cases b
  · rw [ite_eq_right Bool.false_ne_true,inter_singleton_of_mem new,
      fetch_one _ _ _ (needle_left.mpr ⟨hit.1,hit.2.1,rfl⟩)]
    have id : (needle h U L false r).2.1 = p.val.val := hit.2.2
    rw [id]
    exact ⟨rfl,one_recorded _,Nat.le_add_right _ _⟩
  rw [ite_eq_left rfl,inter_singleton_of_notMem never]
  rw [fetch_blank _ _ _ (Bool.eq_false_iff.mpr (fun e =>
    Bool.false_ne_true (needle_left.mp e).2.2.symm))
    (Bool.eq_false_iff.mpr (fun e => absurd
      (hit.1.symm.trans (needle_right.mp e).1) (by decide)))]
  exact copied_empty _ _ _ _

theorem copied_peak (kn : Shelf.Knows h ask w₀ c) (hit : Claim h L r (.inl J))
    (v : A.LedgerOK ε (if b then U else L)) :
    Copied w₀ (labels A L [r]) c n (fetch ask (w₀,needle h U L b r)) := by
  have left : (needle h U L b r).1 = false := no_direct (by rw [hit.1];decide)
  rw [label_at _ hit]
  rcases Nat.eq_zero_or_pos (A.count (.inl J)) with off|used
  · rw [fetch_blank _ _ _ left (Bool.eq_false_iff.mpr
      (fun e => off.not_gt ((claim_peak hit v).mp e)))]
    rw [A.count_at] at off
    rw [card_eq_zero.mp off]
    exact copied_empty _ _ _ _
  obtain ⟨X,eq,ok,fee⟩ := kn _ _ _ (A.scanned_anchor used)
  rw [fetch_path _ _ _ left ((claim_peak hit v).mpr used)]
  simp only [claim_path hit v used,eq]
  refine ⟨rfl,A.anchor_at used ▸ ok,?_⟩
  rw [← A.count_at,price,Nat.mul_right_comm]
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


variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {b : Bool}

theorem copied (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (mem : r ∈ sequenceOf Z (k+1)) (kn : Shelf.Knows h ask w₀ c)
    (old : B.LedgerOK ε U) (fresh : (B.next Y).LedgerOK ε L) (b : Bool) :
    Copied w₀ (labels (if b then B else B.next Y) L [r]) c n
      (fetch ask (w₀,needle h U L b r)) := by
  by_cases hit : ∃ g, Claim h L r g
  · obtain ⟨J|p,found⟩ := hit
    · exact copied_peak kn found (ε := ε) (by cases b; exact fresh; exact old)
    exact copied_direct Y paired mem found U ask w₀ b c
  push Not at hit
  obtain ⟨left,right⟩ := blank_cell ((B.view ε).issued r (Y.available mem)) hit (U := U) (b := b)
  rw [labels_void _ hit,fetch_blank _ _ _ left right]
  exact copied_empty _ _ _ _

abbrev Setup (W : Type) := (Delta.Sheet × Bool) × W

def decode (ask : Shelf.Get W) (z : Setup W × ℕ) : Run (Setup W × Array ℕ) :=
  Cost.bind (point (z.1.1.1,z.1.1.2,z.2)) fun key =>
    let q := frame (fetch ask) (z.1.1,z.1.2,key)
    (((q.1.1,q.1.2.1),q.1.2.2),q.2)

theorem decode_checked (ask : Shelf.Get W) : Checked Bit (decode ask) := by
  have first : Expr Bit (fun z : Setup W × ℕ => point (z.1.1.1,z.1.1.2,z.2)) :=
    .input (.pair (.fst (.fst (.fst .arg))) (.pair (.snd (.fst (.fst .arg))) (.snd .arg))) point_expr
  have fin : Move Bit (fun z : (Delta.Sheet × Bool) × W × Array ℕ =>
      ((z.1,z.2.1),z.2.2)) := by certify_cost
  have begin : Move Bit (fun z : (Setup W × ℕ) × Pointer =>
      (z.1.1.1,z.1.1.2,z.2)) := by certify_cost
  exact Checked.bind first (.output (.input begin (.frame (fetch_checked ask))) fin)

def config (h : FrozenChart G s t k a) (U L : Ledger) (b : Bool) (w : W) : Setup W :=
  (((h.pack.1.1,a.positions,U,L),b),w)

theorem decode_spec (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (mem : r ∈ sequenceOf Z (k+1)) (kn : Shelf.Knows h ask w₀ c)
    (old : B.LedgerOK ε U) (fresh : (B.next Y).LedgerOK ε L) (b : Bool) :
    let v := config h U L b w₀
    let q := decode ask (v,r.val)
    let T := labels (if b then B else B.next Y) L [r]
    q.1.1 = v ∧ Decoder.Recorded T q.1.2 ∧ q.2 ≤ 41+price c n m*(T.card+1) := by
  obtain ⟨eq,ok,bill⟩ := copied Y paired mem kn old fresh b
  simp only [decode,config,Cost.bind,point_eq,frame,eq]
  exact ⟨trivial,ok,by omega⟩

end GMP.Panels.Delta
