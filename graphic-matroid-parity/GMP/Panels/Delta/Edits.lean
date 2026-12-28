import GMP.Panels.Delta.Append

/-!
# Emitting one-based original edge identifiers

The two consumed source rows supply the singleton identifiers.
Each changed pair contributes its two original edge identifiers.
A single array of these names satisfies the tour update contract.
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


open GMP.Refresh GMP.Reduction.ArrayCode

variable (Y : (B.view ε).Day Z)

theorem input_value (B : h.Bag) (e : Tree.Edge m) :
    B.activeAt (Tree.slot e) = decide (e.1 ∈ s ∆ B.proposal) := by
  rw [Bag.activeAt,← input_at (n := n),onTree_at]
  rfl

theorem root_value (B : h.Bag) (z : Fin n) :
    B.activeAt (Tour.rootSlot m z) = decide (z ∈ B.free) := by
  rw [Bag.activeAt,←root_at,onTree_at]
  rfl

theorem input_changed (e : Tree.Edge m) :
    B.activeAt (Tree.slot e) ≠ (B.next Y).activeAt (Tree.slot e) ↔
      e.1 ∈ B.proposal ∆ (B.next Y).proposal := by
  rw [input_value,input_value]
  by_cases x : e.1 ∈ s <;> by_cases y : e.1 ∈ B.proposal <;>
    by_cases z : e.1 ∈ (B.next Y).proposal <;> simp [mem_symmDiff,x,y,z]

theorem root_changed (z : Fin n) :
    B.activeAt (Tour.rootSlot m z) ≠ (B.next Y).activeAt (Tour.rootSlot m z) ↔
      ∃ d, (Y.sheet.origin d).val = z := by
  rw [root_value,root_value,← Sheet.spent_iff]
  have later : (B.next Y).free = B.free \ Y.sheet.spent := by
    ext u
    have spent : (B.next Y).spent = B.spent ∪ Y.sheet.spent := B.spent_next Y.relabel.1
    rw [Bag.free,spent,Bag.free]
    simp [and_assoc]
  rw [later]
  by_cases hit : z ∈ Y.sheet.spent
  · obtain ⟨d,rfl⟩ := Sheet.spent_iff.mp hit
    simp [hit,B.origin_fresh Y.relabel.1 d]
  simp [hit]

theorem first_id (d : Fin 2) :
    (rowOf Z d 0).val / 2 = Tree.rootId m (Y.sheet.origin d).val := by
  have e := (h.unpack_iff.mp (Y.source_read d)).2
  rw [← e]
  change (2*Tree.rootId m (Y.sheet.origin d).val + (second _).toNat)/2 = _
  cases second (rowOf Z d 0) <;> simp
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


open GMP.Reduction.ArrayCode

variable {Y : (B.view ε).Day Z} {N : ℕ} {Q : UMP.Selection m}
  {E : Decoder.Schedule N Q} {ids : Array ℕ}

abbrev offset (v : Fin N) (b : Bool) := 2+Tree.slot (v,b)

structure Printed (Y : (B.view ε).Day Z) (E : Decoder.Schedule N Q)
    (ids : Array ℕ) : Prop where
  size : ids.size = 2+2*N
  roots : ∀ d : Fin 2, load ids d.val = Tree.rootId m (Y.sheet.origin d).val
  input : ∀ v b, load ids (offset v b) = Tree.inputId (E.id v,b)

theorem Printed.cases (p : Printed Y E ids) (lt : i < ids.size) :
    (∃ d : Fin 2, i = d.val) ∨ (∃ v : Fin N, ∃ b, i = offset v b) := by
  rw [p.size] at lt
  by_cases small : i < 2
  · exact .inl ⟨⟨i,small⟩,rfl⟩
  obtain ⟨⟨v,b⟩,e⟩ := Tree.at_slot (show i-2 < 2*N by omega)
  exact .inr ⟨v,b,by unfold offset; omega⟩

theorem Printed.valid (p : Printed Y E ids) (lt : i < ids.size) :
    0 < load ids i ∧ load ids i ≤ 2*m+n := by
  rcases p.cases lt with ⟨d,rfl⟩|⟨v,b,rfl⟩
  · rw [p.roots]
    have := Tree.rootId_bounds m (Y.sheet.origin d).val
    omega
  rw [p.input]
  have := Tree.inputId_bounds (E.id v,b)
  omega

theorem Printed.unique (p : Printed Y E ids) (li : i < ids.size) (lj : j < ids.size)
    (eq : load ids i = load ids j) : i = j := by
  rcases p.cases li with ⟨d,rfl⟩|⟨v,b,rfl⟩ <;>
    rcases p.cases lj with ⟨c,rfl⟩|⟨w,a,rfl⟩
  · rw [p.roots,p.roots] at eq
    have same : Y.sheet.origin d = Y.sheet.origin c := by
      simp only [Tree.rootId,add_left_inj,add_right_inj] at eq
      exact Subtype.ext (Fin.ext eq)
    rw [Y.relabel.1.root same]
  · rw [p.roots,p.input] at eq
    have := Tree.rootId_bounds m (Y.sheet.origin d).val
    have := Tree.inputId_bounds (E.id w,a)
    omega
  · rw [p.roots,p.input] at eq
    have := Tree.rootId_bounds m (Y.sheet.origin c).val
    have := Tree.inputId_bounds (E.id v,b)
    omega
  rw [p.input,p.input,←Tree.slot_eq,←Tree.slot_eq] at eq
  have same := Tree.slot_injective (Nat.add_right_cancel eq)
  rw [E.inj (congrArg Prod.fst same),show b = a from congrArg Prod.snd same]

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


open GMP.Reduction.ArrayCode

variable {Y : (B.view ε).Day Z} {N : ℕ}
  {E : Decoder.Schedule N (B.proposal ∆ (B.next Y).proposal)} {ids : Array ℕ}

theorem Printed.input_changed (p : Printed Y E ids) (e : Tree.Edge m) :
    B.activeAt (Tree.slot e) ≠ (B.next Y).activeAt (Tree.slot e) ↔
      ∃ i < ids.size, load ids i = Tree.slot e+1 := by
  rw [Delta.input_changed,E.all]
  constructor
  · rintro ⟨v,eq⟩
    refine ⟨offset v e.2,?_,?_⟩
    · rw [p.size]
      exact Nat.add_lt_add_left (Tree.slot_lt _) _
    rw [p.input,eq,Tree.slot_eq]
  rintro ⟨i,lt,matchId⟩
  rcases p.cases lt with ⟨d,rfl⟩|⟨v,b,rfl⟩
  · rw [p.roots] at matchId
    have := Tree.rootId_bounds m (Y.sheet.origin d).val
    have := Tree.slot_lt e
    omega
  rw [p.input,←Tree.slot_eq] at matchId
  exact ⟨v,congrArg Prod.fst (Tree.slot_injective (Nat.add_right_cancel matchId))⟩

theorem Printed.root_changed (p : Printed Y E ids) (z : Fin n) :
    B.activeAt (Tour.rootSlot m z) ≠ (B.next Y).activeAt (Tour.rootSlot m z) ↔
      ∃ i < ids.size, load ids i = Tour.rootSlot m z + 1 := by
  rw [Delta.root_changed]
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨d.val,by rw [p.size];omega,p.roots d⟩
  rintro ⟨i,lt,matchId⟩
  rcases p.cases lt with ⟨d,rfl⟩|⟨v,b,rfl⟩
  · rw [p.roots] at matchId
    simp only [Tree.rootId,Tour.rootSlot,add_left_inj,add_right_inj] at matchId
    exact ⟨d,Fin.ext matchId⟩
  rw [p.input,Tour.rootSlot] at matchId
  have := Tree.inputId_bounds (E.id v,b)
  omega

theorem Printed.edits (p : Printed Y E ids) :
    Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt ids := by
  refine ⟨fun _ h => p.valid h,fun _ hi _ hj => p.unique hi hj,?_⟩
  intro i hi
  rcases Tour.edge_cases hi with ⟨e,rfl⟩|⟨z,rfl⟩
  · exact p.input_changed e
  exact p.root_changed z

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
open GMP.Reduction.ArrayCode

abbrev OutputData := Buffer × Delta.Labels

def writeID (z : OutputData × ℕ) : Run ℕ :=
  branch (Cost.lt z.2 2)
    (fun _ => Cost.bind (arrival (z.1.1,z.2)) fun r => Cost.div r 2)
    (fun _ =>
      Cost.bind (Cost.sub z.2 2) fun t =>
      Cost.bind (Cost.div t 2) fun j =>
      Cost.bind (Cost.mod t 2) fun b =>
      Cost.bind (Cost.read z.1.2 j 0) fun p =>
      Cost.bind (Cost.mul 2 p) fun x =>
      Cost.bind (Cost.add x b) fun q =>
      Cost.add q 1)

def outLength (z : OutputData) : Run ℕ :=
  Cost.bind (Cost.size z.2) fun n =>
  Cost.bind (Cost.mul 2 n) fun count =>
    Cost.add 2 count

def output (z : OutputData) : Run (Array ℕ) :=
  Cost.bind (outLength z) fun n =>
    Shell.fill 0 n (fun i => writeID (z,i))

theorem writeID_expr : Expr Bit writeID := by certify_cost [arrival_expr]
theorem outLength_expr : Expr Bit outLength := by certify_cost

theorem output_checked : Checked Bit output := by
  have cells : Shell.Reads Bit (fun z : OutputData × ℕ => fun i => writeID (z.1,i)) :=
    .input (.pair (.fst (.fst .arg)) (.snd .arg)) writeID_expr
  have loop := Shell.checkedFill (E := OutputData × ℕ) (n := Prod.snd) (d := fun _ => 0)
    (.snd .arg) (.lit .index 0) cells
  exact Checked.bind outLength_expr (.output loop Move.snd)

variable {buf : Buffer} {x : Delta.Labels}
  {N : ℕ} {Q : UMP.Selection m} {E : Decoder.Schedule N Q}

theorem writeID_price (z : OutputData × ℕ) : (writeID z).2 ≤ 15 := by
  by_cases small : z.2 < 2 <;> by_cases first : z.2 % 2 = 0 <;>
    simp [writeID,arrival,branch,Cost.bind,Cost.lt,Cost.div,Cost.read,Cost.mod,Cost.eq,
      Cost.sub,Cost.mul,Cost.add,Cost.ret,small,first]

theorem writeID_root (Y : (B.view ε).Day Z) (ok : Holds buf Z (k+1))
    (x : Delta.Labels) (d : Fin 2) :
    (writeID ((buf,x),d.val)).1 = Tree.rootId m (Y.sheet.origin d).val := by
  have read := ok.arrival (i := d.val) (by omega)
  have eq : slots Z d.val = rowOf Z d 0 := by fin_cases d <;> rfl
  simp only [writeID,branch,Cost.lt,d.isLt,decide_true,ite_true,Cost.bind,read,
    eq,Cost.div,first_id Y]

theorem writeID_input (e : Decoder.Encodes x (Fin.val ∘ E.id)) (buf : Buffer)
    (v : Fin N) (b : Bool) :
    (writeID ((buf,x),offset v b)).1 = Tree.inputId (E.id v,b) := by
  have big : ¬offset v b < 2 := by unfold offset; omega
  have sub : offset v b - 2 = Tree.slot (v,b) := Nat.add_sub_cancel_left _ _
  have rem : Tree.slot (v,b) % 2 = b.toNat := by cases b <;> simp [Tree.slot]
  simp only [writeID,branch,Cost.lt,big,decide_false,Bool.false_eq_true,ite_false,
    Cost.bind,Cost.sub,sub,Cost.div,Tree.slot_div,Cost.mod,rem,Cost.read,e.2 v,
    Option.getD_some,Function.comp_apply,Cost.mul,Cost.add]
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


open GMP.Reduction.ArrayCode

variable {buf : Stack.Buffer} {x : Labels}

theorem output_spec (Y : (B.view ε).Day Z) (ok : Holds buf Z (k+1))
    (rec : Decoder.Recorded (B.proposal ∆ (B.next Y).proposal) x) :
    let q := output (buf,x)
    Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt q.1 ∧
      q.1.size = 2+2*x.size ∧ q.2 ≤ 53+44*x.size := by
  obtain ⟨E,all⟩ := rec.schedule
  have len : outLength (buf,x) = (2+2*x.size,5) := rfl
  obtain ⟨sz,cell,cost⟩ := Shell.fill_spec (n := 2+2*x.size) (g := fun i => writeID ((buf,x),i))
    (c := 15) 0 (fun _ _ => writeID_price _)
  have row (j : ℕ) (hj : j < 2+2*x.size) :
      load (output (buf,x)).1 j = (writeID ((buf,x),j)).1 := by
    simp only [load,output,Cost.bind,len,cell j hj]
    rfl
  have cert : Printed Y E (output (buf,x)).1 := by
    refine ⟨sz,fun d => ?_,fun v b => ?_⟩
    · exact (row _ (by omega)).trans (writeID_root Y ok x d)
    exact (row _ (Nat.add_lt_add_left (Tree.slot_lt _) 2)).trans
      (writeID_input all buf v b)
  refine ⟨cert.edits,sz,?_⟩
  simp only [output,Cost.bind,len]
  omega

end GMP.Panels.Delta
