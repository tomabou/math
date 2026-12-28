import GMP.Panels.Delta.Writer

/-!
# One checked call per descriptor

On the first call append both levels and thereafter only the new
level. Every unfinished call returns an empty scratch array. Only
the last call advances the ledgers and exports the edit list.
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

variable {W : Type} {w₀ : W} {ask : Shelf.Get W} {buf : Stack.Buffer}
  {p₀ : Cabinet W} {q : Room W}

def State (B : h.Bag) (ε : Bool) (ask : Shelf.Get W) (c : ℕ) (z : Room W) :=
  Maintained B ε ask c z.1 ∧ z.2 = #[]

def Prefix (Z : Positions (Fin n)) (i : ℕ) (buf : Buffer) :=
  if i = 0 then buf = #[] else buf.size = i+1 ∧ Holds buf Z i

def Pending (B : h.Bag) (ε : Bool) (ask : Shelf.Get W) (c : ℕ)
    (Z : Positions (Row n m)) (i : ℕ) (z : Room W) :=
  Maintained B ε ask c z.1 ∧ Prefix Z i z.2

@[simp] theorem pending_zero :
    Pending B ε ask c Z 0 q ↔ State B ε ask c q := by simp [Pending,State,Prefix]

theorem pushBuffer : Checked Bit (Cost.appendCell (Y := Stack.Names)) :=
  .appendCell (.scalar (.pair .index .index))

def save (z : Buffer × Dispatch.Advance) : Run Buffer :=
  branch (Cost.eq z.2.1 0)
    (fun _ =>
      Cost.bind (frame Cost.appendCell (z.2.2.2.1,z.1,z.2.2.2.2)) fun v =>
        Cost.appendCell (v.2,v.1))
    (fun _ => Cost.appendCell (z.1,z.2.2.2.1))

theorem save_checked : Checked Bit save := by
  have l : Move Bit (fun z : Buffer × Dispatch.Advance =>
      (z.2.2.2.1,z.1,z.2.2.2.2)) := by certify_cost
  have r : Move Bit (fun z : Buffer × Dispatch.Advance => (z.1,z.2.2.2.1)) := by
    certify_cost
  have test : Expr Bit (fun z : Buffer × Dispatch.Advance => Cost.eq z.2.1 0) := by
    certify_cost
  exact Checked.branch test (.pipe (.input l (.frame pushBuffer))
    (.input Move.swap pushBuffer)) (.input r pushBuffer)

theorem save_spec {Z : Positions (Fin n)} (before : Prefix Z i buf) (b : Book) :
    let out := save (buf,descriptor b Z i)
    Prefix Z (i+1) out.1 ∧ out.2 ≤ 11 := by
  rw [Prefix] at before
  split at before
  · next eq =>
      subst i buf
      refine ⟨?_,le_rfl⟩
      rw [Prefix,ite_eq_right (by decide)]
      refine ⟨rfl,fun j hj => ?_⟩
      interval_cases j <;> rfl
  · next ne =>
      obtain ⟨size,stored⟩ := before
      simp only [save,descriptor,branch,Cost.eq,ne,decide_false,Bool.false_eq_true,
        ite_false,Cost.appendCell,Prefix,Nat.succ_ne_zero]
      refine ⟨⟨by simp [size],fun j hj => ?_⟩,by decide⟩
      rcases (Nat.lt_or_eq_of_le hj) with lt|eq
      · have bound : j < buf.size := by omega
        rw [Array.getElem?_push_lt bound,←Array.getElem?_eq_getElem bound]
        exact stored j (by omega)
      subst j
      rw [←size]
      rw [Array.getElem?_push_size,size]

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
  {p₀ : Cabinet W} {q : Room W}

abbrev Sender (W : Type) := Room W × Dispatch.Advance
abbrev Reply (W : Type) := Room W × Bool × Array ℕ

def later (z : Sender W) : Run Bool :=
  Cost.bind (Cost.add z.2.1 1) fun d => Cost.lt d z.1.1.1.1.2

def stash (z : Sender W) : Run (Room W) :=
  frame save (z.1.1,z.1.2,z.2)

def again (v : Room W) : Run (Reply W) :=
  let a := Cost.extend v 0 0
  ((a.1.1,false,a.1.2),a.2)

def pass (v : Cabinet W × Array ℕ) : Run (Reply W) :=
  let a := Cost.extend v 0 (0,0)
  (((a.1.1.1,a.1.2),true,a.1.1.2),a.2)

def submit (ask : Shelf.Get W) (z : Sender W) : Run (Reply W) :=
  branch (later z)
    (fun _ => Cost.bind (stash z) again)
    (fun _ => Cost.bind (stash z) fun q => Cost.bind (finish ask q) pass)

theorem later_expr : Expr Bit (later (W := W)) := by certify_cost
theorem stash_checked : Checked Bit (stash (W := W)) := by
  have mv : Move Bit (fun z : Sender W => (z.1.1,z.1.2,z.2)) := by certify_cost
  exact Checked.input (p := fun z : Sender W => (z.1.1,z.1.2,z.2)) mv (.frame save_checked)

theorem again_checked : Checked Bit (again (W := W)) := by
  have mv : Move Bit (fun a : Room W × Array ℕ => (a.1,false,a.2)) := by certify_cost
  exact Checked.output (.extend .index (.lit .index 0) (.lit .index 0)) mv

theorem pass_checked : Checked Bit (pass (W := W)) := by
  have mv : Move Bit (fun a : (Cabinet W × Array ℕ) × Stack.Buffer =>
      ((a.1.1,a.2),true,a.1.2)) := by certify_cost
  exact Checked.output (.extend (.pair .index .index) (.lit .index 0)
    (.lit (.pair .index .index) (0,0))) mv

def send (ask : Shelf.Get W) : Outer.Code (Sender W) (Reply W) :=
  ⟨submit ask,Checked.branch later_expr (.pipe stash_checked again_checked)
    (.pipe stash_checked (.pipe (finish_checked ask) pass_checked))⟩

theorem later_eq (history : Maintained B ε ask c p₀)
    (buf : Stack.Buffer) (book : Book) (i : ℕ) :
    later ((p₀,buf),descriptor book Z i) = (decide (i+1 < k+1),3) := by
  obtain ⟨_,_,_,_,rfl,_⟩ := history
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


variable {W : Type} {ask : Shelf.Get W} {z : Room W}

theorem sent (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
    (lt : i < k+1) (p : Pending B ε ask c Z i z) (bits : Array Bool) :
    let q := (send ask).run (z,descriptor (h.book bits) Z i)
    if i+1 < k+1 then
      q.1.2.1 = false ∧ Pending B ε ask c Z (i+1) q.1.1 ∧ q.2 ≤ 100
    else
      q.1.2.1 = true ∧ State (B.next Y) ε ask c q.1.1 ∧
      Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt q.1.2.2 ∧
      q.1.2.2.size ≤ 4*(2*(if ε then B.days else 0)+1)*(2*k+1) ∧
      q.2 ≤ fee c*(2*(if ε then B.days else 0)+1)*(2*k+1)*Time.width n := by
  obtain ⟨cab,buf⟩ := z
  obtain ⟨history,pre⟩ := p
  have stage := later_eq (Z := Z) history buf (h.book bits) i
  obtain ⟨stored,cost⟩ := save_spec pre (h.book bits)
  dsimp only at history pre stored cost stage
  by_cases more : i+1 < k+1
  · simp only [send,submit,branch,stage,more,decide_true,ite_true,
      Cost.bind,stash,frame,again,Cost.extend,Cost.alloc]
    exact ⟨trivial,⟨history,stored⟩,by omega⟩
  have complete : Holds (save (buf,descriptor (h.book bits) Z i)).1 Z (k+1) := by
    rw [Prefix,ite_eq_right (Nat.succ_ne_zero _)] at stored
    exact (show i+1 = k+1 by omega) ▸ stored.2
  obtain ⟨next,edits,size,bill⟩ := finish_spec Y paired history complete
  simp only [send,submit,branch,stage,more,decide_false,Bool.false_eq_true,ite_false,
    Cost.bind,stash,frame,pass,Cost.extend,Cost.alloc]
  rw [mul_assoc 4,mul_assoc (fee c) _ (2*k+1)]
  exact ⟨trivial,⟨next,rfl⟩,edits,size,by unfold units at bill;omega⟩

end GMP.Panels.Delta
