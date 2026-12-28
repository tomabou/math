import GMP.Time.Search.DistrictLate

/-!
# Clearing a high flag when a new name has not yet become eligible
-/

namespace GMP.Search.Chill

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Guild Hub Muster
open Desk (Library)
open Docket (Card)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {t s : Ticket} {d f i x y g m n k b : ℕ} {L : List Ticket} {v : Bool}
  {C : Marks} {Q : ℕ → Card} {A : Index} {B : Duo} {E : ℕ → Prop}
  {X : Type} {p : Library X} {W : Tide.Device X}

def cold (C : Marks) (y : ℕ) : Marks := ⟨fun i => C.H i ∧ i ≠ y,C.L⟩
def set (C : Marks) (u : Bool) (y : ℕ) :=
  if y = 0 then C else if u then C.set true y else cold C y
def novel (L : List Ticket) (y : ℕ) := ∀ t ∈ L, Guild.key t ≠ y

theorem no (C : Marks) (y : ℕ) : ¬(cold C y).H y := fun h => h.2 rfl
theorem mark (C : Marks) (v : Bool) (u : y ≠ 0) :
    (set C v y).H y ↔ v = true := by
  cases v <;> simp [set,u,cold,Marks.set,Mini.openR]

theorem low (C : Marks) (v : Bool) (y : ℕ) : (set C v y).L = C.L := by
  unfold set; split <;> [rfl; split <;> rfl]

theorem keep (C : Marks) (v : Bool) (p : x ≠ y) : (set C v y).H x ↔ C.H x := by
  cases v <;> by_cases e : y = 0 <;> simp [set,e,cold,Marks.set,Mini.openR,p]

theorem rise (h : Guild.key t ≠ y) : up v (cold C y) t ↔ up v C t := by
  by_cases e : role v t = true
  · rw [up_eq e,up_eq e]
    simp [cold,h]
  simp [up,e]

theorem fall (v : Bool) (C : Marks) (y : ℕ) (t : Ticket) :
    down v (cold C y) t ↔ down v C t := by
  cases e : role v t
  · rw [down_eq e,down_eq e]
    rfl
  simp [down,e]

theorem known (z : Stall.Known k n v C L Q) (e : novel L y) :
    Stall.Known k n v (cold C y) L Q := by
  intro i
  have p := z i
  refine ⟨p.toCode,?_,?_,p.free,?_⟩
  · exact fun _ t h => (p.rises h).trans (rise (e t h.mem.1)).symm
  · exact fun _ t h => (p.falls h).trans (fall ..).symm
  intro j t h k
  rcases p.ready h k with x|⟨s,v',b,r⟩
  · exact .inl x
  exact .inr ⟨_,v',(fall ..).mpr b,r⟩

theorem sound {J : Mini.Rel} (z : Tide.Sound n v L C J) (e : novel L y) :
    Tide.Sound n v L (cold C y) J := by
  intro i j m
  obtain ⟨t,s,a,x,f,h⟩ := z m
  exact ⟨t,s,a,(rise (e _ a.1)).mpr x,(fall ..).mpr f,h⟩

end GMP.Search.Chill

/-!
# Clearing the entry of an empty membership list preserves its credit
-/

namespace GMP.Search.Chill

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Guild Hub Muster
open Desk (Library)
open Docket (Card)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {t s : Ticket} {d f i x y g m n k b : ℕ} {L : List Ticket} {v : Bool}
  {C : Marks} {Q : ℕ → Card} {A : Index} {B : Duo} {E : ℕ → Prop}
  {X : Type} {p : Library X} {W : Tide.Device X}

def clear (A : Index) (y : ℕ) := {A with flags := update A.flags y 0}
def first (B : Duo) (y : ℕ) := {B with high := clear B.high y}

theorem cleared (s : Table m n v true L E A) (p : y < m) :
    Table m n v true L (fun x => E x ∧ x ≠ y) (clear A y) := by
  refine ⟨(update_size ..).trans s.width,?_,s.ready,s.unique,s.members⟩
  intro i
  change _ ↔ (Hub.update A.flags y 0).value i ≠ 0
  by_cases e : y = i
  · subst i
    rw [update_at (p.trans_eq s.width.symm)]
    simp
  rw [update_other (p.trans_eq s.width.symm) 0 e,and_iff_left (Ne.symm e),s.active]

theorem empty_at (s : Table m n v true L E A) (e : novel L y) : A.rows.rows y = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨g,i⟩ h
  obtain ⟨_,t,_,u⟩ := (s.members _ _ _).mp h
  exact e _ t.mem.1 u

theorem clear_credit (s : Table m n v true L E A) (e : novel L y) (p : y < m) :
    (clear A y).value m = A.value m := by
  have v := credit_set p s.width 0 A.rows
  have w (u : Sparse) : owing A.rows u y = 0 := by simp [owing,empty_at s e]
  rw [w,w,Nat.add_zero,Nat.add_zero] at v
  exact v

def device (W : Tide.Device X) (y : ℕ) : Tide.Device X :=
  {W with store := {W.store with index := first W.store.index y}}

def remove (z : ℕ × Tide.UnitData X) : Run (Tide.UnitData X) :=
  let h := z.2.1.1.1
  Cost.bind (Cost.frame Sparse.setAt ((h.2,z.2.1.1.2,z.2.1.2,z.2.2),h.1,z.1,0))
    fun x => ret ((((x.2,x.1.1),x.1.2.1),x.1.2.2.1),x.1.2.2.2)

theorem remove_checked : Checked Bit (remove (X:=X)) := by
  certify_cost [Sparse.setAt_checked (F:=Bit)]

end GMP.Search.Chill

/-!
# A uniform entry point for high births in Grow and in Join
-/

namespace GMP.Search.Chill

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Guild Hub Muster
open Desk (Library)
open Docket (Card)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {t s : Ticket} {d f i x y g m n k b : ℕ} {L : List Ticket} {v : Bool}
  {C : Marks} {Q : ℕ → Card} {A : Index} {B : Duo} {E : ℕ → Prop}
  {X : Type} {p : Library X} {W : Tide.Device X}

theorem remove_spec (z : Tide.OK p b m n k v d x L C W) (h : novel L y) (u : y < m) :
    remove (y,W.data) = ((device W y).data,37) ∧
      Tide.OK p b m n k v d x L (cold C y) (device W y) ∧
      Tide.funds p m n (device W y) = Tide.funds p m n W := by
  have q := z.good.table
  refine ⟨?_,⟨⟨⟨cleared q.high u,q.low⟩,z.good.board,known z.good.known h⟩,
    z.index,sound z.sound h⟩,?_⟩
  · have t := Hub.set_eq (u.trans_eq q.high.width.symm) 0
    simp only [remove,Tide.Device.data,device,Quay.Store.data,first,Duo.data,Index.data,
      clear,Cost.bind,Cost.frame,t,ret]
  simp only [Tide.funds,device,Quay.reserve,Duo.value,first,clear_credit q.high h u]

def configure (z : (Bool × ℕ) × Tide.UnitData X) : Run (Tide.UnitData X) :=
  branch (Cost.eq z.1.2 0) (fun _ => ret z.2) (fun _ =>
    branch (ret z.1.1) (fun _ => Tide.prime (z.1.2,z.2)) (fun _ => remove (z.1.2,z.2)))

theorem configure_checked : Checked Bit (configure (X:=X)) := by
  certify_cost [Tide.prime_checked (X:=X),remove_checked (X:=X)]

attribute [local irreducible] Tide.prime remove

theorem configure_spec (z : Tide.OK p b m n k v d x L C W) (o : Order b m k n L)
    (h : y ≠ 0 → novel L y) (u : y < m) (a : Bool) :
    ∃ W' j, configure ((a,y),W.data) = (W'.data,j) ∧
      Tide.OK p b m n k v d x L (set C a y) W' ∧ W'.log = W.log ∧
      j+Tide.funds p m n W' ≤ 121004+Tide.funds p m n W := by
  by_cases r : y = 0
  · subst y
    exact ⟨W,2,rfl,z,rfl,by omega⟩
  rw [set,ite_eq_right r]
  cases a
  · obtain ⟨q,l,e⟩ := remove_spec z (h r) u
    refine ⟨_,40,?_,l,rfl,by rw [e]; omega⟩
    simp only [configure,Cost.eq,branch,r,decide_false,Bool.false_eq_true,ite_false,ret,q]
  obtain ⟨W',j,t,g,l,m⟩ := Tide.prime_spec z o r u (h r)
  refine ⟨W',1+(0+j+1)+1,?_,g,l,by omega⟩
  simp only [configure,Cost.eq,branch,r,decide_false,Bool.false_eq_true,ite_false,ret,ite_true,t]

end GMP.Search.Chill

