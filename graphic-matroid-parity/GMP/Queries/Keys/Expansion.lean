import GMP.Queries.Keys.Catalog
import GMP.Structures.Fan

/-!
# The set of key registrations for a collection of rows

A row with address r owns one optional slot per tag. Address
r*N+i records the registration at tag i. The arithmetic on this
address is ordinary row-major indexing.
-/

namespace GMP.Queries.Keys.Index

open GMP.Cost GMP.Structures GMP.Structures.Mutations GMP.Structures.GroupBy

abbrev Row (X : Type) := ℕ × X
abbrev Arg (X : Type) := (ℕ × ℕ) × Row X
variable {X Y : Type} {T : Test X Y} {k : Format}

def emit (a : Side X k) : Scatter (Arg X) (Buckets.Item k) :=
  fun z =>
    Cost.bind (a ((z.2.1.2,z.1),z.2.2.2)) fun v =>
    Cost.bind (Cost.mul z.2.2.1 z.2.1.1) fun u =>
    Cost.bind (Cost.add u z.1) fun t =>
    ret (v.1,t,z.1,v.2)

theorem emit_checked {a : Side X k} (x : Scalar Bit X) (u : Checked Bit a) :
    Checked Bit (emit a) := by
  have q := k.scalar
  change Checked Bit (emit a)
  certify_cost

def tags (T : Test X Y) (h : ℕ) := (T.count h).1

def reg (T : Test X Y) (h : ℕ) (r : Row X) (i : ℕ) :=
  (T.row ((h,i),r.2)).1

def events (T : Test X Y) (h : ℕ) (r : Row X) :=
  bundle (emit T.row) (tags T h) ((tags T h,h),r)

def stock (T : Test X Y) (h : ℕ) (s : Multiset (Row X)) :=
  s.bind (events T h)

structure Legal (M : ℕ) (s : Multiset (Row X)) : Prop where
  distinct : (s.map Prod.fst).Nodup
  good : ∀ x ∈ s, x.1 < M

variable {M N h i j p q : ℕ} {r : Row X} {s t : Multiset (Row X)}
  {a : Buckets.Item T.kind}

theorem Legal.shrink (u : Legal M s) (e : t ≤ s) : Legal M t :=
  ⟨Multiset.nodup_of_le (Multiset.map_le_map e) u.distinct,
    fun x hx => u.good x (Multiset.mem_of_le e hx)⟩

theorem event_mem : a ∈ events T h r ↔
    ∃ i < tags T h, (reg T h r i).1 = true ∧
    a = (r.1*tags T h+i,i,(reg T h r i).2) := by
  rw [events,bundle,all_mem]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  change a ∈ (if (reg T h r i).1 then
    {(r.1*tags T h+i,i,(reg T h r i).2)} else (0 : Multiset _)) ↔ _
  split <;> rename_i e <;> simp [e]

theorem stock_mem : a ∈ stock T h s ↔
    ∃ r ∈ s, ∃ i < tags T h, (reg T h r i).1 = true ∧
    a = (r.1*tags T h+i,i,(reg T h r i).2) := by
  simp only [stock,Multiset.mem_bind,event_mem]

theorem addr_limit (bound : i < N) (p : ℕ) : p*N+i < (p+1)*N := by
  rw [Nat.succ_mul]
  omega

theorem addr_unique (hi : i < N) (hj : j < N) (e : p*N+i = q*N+j) : p = q ∧ i = j := by
  have aux : p = q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · have := Nat.lt_of_lt_of_le (addr_limit hi p) (Nat.mul_le_mul_right N lt)
      omega
    · exact eq
    · have := Nat.lt_of_lt_of_le (addr_limit hj q) (Nat.mul_le_mul_right N gt)
      omega
  subst q
  exact ⟨rfl,Nat.add_left_cancel e⟩

theorem addr_read (hi : i < N) (p : ℕ) : (p*N+i)/N = p := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,Nat.zero_add]

theorem events_unique (T : Test X Y) (h : ℕ) (r : Row X) :
    ((events T h r).map Prod.fst).Nodup := by
  let f := fun i => contents (emit T.row (i,(tags T h,h),r)).1
  have aux (n : ℕ) : ((all n f).map Prod.fst).Nodup := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [all_succ,Multiset.map_add,Multiset.nodup_add]
      have at_i (i : ℕ) : (f i).map Prod.fst =
          if (reg T h r i).1 then {r.1*tags T h+i} else 0 := by
        unfold f contents
        change (if (reg T h r i).1 then {(r.1*tags T h+i,i,(reg T h r i).2)}
          else (0 : Multiset (Buckets.Item T.kind))).map Prod.fst = _
        split <;> simp
      refine ⟨ih,by rw [at_i]; split <;> simp,Multiset.disjoint_left.mpr ?_⟩
      rw [all_map]
      intro a ha hb
      obtain ⟨i,hi,hx⟩ := all_mem.mp ha
      rw [at_i] at hx hb
      split at hx <;> split at hb <;> simp at hx hb
      omega
  exact aux _

theorem Legal.stock (u : Legal M s) {rate : ℕ → ℕ} (v : Fast T rate) (h : ℕ) :
    Buckets.Legal (M*tags T h) (tags T h) h (Index.stock T h s) := by
  constructor
  · intro a ha
    obtain ⟨r,hr,i,hi,_,rfl⟩ := stock_mem.mp ha
    exact ⟨Nat.lt_of_lt_of_le (addr_limit hi r.1) (Nat.mul_le_mul_right _ (u.good _ hr)),
      hi,(v.left.work h i hi r.2).1⟩
  · induction s using Multiset.induction_on with
    | empty => simp [Index.stock]
    | cons x s ih =>
      rw [Index.stock,Multiset.cons_bind,Multiset.map_add,Multiset.nodup_add]
      refine ⟨events_unique _ _ _,ih (u.shrink (Multiset.le_cons_self _ _)),
        Multiset.disjoint_left.mpr ?_⟩
      intro a ha hb
      obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨r,hr,eq⟩ := Multiset.mem_map.mp hb
      obtain ⟨i,hi,_,rfl⟩ := event_mem.mp hl
      obtain ⟨y,hy,j,hj,_,rfl⟩ := stock_mem.mp hr
      have e : y.1 = x.1 := (addr_unique hj hi eq).1
      have nd := u.distinct
      rw [Multiset.map_cons,Multiset.nodup_cons] at nd
      exact nd.1 (Multiset.mem_map.mpr ⟨y,hy,e⟩)

end GMP.Queries.Keys.Index
