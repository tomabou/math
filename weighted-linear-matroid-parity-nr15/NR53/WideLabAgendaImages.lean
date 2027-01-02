import NR53.WideLabAgendaOrder

/-! General endpoint facts for a table reconstructed from a bit vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Agenda
open Finset Matrix Skew Branched Columns
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
variable {x : Files} {a : Plan}
open Pack Postorder.Split Contacts.Remap.Runs
local notation "pt" => Postorder.Split.cut
variable {α β : Strip} {d v : Table} {L : Layout}
variable {μ : Strip} {q i : ℕ}
variable {f : Mem Bool}

theorem emptyKey (s : Stops n f) : Blocks n (fun _ => 0) (parts n f) :=
  Pack.blocks s (fun _ _ _ => rfl)

theorem position (y : Blocks n (fun _ => 0) d) (h : k < d.1) :
    pt d k + len d k = tip d k := by
  have := y.step k h
  rw [len,tip]
  omega

theorem forced (s : Stops n f) (h : k < (parts n f).1) (u : i+1 = pt (parts n f) k) :
    f i = true := by
  cases k with
  | zero => rw [Pack.head] at u;omega
  | succ k =>
    have v := Nat.lt_of_succ_lt h
    have p := (emptyKey s).next v
    have e : i = tip (parts n f) k := by omega
    rw [e]
    exact (Pack.stop_hit v).2

theorem edge_when (s : Stops n f) (h : k < (parts n f).1)
    (e : t ≤ len (parts n f) k) :
    f (pt (parts n f) k+t) = true ↔ t = len (parts n f) k := by
  have a := position (emptyKey s) h
  rcases e.eq_or_lt with rfl|q
  · rw [a,(Pack.stop_hit h).2]
    simp
  rw [Pack.within h (Nat.le_add_right _ _) (by omega)]
  simp [q.ne]

def Lane (α β μ : Strip) (b : ℕ) :=
  (μ = α ∧ b = 0) ∨ (μ = β ∧ b = α.count)

theorem Lane.bits (w : Lane α β μ b) (h : k < μ.count) :
    priorBit α β (b+k) = μ.boundary k := by
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [priorBit,h]
  simp [priorBit,not_lt.mpr (Nat.le_add_right _ _)]

theorem Lane.inside (w : Lane α β μ b) (v : Routing L α β) (h : k < μ.count) :
    b+k < L.total := by
  rw [v.length]
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem lane (v : Routing L α β) (h : k < L.total) :
    ∃ μ b i, Lane α β μ b ∧ i < μ.count ∧ k = b+i := by
  by_cases u : k < α.count
  · exact ⟨α,0,k,.inl ⟨rfl,rfl⟩,u,by omega⟩
  rw [v.length] at h
  exact ⟨β,α.count,k-α.count,.inr ⟨rfl,rfl⟩,by omega,by omega⟩

theorem Lane.stops (w : Lane α β μ b) (u : Stops α.count α.boundary)
    (z : Stops β.count β.boundary) : Stops μ.count μ.boundary := by
  rcases w with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption

end

/-! Inside one interval the scatter map is a translation, even when a neighboring interval is transplanted elsewhere. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w₀ : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
variable {x : Files} {a : Plan}
open Pack Postorder.Split Contacts.Remap.Runs
local notation "pt" => Postorder.Split.cut
variable {α β : Strip} {d : Table} {L : Layout}
variable {μ : Strip} {q i : ℕ}
variable (v : Routing L α β) (w : Lane α β μ b)
    (s : Stops μ.count μ.boundary) (h : k < μ.table.1)

include v w s h

theorem span_length (y : t ≤ len μ.table k) : pt μ.table k+t < μ.count := by
  exact (Nat.add_le_add_left y _).trans_lt
    ((position (emptyKey s) h).trans_lt ((emptyKey s).room h))

theorem successive (y : t ≤ len μ.table k) :
    L.dest (b+(pt μ.table k+t)) = L.dest (b+pt μ.table k)+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have p := Nat.le_of_succ_le y
    have g := span_length v w s h p
    have f : μ.boundary (pt μ.table k+t) = false :=
      Bool.eq_false_iff.mpr (fun r => (show t ≠ len μ.table k from Nat.ne_of_lt y)
        ((edge_when s h p).mp r))
    have a := (v.next _ (w.inside v g) ((w.bits g).trans f)).2
    rw [← Nat.add_assoc (pt μ.table k) t 1,← Nat.add_assoc b _ 1,a,ih p,Nat.add_assoc]

theorem pullBit (y : t ≤ len μ.table k) :
    edgeBit L α β (L.dest (b+pt μ.table k)+t) = true ↔ t = len μ.table k := by
  have q := span_length v w s h y
  rw [← successive v w s h y,v.edge (w.inside v q),w.bits q]
  exact edge_when s h y

theorem at_head (d : q < (combined L α β).1)
    (e : L.dest (b+i) = pt (combined L α β) q)
    (l : pt μ.table k ≤ i) (u : i < pt μ.table (k+1)) :
    pt μ.table k = i := by
  have g := emptyKey s
  by_contra b'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have c : i < μ.count := by
    have a : pt μ.table (k+1) ≤ μ.count := g.upper h
    omega
  have a₀ : i < tip μ.table k := by
    have p : tip μ.table k + 1 = pt μ.table (k+1) := g.next h
    omega
  have f : μ.boundary i = false := Pack.within (i:=i) h (by change pt μ.table k ≤ i;omega) a₀
  have z := (w.bits c).trans f
  have t := v.next _ (w.inside v c) z
  have a : edgeBit L α β (L.dest (b+i)) = true :=
    forced v.stops d (by rw [← t.2,Nat.add_assoc];exact e)
  exact Bool.false_ne_true (((v.edge (w.inside v c)).trans z).symm.trans a)

end

/-! Every new interval has one old source and exactly the same length, including its last slot. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
variable {x : Files} {a : Plan}
open Pack Postorder.Split Contacts.Remap.Runs
local notation "pt" => Postorder.Split.cut
variable {α β : Strip} {d v : Table} {L : Layout}
variable {μ : Strip} {q i : ℕ}

structure Mapped (L : Layout) (α β μ : Strip) (b k q : ℕ) : Prop where
  original : Lane α β μ b
  valid : k < μ.table.1
  output : q < (combined L α β).1
  size : len (combined L α β) q = len μ.table k
  address : ∀ t ≤ len μ.table k,
    L.dest (b+(pt μ.table k+t)) = pt (combined L α β) q+t
  inverse : ∀ t ≤ len μ.table k,
    L.origin (pt (combined L α β) q+t) = b+(pt μ.table k+t)

variable (v₀ : Routing L α β)
include v₀
theorem Routing.mapped (u : Stops α.count α.boundary) (z : Stops β.count β.boundary)
    (d : q < (combined L α β).1) :
    ∃ μ b k, Mapped L α β μ b k q := by
  have r := emptyKey v₀.stops
  have a : pt (combined L α β) q < L.total :=
    (r.step q d).trans_le (r.upper d)
  obtain ⟨t,p⟩ := v₀.fromAt _ a
  obtain ⟨μ,b,i,w,y,e⟩ := lane v₀ t
  let s := w.stops u z
  obtain ⟨k,h,l,c⟩ := (emptyKey s).inside y
  rw [e] at p
  obtain rfl := at_head v₀ w s h d p l c
  have g (j) (m : j ≤ len μ.table k) :
      L.dest (b+(pt μ.table k+j)) = pt (combined L α β) q+j := by
    rw [successive v₀ w s h m,p]
  refine ⟨μ,b,k,w,h,d,?_,g,fun j m => ?_⟩
  · have eq (j) (m : j ≤ len μ.table k) (n : j ≤ len (combined L α β) q) :
        j = len μ.table k ↔ j = len (combined L α β) q := by
      have a := pullBit v₀ w s h m
      rw [p] at a
      exact a.symm.trans (edge_when v₀.stops d n)
    rcases le_total (len (combined L α β) q) (len μ.table k) with y|y
    · exact (eq _ y le_rfl).mpr rfl
    · exact ((eq _ le_rfl y).mp rfl).symm
  rw [← g j m]
  exact (v₀.toAt _ (w.inside v₀ (span_length v₀ w s h m))).2

end

end NR53.Wedge.Spin.Deferred.Ledger.Agenda
