import NR53.WideLabColumnsDoors
import NR53.WideLabQuireFlat
import NR53.WideLabTrialBorders

/-! Scan only header fields for first and last occurrences. Each cut needs two full passes over old headers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Agenda
section
open Finset Matrix Front Skew Branched Columns
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}

def seek (f : Mem Bool) (n : ℕ) :=
  scan n fun i j => if f i && decide (j = n) then i else j
def finish (f : Mem Bool) :=
  scan 0 fun i j => if f i then i+1 else j

def FirstHit (f : Mem Bool) (n k : ℕ) :=
  k ≤ n ∧ (k < n → f k = true) ∧ ∀ i < n, f i = true → k ≤ i

theorem seek_steps (f : Mem Bool) (w : t ≤ n) :
    let a := seek f n t
    (a = n ∨ a < t ∧ f a = true) ∧ ∀ i < t, f i = true → a ≤ i := by
  induction t with
  | zero => exact ⟨.inl rfl,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    let a := seek f n t
    obtain ⟨b,c⟩ := ih (by omega)
    dsimp only
    rw [show seek f n (t+1) = (if f t && decide (a=n) then t else a) from rfl]
    by_cases h : f t && decide (a=n)
    · obtain ⟨u,z⟩ := Bool.and_eq_true_iff.mp h
      have e := of_decide_eq_true z
      rw [ite_eq_left h]
      exact ⟨.inr ⟨Nat.lt_succ_self _,u⟩,fun i y v => by
        by_contra! h₀
        have k : a ≤ i := c i h₀ v
        omega⟩
    rw [ite_eq_right h]
    refine ⟨b.imp_right (fun t => ⟨t.1.trans (Nat.lt_succ_self _),t.2⟩),?_⟩
    intro i y v
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ y) with e|rfl
    · exact c _ e v
    rcases b with p|p
    · exact (h (Bool.and_eq_true_iff.mpr ⟨v,decide_eq_true p⟩)).elim
    exact p.1.le

theorem seek_ok (f : Mem Bool) (n : ℕ) : FirstHit f n (seek f n n) := by
  obtain ⟨p,q⟩ := seek_steps f (le_refl n)
  exact ⟨p.elim le_of_eq (fun h => h.1.le),fun h => (p.resolve_left h.ne).2,q⟩

theorem finish_ok (f : Mem Bool) (n : ℕ) :
    (finish f n = 0 ∨ ∃ i < n, f i = true ∧ finish f n = i+1) ∧
    ∀ i < n, f i = true → i < finish f n := by
  induction n with
  | zero => exact ⟨.inl rfl,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    rw [finish,scan]
    split
    next h => exact ⟨.inr ⟨_,Nat.lt_succ_self _,h,rfl⟩,fun _ h _ => h⟩
    next h =>
      refine ⟨ih.1.imp_right ?_,fun i w f => ih.2 i ?_ f⟩
      · rintro ⟨i,x,f,y⟩
        exact ⟨i,by omega,f,y⟩
      exact lt_of_le_of_ne (Nat.le_of_lt_succ w) (fun p => h (p ▸ f))

theorem scanned (f : Mem Bool) (u : b < n)
    (l : j ≤ b) (v : ∀ k < n, f k = true ↔ j ≤ k ∧ k ≤ b) :
    seek f n n = j ∧ finish f n = b+1 := by
  have a := seek_ok f n
  have y := a.2.2 j (by omega) ((v _ (by omega)).mpr ⟨le_rfl,l⟩)
  have z := ((v _ (y.trans_lt (l.trans_lt u))).mp (a.2.1 (by omega))).1
  obtain ⟨r,c⟩ := finish_ok f n
  have q := c b u ((v _ u).mpr ⟨l,le_rfl⟩)
  rcases r with h|⟨k,w,t,r⟩
  · omega
  have := (v _ w).mp t
  omega

end

/-! The header-only plan knows neither a field nor a logical virtual leaf index. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door₀ base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}

abbrev Headers := ℕ × Mem Replace.Directive
abbrev Files := (Headers × Headers) × Ids × Mem ℕ × Mem ℕ
abbrev Slip := ℕ × ℕ × ℕ
abbrev Plan := Ids × Mem Slip

namespace Files
variable (x : Files)
abbrev high := x.1.1
abbrev low := x.1.2
abbrev list := x.2.1
abbrev party := x.2.2.1
abbrev current := x.2.2.2
def belongs (g o : ℕ) := decide (x.party (x.low.2 o).1 = g)
def near (g o : ℕ) := (x.high.2 o).2.2.2.2 (x.current g)
def read (g : ℕ) : Slip :=
  (seek (x.belongs g) x.low.1 x.low.1,finish (x.belongs g) x.low.1,
   seek (x.near g) x.high.1 x.high.1)
def plan : Plan := (x.list,index x.list (0,0,0) x.read)
def door (g : ℕ) := (x.read g).2.2
end Files
namespace Plan
variable (a : Plan)
abbrev list := a.1
def key (i : ℕ) := a.1.2 i
def lo (g : ℕ) := (a.2 g).1
def hi (g : ℕ) := (a.2 g).2.1
def last (g : ℕ) := a.hi g - 1
def door (g : ℕ) := (a.2 g).2.2
def size (g : ℕ) := a.hi g - a.lo g
def ends : Ids := (a.1.1,tab 0 a.1.1 fun i => a.last (a.key i))
end Plan

structure Source (x : Files) (B : Base V n) (γ : V → Spin.Structure (Fin n))
    (j₁ : V → Fin m) (κ ω : Replace.Packet F) (base : V → ℕ) : Prop where
  high : x.high = (κ.1,κ.2.1.2)
  low : x.low = (ω.1,ω.2.1.2)
  names : NR53.Names x.list B.rank
  current : ∀ g, x.current (B.rank g) = (j₁ g).val
  ends : Ends B γ ω x.party base
  seen : ∀ i < ω.1, ∃ g, x.party (ω.2.1.2 i).1 = B.rank g

structure Record (a : Plan) (B : Base V n) (γ : V → Spin.Structure (Fin n))
    (base door : V → ℕ) : Prop where
  names : NR53.Names a.list B.rank
  lo : ∀ g, a.lo (B.rank g) = base g
  hi : ∀ g, a.hi (B.rank g) = base g + (γ g).nodes + 1
  openAt : ∀ g, a.door (B.rank g) = door g

end

/-! The executable plan realizes the first usable upper occurrence and the entire lower interval for each virtual leaf. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
variable {x : Files} {a : Plan}
variable (v : Source x B γ j₁ κ ω base)

include v

theorem Source.first : First (orderTag m κ) j₁ (x.door ∘ B.rank) := by
  intro g
  have h : x.high.1 = κ.1 := congrArg Prod.fst v.high
  have t (o) : x.near (B.rank g) o = true ↔ (orderTag m κ).zone o (j₁ g) := by
    rw [Files.near,v.current,v.high]
    rfl
  have p := seek_ok (x.near (B.rank g)) x.high.1
  rw [h] at p
  simp only [Function.comp_apply,Files.door,Files.read,h]
  exact ⟨p.1,fun u => (t _).mp (p.2.1 u),fun i u e => p.2.2 _ u ((t i).mpr e)⟩

theorem Source.data (g : V) :
    x.plan.2 (B.rank g) = (base g,base g + (γ g).nodes + 1,x.door (B.rank g)) := by
  have b : x.low.1 = ω.1 := congrArg Prod.fst v.low
  have m := v.ends g
  have h := scanned (x.belongs (B.rank g)) m.1 (Nat.le_add_right _ _) (fun i u => by
    simp only [Files.belongs,v.low,decide_eq_true_eq]
    exact m.2 _ u)
  dsimp only [Files.plan,index]
  rw [steps_at _ _ _ _ _ (v.names.member g)]
  simp only [Files.door,Files.read,b,h.1,h.2]

theorem Source.record : Record x.plan B γ base (x.door ∘ B.rank) := by
  refine ⟨v.names,fun g => ?_,fun g => ?_,fun g => ?_⟩
  · rw [Plan.lo,v.data]
  · rw [Plan.hi,v.data]
  · rw [Plan.door,v.data];rfl

omit v in
theorem Record.size (q : Record a B γ base door) (g : V) :
    a.size (B.rank g) = Columns.size γ g := by
  rw [Plan.size,q.lo,q.hi,Columns.size]
  omega

omit v in
theorem Record.last (q : Record a B γ base door) (g : V) :
    a.last (B.rank g) = base g + (γ g).nodes := by
  rw [Plan.last,q.hi]
  rfl

omit v in
theorem Record.ends (q : Record a B γ base door) :
    NR53.Names a.ends (fun g => base g+(γ g).nodes) := by
  obtain ⟨e,w⟩ := q.names
  have z : ∀ i : Fin a.list.1, base (e i) + (γ (e i)).nodes =
      tab 0 a.list.1 (fun k => a.last (a.key k)) i.val := by
    intro i
    rw [tab_in _ _ i.isLt,← q.last]
    exact congrArg a.last (w i)
  exact ⟨e,z⟩

end

end

/-! The two offset computations use the same summation primitive over the cut list. -/
section
open Finset Matrix Skew Branched Columns
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
variable {x : Files} {a : Plan}

def amount (a : Plan) (f : Mem Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if f (a.key i) then a.size (a.key i) else 0

theorem as_scan (a : Plan) (f : Mem Bool) (n : ℕ) :
    amount a f n = scan 0
      (fun i s => s + if f (a.key i) then a.size (a.key i) else 0) n := by
  induction n with
  | zero => simp [amount,scan]
  | succ n ih => rw [scan,← ih,amount,amount,sum_range_succ]

def before (a : Plan) (p : ℕ) := p + amount a (fun j => decide (a.door j < p)) a.list.1
def place (a : Plan) (p : ℕ) :=
  before a p + amount a (fun j => decide (a.door j = p)) a.list.1
def inside (a : Plan) (g : ℕ) := before a (a.door g) +
  amount a (fun j => decide (a.door j = a.door g) && decide (j < g)) a.list.1

variable (q : Record a B γ base door)
include q

theorem Record.amounts (f : Mem Bool) :
    amount a f a.list.1 = ∑ g with f (B.rank g), Columns.size γ g := by
  obtain ⟨e,u⟩ := q.names
  rw [amount,sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun i => if f (a.key i) then a.size (a.key i) else 0),
    ← Equiv.sum_comp e (fun g => if f (B.rank g) then Columns.size γ g else 0)]
  apply sum_congr rfl
  intro i _
  rw [← q.size]
  exact congrArg (fun j => if f j then a.size j else 0) (u i).symm

theorem Record.before_eq (i : ℕ) : before a i = Columns.start γ door i := by
  simp only [before,Columns.start,q.amounts,q.openAt,decide_eq_true_eq]

theorem Record.place_eq (i : ℕ) : place a i = post γ door i := by
  simp only [place,post,q.before_eq,q.amounts,q.openAt,decide_eq_true_eq]

theorem Record.inset_eq (g : V) : inside a (B.rank g) = inset γ door B.rank g := by
  simp only [inside,inset,q.before_eq,q.amounts,q.openAt,decide_eq_true_eq,Bool.and_eq_true]

end

end NR53.Wedge.Spin.Deferred.Ledger.Agenda
