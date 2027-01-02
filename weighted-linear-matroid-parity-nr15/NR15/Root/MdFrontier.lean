import NR15.Root.MdRipen
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut
/-- Remaining distance and required reserve stages below that distance. -/
abbrev Gauge := ℕ × ℕ
def step (x : Gauge) (l : ℤ) : Gauge :=
  if x.1 < l.toNat then (0,x.2-1) else (x.1-l.toNat,x.2)
def zero : Gauge := (0,0)
def wins (x : Gauge) (l : ℤ) := x.2 = 1 ∧ x.1 < l.toNat
instance (x : Gauge) (l : ℤ) : Decidable (wins x l) := by unfold wins; infer_instance
def shrink (x : Gauge) : Gauge := (x.1,x.2-1)
def room (x : Gauge) := x.1 + x.2
@[simp] theorem next_zero (l : ℤ) : step zero l = zero := by
  unfold step zero; split <;> simp
@[simp] theorem never (l : ℤ) : ¬ wins zero l := by simp [wins,zero]
theorem wins.next {x : Gauge} {l : ℤ} (t : wins x l) : step x l = zero := by
  rw [step,ite_eq_left t.2,t.1]; rfl
theorem decrease (x : Gauge) (l : ℤ) (h : 0 < x.2) (t : ¬ wins x l) :
    0 < (step x l).2 := by
  have d : x.1 < l.toNat → x.2 ≠ 1 := fun a b => t ⟨b,a⟩
  unfold step
  split <;> simp only <;> omega

theorem reduced (x : Gauge) (l : ℤ) (p : 0 < l) (e : 0 < x.2) :
    room (step x l) < room x := by
  unfold room step
  split <;> simp only <;> omega

/-- Each path ending at a previous virtual leaf has enough ordinary
ancestors. The number of ancestors allowed after the distance is used up
protects the construction against coinciding cuts on long intervals. -/
def Spacious : Gauge → Upper (Fin n) → Prop
  | _, .real _ => True
  | x, .cut .. => x = zero
  | x, .merge c d => Spacious x c ∧ Spacious x d
  | x, .rise l c => Spacious (step x l) c

def Reserve : Gauge → Upper (Fin n) → Prop
  | _, .real _ => True
  | x, .cut l _ => step x l = zero
  | x, .merge c d => Reserve x c ∧ Reserve x d
  | x, .rise l c => Reserve (step x l) c

def Deep (w : Set (Fin n) → Prop) (d : Upper (Fin n)) :=
  ∀ ⦃l β⦄, d.Site l β → w β.zone

def Upward (w : Set (Fin n) → Prop) :=
  ∀ ⦃L M : Set (Fin n)⦄, L ⊆ M → w L → w M

def headroom (w : Set (Fin n) → Prop) [DecidablePred w] : Upper (Fin n) → ℕ
  | .real _ => 0
  | .cut .. => 0
  | .merge c d => max (headroom w c) (headroom w d)
  | .rise l c => headroom w c + if w c.zone then 1 else 0

def Strict : Upper (Fin n) → Prop
  | .real _ => True
  | .cut .. => True
  | .merge c d => Strict c ∧ Strict d
  | .rise l c => 0 < l ∧ Strict c

variable {x : Gauge} {w : Set (Fin n) → Prop}

theorem strict (a : Upper.Build r₀ d θ π τ χ Q A₀) : Strict d := by
  induction a with
  | real | cut => trivial
  | merge _ _ _ u v => exact ⟨u,v⟩
  | raise _ p _ _ _ _ _ _ _ v => exact ⟨p,v⟩
  | adjust _ _ _ v => exact v

theorem naked (α : Spin.Structure (Fin n)) (x : Gauge) (w : Set (Fin n) → Prop) :
    Spacious x (raw α) ∧ Deep w (raw α) := by
  induction α generalizing x with
  | void | pair => exact ⟨trivial,fun _ _ h => False.elim h⟩
  | merge _ _ u v =>
    obtain ⟨a,c⟩ := u x
    obtain ⟨b,d⟩ := v x
    exact ⟨⟨a,b⟩,fun _ _ h => (show _ ∨ _ from h).elim (fun v => c v) (fun v => d v)⟩
  | stretchBy l _ u => exact u (step x l)

/-- A recursive split does not need to know the names of future cuts. -/
inductive Choice (w : Set (Fin n) → Prop) :
    Gauge → ℕ → Upper (Fin n) → Upper (Fin n) → Finset ℕ → Prop
  | real (x : Gauge) (o : ℕ) (β : Spin.Structure (Fin n)) :
    Choice w x o (.real β) (.real β) ∅
  | hold {o : ℕ} {l : ℤ} {d : Upper (Fin n)} {x : Gauge} (t : wins x l) (p : w d.zone) :
    Choice w x o (.cut l d.full) (.rise l d) {o+d.nodes}
  | merge {o : ℕ} {x : Gauge} {c d u v : Upper (Fin n)} {I J : Finset ℕ}
      (left : Choice w x o c d I) (right : Choice w x (o+d.nodes) u v J) :
    Choice w x o (.merge c u) (.merge d v) (I ∪ J)
  | rise {o : ℕ} {x : Gauge} {l : ℤ} {c d : Upper (Fin n)} {I : Finset ℕ}
      (miss : ¬(wins x l ∧ w d.zone)) (low : Choice w (step x l) o c d I) :
    Choice w x o (.rise l c) (.rise l d) I

variable {I J : Finset ℕ} {j : ℕ}

theorem Deep.out (u : Deep w d) (y : Upward w) (a : d.Site l β) :
    w d.zone := y (fun i m => d.hidden_subset (a.below m)) (u a)

theorem Choice.exists_split (u : Deep w d) (y : Upward w) (z : Spacious x d)
    (p : 0 < x.2 ∨ ¬ w d.zone) (o : ℕ) :
    ∃ c I, Choice w x o c d I := by
  induction d generalizing o x with
  | real β => exact ⟨_,_,.real x o β⟩
  | cut l β =>
    have a := u (l:=l) (β:=β) ⟨rfl,rfl⟩
    have t : x = zero := z
    subst x
    exact False.elim (p.elim (by simp [zero]) (fun v => v a))
  | merge c d h k =>
    obtain ⟨_,_,l⟩ := h (fun _ _ v => u (.inl v)) z.1
      (p.imp_right (fun f j => f (y Set.subset_union_left j))) o
    obtain ⟨_,_,r⟩ := k (fun _ _ v => u (.inr v)) z.2
      (p.imp_right (fun f j => f (y Set.subset_union_right j))) (o+c.nodes)
    exact ⟨_,_,.merge l r⟩
  | rise l d h =>
    by_cases a : wins x l ∧ w d.zone
    · exact ⟨_,_,.hold a.1 a.2⟩
    have r : 0 < (step x l).2 ∨ ¬ w d.zone := by
      by_cases b : w d.zone
      · have s := p.resolve_right (fun v => v b)
        have t : ¬ wins x l := fun k => a ⟨k,b⟩
        left
        exact decrease x l s t
      exact .inr b
    obtain ⟨_,_,v⟩ := h u z r o
    exact ⟨_,_,.rise a v⟩

namespace Choice
variable (u : Choice w x o c d I)
include u

theorem size (m : j ∈ I) : o ≤ j ∧ j < o+d.nodes := by
  induction u with
  | real => simp at m
  | hold => rw [mem_singleton.mp m]; simp [Upper.nodes]
  | merge _ _ a b =>
    rw [Upper.nodes]
    rcases mem_union.mp m with m|m
    · have := a m; omega
    have := b m; omega
  | rise _ _ a =>
    rw [Upper.nodes]
    have := a m
    omega

theorem full : c.full = d.full := by
  induction u with
  | real | hold => rfl
  | merge _ _ a b => rw [Upper.full,Upper.full,a,b]
  | rise _ _ a => rw [Upper.full,Upper.full,a]

theorem space : Reserve x c ∧ Deep w c := by
  induction u with
  | real => exact ⟨trivial,fun _ _ h => False.elim h⟩
  | hold f h =>
    refine ⟨f.next,?_⟩
    rintro l β ⟨rfl,rfl⟩
    exact h
  | merge _ _ a b => exact ⟨⟨a.1,b.1⟩,fun _ _ h => (show _ ∨ _ from h).elim (fun v => a.2 v) (fun v => b.2 v)⟩
  | rise h v a =>
    exact ⟨a.1,a.2⟩

theorem bound [DecidablePred w] (y : Upward w) (s : Strict d)
    (p : 0 < x.2 ∨ ¬ w d.zone) : headroom w c ≤ room x := by
  induction u with
  | real | hold => exact Nat.zero_le _
  | merge _ _ a b =>
    exact max_le (a s.1 (p.imp_right (fun f j => f (y Set.subset_union_left j))))
      (b s.2 (p.imp_right (fun f j => f (y Set.subset_union_right j))))
  | @rise o x l c d I a u h =>
    have t : w c.zone ↔ w d.zone := by rw [Upper.zone,Upper.zone,u.full]
    rw [headroom]
    by_cases k : w c.zone
    · have r : w d.zone := t.mp k
      have e : 0 < x.2 := p.resolve_right (fun f => f r)
      have f : 0 < (step x l).2 := by
        have q : ¬ wins x l := fun v => a ⟨v,r⟩
        exact decrease x l e q
      rw [if_pos k]
      exact (Nat.succ_le_succ (h s.2 (.inl f))).trans (reduced x l s.1 e)
    rw [if_neg k,Nat.add_zero]
    have m : room (step x l) ≤ room x := by unfold room step; split <;> simp only <;> omega
    exact (h s.2 (.inr (mt t.mpr k))).trans m

end Choice
end Cut
end NR53.Wedge.Spin.Deferred.Nested

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut

variable {I J : Finset ℕ} {j : ℕ} {x : Gauge} {w : Set (Fin n) → Prop}

/-- Read the subtree and duration attached to an absolute postorder index.
Values outside the interval may be arbitrary. -/
def cell (j : ℕ) : ℕ → Upper (Fin n) → Upper (Fin n) × ℤ
  | _, .real _ => (.real .void,0)
  | _, .cut .. => (.real .void,0)
  | o, .merge c d =>
    if j < o+c.nodes then cell j o c else cell j (o+c.nodes) d
  | o, .rise l c =>
    if j = o+c.nodes then (c,l) else cell j o c

def seats (slot : V → ℕ) (I : Finset ℕ) : Finset V :=
  univ.filter (fun g => slot g ∈ I)

@[simp] theorem seated : g ∈ seats slot I ↔ slot g ∈ I := by simp [seats]

theorem seat_union : seats slot (I ∪ J) = seats slot I ∪ seats slot J := by
  ext; simp

theorem seat_unique (p : Function.Injective slot) : seats slot {slot g} = {g} := by
  ext; simp [p.eq_iff]

theorem Choice.gather (u : Choice w x o c d I) (p : Function.Injective slot)
    (a : ∀ i ∈ I, ∃ g, slot g = i)
    (z : ∀ g, slot g ∈ I → cell (slot g) o d = (Γ g,time g)) :
    Gather Γ slot time o c d (seats slot I) := by
  induction u with
  | real x o β =>
    rw [show seats slot ∅ = ∅ from by ext; simp]
    exact .plain _
  | @hold o l d x t q =>
    obtain ⟨g,k⟩ := a (o+d.nodes) (mem_singleton_self _)
    have t := z g (mem_singleton.mpr k)
    rw [cell,if_pos k] at t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    rw [← k,seat_unique p]
    exact .freeze g k
  | @merge o x c d v e I J l r h k =>
    rw [seat_union]
    apply Gather.merge (h (fun i m => a i (mem_union_left _ m)) ?_)
      (k (fun i m => a i (mem_union_right _ m)) ?_)
    · apply Finset.disjoint_left.mpr
      intro g m n
      exact not_lt_of_ge (r.size (seated.mp n)).1 (l.size (seated.mp m)).2
    · intro g t
      have v := z g (mem_union_left _ t)
      rwa [cell,if_pos (l.size t).2] at v
    intro g t
    have v := z g (mem_union_right _ t)
    rwa [cell,if_neg (not_lt_of_ge (r.size t).1)] at v
  | rise _ v h =>
    refine .rise _ (h a ?_)
    intro g t
    have m := z g t
    rwa [cell,if_neg (v.size t).2.ne] at m

abbrev vertices (I : Finset ℕ) := {i // i ∈ I}
def position (I : Finset ℕ) (g : vertices I) := g.val
def tree (d : Upper (Fin n)) (I : Finset ℕ) (g : vertices I) :=
  (cell g.val 0 d).1
def wait (d : Upper (Fin n)) (I : Finset ℕ) (g : vertices I) :=
  (cell g.val 0 d).2

theorem Choice.canonical (u : Choice w x 0 c d I) :
    Gather (tree d I) (position I) (wait d I) 0 c d univ := by
  rw [show (univ : Finset (vertices I)) = seats (position I) I from by
    ext g; simp [position,g.property]]
  exact u.gather Subtype.val_injective (fun i m => ⟨⟨i,m⟩,rfl⟩) (fun _ _ => rfl)

theorem Choice.positive (u : Choice w x o c d I) (h : Strict d) (t : j ∈ I) :
    0 < (cell j o d).2 := by
  induction u with
  | real => simp at t
  | hold =>
    rw [cell,if_pos (mem_singleton.mp t)]
    exact h.1
  | merge l r u v =>
    rcases mem_union.mp t with m|m
    · rw [cell,if_pos (l.size m).2]
      exact u h.1 m
    rw [cell,if_neg (not_lt_of_ge (r.size m).1)]
    exact v h.2 m
  | rise a r v =>
    rw [cell,if_neg (r.size t).2.ne]
    exact v h.2 t

theorem Choice.chosen (u : Choice w x o c d I) (t : j ∈ I) :
    w (cell j o d).1.zone := by
  induction u with
  | real => simp at t
  | hold _ p =>
    rw [cell,if_pos (mem_singleton.mp t)]
    exact p
  | merge l r u v =>
    rcases mem_union.mp t with m|m
    · rw [cell,if_pos (l.size m).2]
      exact u m
    rw [cell,if_neg (not_lt_of_ge (r.size m).1)]
    exact v m
  | rise a r v =>
    rw [cell,if_neg (r.size t).2.ne]
    exact v t

end Cut
end NR53.Wedge.Spin.Deferred.Nested

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut

variable {I J : Finset ℕ} {j : ℕ} {x : Gauge} {w : Set (Fin n) → Prop}


abbrev ProbeState := Gauge × ℕ

def inspect (hit : Bool) (l : ℤ) (j : ℕ) (s : ProbeState) : ProbeState :=
  if hit then (step s.1 l,if wins s.1 l then j else s.2) else s

def visit (κ : Archive F (Fin n)) (i : Fin n) (j : ℕ) (s : ProbeState) :=
  inspect ((κ.flags j).2.2.2.2 (κ.axes i).val) ((κ.flags j).2.2.2.1) j s

def seek (κ : Archive F (Fin n)) (i : Fin n) (o : ℕ) : ℕ → ProbeState → ProbeState
  | 0, s => s
  | m+1, s => seek κ i o m (visit κ i (o+m) s)

variable {u v m k : ℕ} {a : Fin n} {s : ProbeState}

theorem seek_add :
    seek κ a o (u+v) s = seek κ a o u (seek κ a (o+u) v s) := by
  induction v generalizing s with
  | zero => rfl
  | succ v ih =>
    simp only [seek,Nat.add_assoc]
    exact ih

theorem seek_quiet (j : ℕ) : seek κ a o m (zero,j) = (zero,j) := by
  induction m with
  | zero => rfl
  | succ m h =>
    rw [seek]
    have t : visit κ a (o+m) (zero,j) = (zero,j) := by
      unfold visit inspect
      split <;> simp
    rw [t,h]

theorem seek_out {L : Set (Fin n)} (h : κ.Span o (o+m) L) (p : a ∉ L) :
    seek κ a o m s = s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [seek]
    have t : ¬ κ.zone (o+m) a := fun r =>
      p (h.inside _ (Nat.le_add_right _ _) (by omega) a r)
    have x : visit κ a (o+m) s = s := ite_eq_right t
    rw [x]
    exact ih ⟨fun b v q => h.inside b v (by omega),fun b v q => h.active b v (by omega),
      fun b c t u z => h.nested b c t u (by omega)⟩

def marker (κ : Archive F (Fin n)) (a : Fin n) (x : Gauge) (o m : ℕ) :=
  (seek κ a o m (x,κ.count)).2

def Spots (κ : Archive F (Fin n)) (w : Set (Fin n) → Prop) (I : Finset ℕ)
    (a : Fin n) (j : ℕ) :=
  (∀ i ∈ I, κ.zone i a → j = i) ∧
  (j ≠ κ.count → κ.zone j a ∧ (w {i | κ.zone j i} → j ∈ I))

theorem Spots.skip (t : I ⊆ J)
    (h : ∀ i ∈ J, i ∉ I → ¬ κ.zone i a)
    (p : Spots κ w I a j) : Spots κ w J a j := by
  constructor
  · intro i u v
    exact p.1 _ (Classical.byContradiction fun f => h i u f v) v
  intro y
  exact ⟨(p.2 y).1,fun f => t ((p.2 y).2 f)⟩

theorem Choice.absent (u : Choice w zero o c d I) : I = ∅ := by
  generalize hk : zero = x at u
  induction u with
  | real => rfl
  | hold h => simp [← hk] at h
  | merge _ _ l r => rw [l hk,r hk,union_empty]
  | rise h t a => rw [a (by simp [← hk])]

theorem Choice.detect (u : Choice w x o c d I) (r : Ripe d)
    (q : Upper.Kept κ.Known true o d θ π τ χ Q A₀)
    (odd : ∀ i, χ i % 2 = 1) (a : Fin n) :
    Spots κ w I a (marker κ a x o d.nodes) := by
  induction u generalizing τ Q A₀ with
  | real x o β =>
    have t : (Upper.real β).nodes = 0 := r
    simp [Spots,marker,t,seek]
  | @hold o l d x t₀ z =>
    obtain ⟨ticket,b,_⟩ := (peak odd q).lock
    obtain ⟨_,_,_,_,_,p,_,_,_,_,_,_,_,_,_,e,_⟩ := b
    by_cases m : κ.zone (o+d.nodes) a
    · have t : visit κ a (o+d.nodes) (x,κ.count) = (zero,o+d.nodes) := by
        unfold visit inspect
        rw [ite_eq_left (show (κ.flags (o+d.nodes)).2.2.2.2 (κ.axes a).val = true from m),e.time]
        simp only [t₀.next,ite_eq_left t₀]
      simp only [Spots,marker,Upper.nodes,seek,t,seek_quiet,mem_singleton]
      exact ⟨fun _ e _ => e.symm,fun _ => ⟨m,fun _ => trivial⟩⟩
    have e : marker κ a x o (Upper.rise l d).nodes = κ.count := by
      unfold marker
      rw [seek_out q.taped.span (show a ∉ (Upper.rise l d).zone from mt (e.area a).mpr m)]
    rw [e]
    simp [Spots,m]
  | @merge o x c d v b I J l m y z =>
    obtain ⟨P,R,G,H,p,h,e,_⟩ := fork q
    unfold marker
    rw [Upper.nodes,seek_add]
    by_cases t : a ∈ b.zone
    · have a₀ := Set.disjoint_left.mp e.symm t
      rw [seek_out p.taped.span a₀]
      refine Spots.skip subset_union_right (fun i u w => ?_) (z r.2 h)
      exact fun f => a₀ (p.taped.span.inside i
        (l.size ((mem_union.mp u).resolve_right w)).1 (l.size ((mem_union.mp u).resolve_right w)).2 _ f)
    rw [seek_out h.taped.span t]
    refine Spots.skip subset_union_left (fun i u w => ?_) (y r.1 p)
    exact fun f => t (h.taped.span.inside i
      (m.size ((mem_union.mp u).resolve_left w)).1 (m.size ((mem_union.mp u).resolve_left w)).2 _ f)
  | @rise o x l c d I n₀ u j =>
    obtain ⟨ticket,b,_⟩ := (peak odd q).lock
    obtain ⟨_,_,_,_,_,p,_,_,_,_,_,_,_,_,_,e,_⟩ := b
    by_cases t : a ∈ d.zone
    · have m : visit κ a (o+d.nodes) (x,κ.count) =
          (step x l,if wins x l then o+d.nodes else κ.count) := by
        unfold visit inspect
        rw [ite_eq_left (show (κ.flags (o+d.nodes)).2.2.2.2 (κ.axes a).val = true
          from (e.area a).mpr t),e.time]
      simp only [marker,Upper.nodes,seek,m]
      by_cases f : wins x l
      · have z : I = ∅ := Choice.absent (by rw [← f.next]; exact u)
        rw [ite_eq_left f,f.next,seek_quiet,z]
        refine ⟨by simp,fun _ => ⟨(e.area a).mpr t,fun w => (n₀ ⟨f,?_⟩).elim⟩⟩
        have v : {i | κ.zone (o+d.nodes) i} = d.zone := Set.ext e.area
        rwa [← v]
      rw [ite_eq_right f]
      exact j r p
    unfold marker
    rw [seek_out q.taped.span (show a ∉ (Upper.rise l d).zone from t)]
    refine ⟨fun i r h => (t (p.taped.span.inside i (u.size r).1 (u.size r).2 _ h)).elim,?_⟩
    simp

end Cut
end NR53.Wedge.Spin.Deferred.Nested

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut

variable {I J : Finset ℕ} {j : ℕ} {x : Gauge} {w : Set (Fin n) → Prop}


/-- A candidate slot can be found by scanning backward from a dark row.
Only after it has been found do we need its full, two-colour mass. -/
abbrev Lens (F : Type) := (ℕ × Gauge × ℕ × Mem Bool) × Replace.Packet F × Mem Bool

namespace Lens

variable (z : Lens F)
abbrev width := z.1.1
abbrev gauge := z.1.2.1
abbrev outer := z.1.2.2.1
abbrev protectedRows := z.1.2.2.2
abbrev tape := z.2.1
abbrev bits := z.2.2
abbrev rows := enumerate z.bits z.width
abbrev depth := z.tape.1
abbrev zone (j i : ℕ) := (z.tape.2.1.2 j).2.2.2.2 i
abbrev length (j : ℕ) := (z.tape.2.1.2 j).2.2.2.1
abbrev pivot (j : ℕ) := (z.tape.2.1.2 j).1

def shadow : Lens F := (z.1,(z.tape.1,z.tape.2.1,fun _ _ => 0),z.bits)

def push (i k : ℕ) (s : ProbeState) := inspect (z.zone k i) (z.length k) k s

def run (i : ℕ) (s : ProbeState) (m : ℕ) :=
  scan s (fun j u => z.push i (z.depth-1-j) u) m

def propose (i : ℕ) := (z.run i (z.gauge,z.depth) z.depth).2
def votes (flags : Mem Bool) :=
  tab z.depth z.rows.1 (fun b =>
    let k := z.propose (z.rows.2 b)
    if decide (k < z.depth) && flags k then k else z.depth)

def write (votes : Mem ℕ) (i : ℕ) (b : ℕ) (j : ℕ) :=
  if decide (votes b < z.depth) && z.zone (votes b) i then votes b else j
def nearest (flags : Mem Bool) (i : ℕ) :=
  scan z.depth (z.write (z.votes flags) i) z.rows.1

def near (flags : Mem Bool) := tab z.depth z.width (z.nearest flags)

variable {z : Lens F} {flags : Mem Bool} {m₀ : ℕ} {a : Fin n}

theorem run_eq (z : Lens F) (a : Fin n) (m : ℕ) (s : ProbeState) (e : m ≤ z.depth) :
    z.run a.val s m = seek (orderTag n z.tape) a (z.depth-m) m s := by
  induction m with
  | zero => rfl
  | succ m h =>
    have v := h (Nat.le_of_succ_le e)
    unfold run at v ⊢
    rw [scan,v]
    have u := seek_add (κ:=orderTag n z.tape) (a:=a) (o:=z.depth-(m+1)) (u:=1) (v:=m) (s:=s)
    rw [Nat.add_comm 1 m, show z.depth - (m+1)+1 = z.depth - m by omega] at u
    rw [u,seek,seek,show z.depth -1 -m = z.depth - (m+1) by omega]
    rfl

theorem proposal (z : Lens F) (a : Fin n) :
    z.propose a.val = marker (orderTag n z.tape) a z.gauge 0 z.depth := by
  simp only [propose,run_eq z a z.depth _ le_rfl,Nat.sub_self]
  rfl

structure Sight (n : ℕ) (z : Lens F) (I : Finset ℕ) (w : Set (Fin n) → Prop)
    (flags : Mem Bool) : Prop where
  size : z.width = n
  narrow : ∀ j ∈ I, j < z.depth
  heavy : ∀ j ∈ I, w { i : Fin n | z.zone j i.val }
  black : ∀ j ∈ I, ∃ i : Fin n, z.zone j i.val = true ∧ z.bits i.val = true
  answer : ∀ i : Fin n, Spots (orderTag n z.tape) w I i (z.propose i.val)
  check : ∀ j < z.depth, flags j = true ↔ w { i : Fin n | z.zone j i.val }
  separate : ∀ j ∈ I, ∀ k ∈ I, ∀ i : Fin n,
    z.zone j i.val = true → z.zone k i.val = true → j = k

namespace Sight
variable (s : Sight n z I w flags)
include s

theorem preserves (k : ℕ) (t : k < z.rows.1) :
    z.votes flags k = z.depth ∨ z.votes flags k ∈ I := by
  obtain ⟨h,p⟩ := (enumerate_spec z.bits z.width).valid _ t
  let i : Fin n := ⟨z.rows.2 k,h.trans_eq s.size⟩
  rw [votes,tab_in _ _ t]
  dsimp only
  split
  next u =>
    rw [Bool.and_eq_true] at u
    obtain ⟨l,y⟩ := u
    have b : z.propose i.val < z.depth := of_decide_eq_true l
    exact Or.inr (((s.answer i).2 b.ne).2 ((s.check _ b).mp y))
  exact Or.inl rfl

theorem listed (t : j ∈ I) : ∃ k < z.rows.1, z.votes flags k = j := by
  obtain ⟨i,h,b⟩ := s.black j t
  obtain ⟨k,u,e⟩ := (enumerate_spec z.bits z.width).all _ (i.isLt.trans_eq s.size.symm) b
  have p : z.propose i.val = j := (s.answer i).1 j t h
  have l := s.narrow j t
  refine ⟨k,u,?_⟩
  rw [votes,tab_in _ _ u]
  simp only [rows,e,p,decide_eq_true l,(s.check _ l).mpr (s.heavy j t)]
  rfl

theorem quiet (e : m₀ ≤ z.rows.1)
    (t : ∀ j ∈ I, ¬ z.zone j a.val = true) :
    scan z.depth (z.write (z.votes flags) a.val) m₀ = z.depth := by
  induction m₀ with
  | zero => rfl
  | succ k h =>
    rw [scan,write,h (Nat.le_of_succ_le e)]
    rcases s.preserves k e with r|r
    · simp [r]
    simp [t _ r]

theorem active (e : m₀ ≤ z.rows.1)
    (p : j ∈ I) (b : z.zone j a.val = true)
    (l : ∃ k < m₀, z.votes flags k = j) :
    scan z.depth (z.write (z.votes flags) a.val) m₀ = j := by
  induction m₀ with
  | zero => simp at l
  | succ k h =>
    rw [scan,write]
    split
    next t =>
      rw [Bool.and_eq_true] at t
      obtain ⟨m,u⟩ := t
      have v := s.preserves k e
      exact s.separate _ (v.resolve_left (of_decide_eq_true m).ne) _ p a u b
    next t =>
      apply h (Nat.le_of_succ_le e)
      obtain ⟨i,w,f⟩ := l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with v|rfl
      · exact ⟨_,v,f⟩
      exact False.elim (t (by simp [f,b,s.narrow j p]))

theorem matching (a : Fin n) (p : j ∈ I) :
    z.near flags a.val = j ↔ z.zone j a.val = true := by
  by_cases q : ∃ k ∈ I, z.zone k a.val = true
  · obtain ⟨k,e,t⟩ := q
    have y := s.active (a:=a) le_rfl e t (s.listed e)
    rw [near,tab_in _ _ (a.isLt.trans_eq s.size.symm),nearest,y]
    exact ⟨fun g => g ▸ t,fun v => s.separate _ e _ p a t v⟩
  have y := s.quiet (a:=a) le_rfl (fun i h u => q ⟨i,h,u⟩)
  rw [near,tab_in _ _ (a.isLt.trans_eq s.size.symm),nearest,y]
  exact iff_of_false (s.narrow _ p).ne' (fun u => q ⟨j,p,u⟩)

theorem clear (a : Fin n) (q : ∀ k ∈ I, ¬ z.zone k a.val = true) :
    z.near flags a.val = z.depth := by
  rw [near,tab_in _ _ (a.isLt.trans_eq s.size.symm)]
  exact s.quiet le_rfl q

end Sight
end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut

variable {I J : Finset ℕ} {j : ℕ} {x : Gauge} {w : Set (Fin n) → Prop}


open Lens

/-- Increase all masses by a common multiple to work over natural numbers.
The first parameter is the dark increment, the second is present on every
axis, and the third is the threshold. -/
abbrev Size := ℕ × ℕ × ℕ

def flavor (u : Size) (b : Bool) : ℕ := if b then u.1 + u.2.1 else u.2.1
def mass (u : Size) (b : Fin n → Bool) (L : Set (Fin n)) :=
  ∑ i, if i ∈ L then flavor u (b i) else 0
def big (u : Size) (b : Fin n → Bool) (L : Set (Fin n)) :=
  u.2.2 < mass u b L ∧ ∃ i ∈ L, b i = true

variable {r : Size} {b : Fin n → Bool} {L S : Set (Fin n)}

theorem upward (r : Size) (b : Fin n → Bool) : Upward (big r b) := by
  intro L S t a
  obtain ⟨e,i,h,v⟩ := a
  refine ⟨lt_of_lt_of_le e ?_,i,t h,v⟩
  refine sum_le_sum (fun i _ => ?_)
  by_cases u : i ∈ L
  · rw [ite_eq_left u,ite_eq_left (t u)]
  rw [ite_eq_right u]
  exact Nat.zero_le _

theorem mass_bound (r : Size) (b : Fin n → Bool)
    (s : V → Set (Fin n)) (e : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (t : ∀ i, big r b (s i)) :
    Fintype.card V * (r.2.2+1) ≤ mass r b Set.univ := by
  have a : Fintype.card V * (r.2.2+1) ≤ ∑ j, mass r b (s j) := by
    have y : (∑ _i : V, (r.2.2+1)) ≤ ∑ j, mass r b (s j) := sum_le_sum fun i _ => (t i).1
    simpa only [sum_const,card_univ,smul_eq_mul] using y
  apply a.trans
  simp only [mass,Set.mem_univ,ite_true]
  rw [sum_comm]
  refine sum_le_sum (fun i _ => ?_)
  by_cases z : ∃ j, i ∈ s j
  · obtain ⟨j,m⟩ := z
    rw [sum_eq_single_of_mem j (mem_univ _),ite_eq_left m]
    exact fun k _ h => ite_eq_right (Set.disjoint_left.mp (e _ _ h.symm) m)
  simp [not_exists.mp z]

namespace Lens

def add (z : Lens F) (r : Size) (k i : ℕ) (v : ℕ × Bool) : ℕ × Bool :=
  if z.zone k i then (v.1+flavor r (z.bits i),v.2 || z.bits i) else v

def weigh (z : Lens F) (r : Size) (k : ℕ) :=
  scan (0,false) (z.add r k) z.width

def judge (z : Lens F) (r : Size) (k : ℕ) :=
  decide (r.2.2 < (z.weigh r k).1) && (z.weigh r k).2

def tone (z : Lens F) (n : ℕ) (i : Fin n) := z.bits i.val

theorem measure (z : Lens F) (r : Size) (k m : ℕ) :
    let v := scan (0,false) (z.add r k) m
    v.1 = (∑ i ∈ range m, if z.zone k i then flavor r (z.bits i) else 0) ∧
    (v.2 = true ↔ ∃ i < m, z.zone k i = true ∧ z.bits i = true) := by
  induction m with
  | zero => simp [scan]
  | succ m h =>
    dsimp only at h ⊢
    rw [scan,sum_range_succ]
    have eq : (∃ i < m+1, z.zone k i = true ∧ z.bits i = true) ↔
        (∃ i < m, z.zone k i = true ∧ z.bits i = true) ∨
        z.zone k m = true ∧ z.bits m = true := by
      constructor
      · rintro ⟨i,t,e⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with y|rfl
        · exact Or.inl ⟨i,y,e⟩
        exact Or.inr e
      rintro (⟨i,t,e⟩|e)
      · exact ⟨i,t.trans (Nat.lt_succ_self _),e⟩
      exact ⟨m,Nat.lt_succ_self _,e⟩
    rw [eq]
    cases e : z.zone k m <;> simp [add,e,h.1,h.2]

theorem test (z : Lens F) (r : Size) (k : ℕ) (e : z.width = n) :
    z.judge r k = true ↔ big r (z.tone n) {i | z.zone k i.val} := by
  have h := z.measure r k n
  dsimp only at h
  unfold judge weigh
  rw [e,Bool.and_eq_true,decide_eq_true_eq,h.1,h.2,← Fin.sum_univ_eq_sum_range]
  unfold big mass tone
  refine and_congr ?_ ⟨fun ⟨i,t,m⟩ => ⟨⟨i,t⟩,m⟩,fun ⟨i,m⟩ => ⟨i.val,i.isLt,m⟩⟩
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : z.zone k i.val = true <;> simp [h]

/-- At an inner cut the ordinary size threshold rises, but an existing
frozen leaf must still be caught before we reach it. -/
def farSize (z : Lens F) (r : Size) : Size := (r.1,r.2.1,z.outer)

def meet (z : Lens F) (k m : ℕ) :=
  scan false (fun i flag => flag || (z.zone k i && z.protectedRows i)) m

def chooseSlot (z : Lens F) (r : Size) (k : ℕ) :=
  z.judge r k && (z.judge (z.farSize r) k || z.meet k z.width)

def selected (z : Lens F) (r : Size) (n : ℕ) (L : Set (Fin n)) :=
  big r (z.tone n) L ∧
  (big (z.farSize r) (z.tone n) L ∨ ∃ i ∈ L, z.protectedRows i.val = true)

theorem selected_up (z : Lens F) (r : Size) (n : ℕ) : Upward (z.selected r n) := by
  intro A B g o
  refine ⟨upward r _ g o.1,?_⟩
  rcases o.2 with h | ⟨i,j,k⟩
  · exact .inl (upward _ _ g h)
  · exact .inr ⟨i,g j,k⟩

theorem meet_iff (z : Lens F) (k m : ℕ) :
    z.meet k m = true ↔ ∃ i < m, z.zone k i = true ∧ z.protectedRows i = true := by
  induction m with
  | zero => simp [meet,scan]
  | succ m ih =>
    change (z.meet k m || (z.zone k m && z.protectedRows m)) = true ↔ _
    rw [Bool.or_eq_true,Bool.and_eq_true,ih]
    constructor
    · rintro (⟨i,h,g⟩|g)
      · exact ⟨i,h.trans (Nat.lt_succ_self _),g⟩
      · exact ⟨m,Nat.lt_succ_self _,g⟩
    · rintro ⟨i,h,g⟩
      by_cases e : i = m
      · subst i; exact .inr g
      exact .inl ⟨i,by omega,g⟩

theorem choose_iff (z : Lens F) (r : Size) (k : ℕ) (e : z.width = n) :
    z.chooseSlot r k = true ↔ z.selected r n {i | z.zone k i.val} := by
  rw [chooseSlot,Bool.and_eq_true,Bool.or_eq_true,z.test r k e,z.test _ k e,meet_iff,e]
  unfold selected
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact ⟨fun ⟨i,v,p,q⟩ => ⟨⟨i,v⟩,p,q⟩,fun ⟨i,p,q⟩ => ⟨i.val,i.isLt,p,q⟩⟩


end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut

variable {I J : Finset ℕ} {j : ℕ} {x : Gauge} {w : Set (Fin n) → Prop}


namespace Lens
abbrev Vote (F : Type) := Lens F × Size
def query (y : Vote F) := y.1.near (y.1.chooseSlot y.2)

variable {J : Type*} {Λ : J → ℝ}

theorem fixed_push : Fixed F (fun x : (Lens F × ℕ) × ℕ × ProbeState =>
    x.1.1.push x.1.2 x.2.1 x.2.2) := by
  have y : Fixed F (fun x : (Lens F × ℕ) × ℕ × ProbeState =>
      if x.1.1.zone x.2.1 x.1.2 then
        (step x.2.2.1 (x.1.1.length x.2.1),
          if decide (x.2.2.1.2 = 1) && decide (x.2.2.1.1 < (x.1.1.length x.2.1).toNat)
          then x.2.1 else x.2.2.2)
      else x.2.2) := by circuit
  apply y.congr
  intro x
  simp [push,inspect,wins]

theorem paid_propose (a : J → Lens F × ℕ) (t : Budget Λ)
    (m : ∀ i, ((a i).1.depth:ℝ) ≤ Λ i) :
    Paid F a (fun i => (a i).1.propose (a i).2) Λ := by
  let X := Lens F × ℕ
  have c : Fixed F (fun x : X => x.1.depth) := by circuit
  have s : Fixed F (fun x : X => (x.1.gauge,x.1.depth)) := by circuit
  have p : Fixed F (fun y : (X × ℕ) × ProbeState =>
      (y.1.1,y.1.1.1.depth-1-y.1.2,y.2)) := by circuit
  exact (c.payScan s (p.seq fixed_push) a t m).snd

theorem paid_judge (a : J → Vote F × ℕ) (t : Budget Λ)
    (m : ∀ i, ((a i).1.1.width:ℝ) ≤ Λ i) :
    Paid F a (fun i => (a i).1.1.judge (a i).1.2 (a i).2) Λ := by
  let X := Vote F × ℕ
  have c : Fixed F (fun x : X => x.1.1.width) := by circuit
  have s : Fixed F (fun x : X => ((0:ℕ),false)) := by circuit
  have k : Fixed F (fun y : (X × ℕ) × ℕ × Bool =>
      y.1.1.1.1.add y.1.1.1.2 y.1.1.2 y.1.2 y.2) := by circuit
  have b := c.payScan s k a t m
  have d : Fixed F (fun y : X × ℕ × Bool => decide (y.1.1.2.2.2 < y.2.1) && y.2.2) := by circuit
  exact (Paid.input.pair b).thenFixed d t

def stretch (z : Lens F) := (z.width:ℝ)+z.depth+1
def money (z : Lens F) := z.stretch * (z.rows.1+1)
theorem stretch_one (z : Lens F) : 1 ≤ z.stretch := le_add_of_nonneg_left (by positivity)
theorem width_ok (z : Lens F) : (z.width:ℝ) ≤ z.stretch :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
theorem depth_ok (z : Lens F) : (z.depth:ℝ) ≤ z.stretch :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
theorem money_high (z : Lens F) : z.stretch ≤ z.money :=
  le_mul_of_one_le_right (by have := z.stretch_one; linarith) (le_add_of_nonneg_left (by positivity))

theorem paid_rows (a : J → Vote F) (t : Budget Λ)
    (p : ∀ i, ((a i).1.width:ℝ) ≤ Λ i) :
    Paid F a (fun i => (a i).1.rows) Λ := by
  have c : Fixed F (fun x : Vote F => x.1.width) := by circuit
  have k : Fixed F (fun x : Vote F × ℕ => x.1.1.bits x.2) := by circuit
  exact c.enumerate k a t p


theorem paid_choice (a : J → Vote F × ℕ) (t : Budget Λ)
    (m : ∀ i, ((a i).1.1.width:ℝ) ≤ Λ i) :
    Paid F a (fun i => (a i).1.1.chooseSlot (a i).1.2 (a i).2) Λ := by
  let X := Vote F × ℕ
  have c : Fixed F (fun x : X => x.1.1.width) := by circuit
  have k : Fixed F (fun y : (X × ℕ) × Bool =>
      y.2 || (y.1.1.1.1.zone y.1.1.2 y.1.2 && y.1.1.1.1.protectedRows y.1.2)) := by circuit
  have f : Fixed F (fun x : X => ((x.1.1,x.1.1.farSize x.1.2),x.2)) := by circuit
  have p := c.payScan (.bit false) k a t m
  have q := (f.paid a t).seq (paid_judge _ t m)
  have d : Fixed F (fun x : Bool × Bool × Bool => x.1 && (x.2.1 || x.2.2)) := by circuit
  exact ((paid_judge a t m).pair (q.pair p)).thenFixed d t

theorem paid_votes (a : J → Vote F) (t : Budget Λ)
    (y : ∀ i, (a i).1.money ≤ Λ i) :
    Paid F a (fun i => (a i).1.votes ((a i).1.chooseSlot (a i).2)) Λ := by
  let U := fun i => (a i).1.stretch
  have h : Budget U := fun i => (a i).1.stretch_one
  have p := paid_rows (F:=F) a t (fun i => (a i).1.width_ok.trans
    ((a i).1.money_high.trans (y i)))
  let b := fun i => (a i,(a i).1.rows)
  have z : Paid F a b Λ := Paid.input.pair p
  apply z.seq
  refine Paid.tabulate t h 1 ?_ Paid.input.snd.fst Paid.input.fst.fst.snd.fst.fst ?_
  · intro i
    dsimp [U,b]
    rw [Nat.cast_one,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by have := (a i).1.stretch_one; linarith)).trans (y i)
  let l := fun i => (a i).1.rows.1
  let X := Vote F × Ids
  let k := fun i : NR53.Tick l => (b i.1,i.2.val)
  let T := fun i : NR53.Tick l => U i.1
  have m : Budget T := fun i => h i.1
  have j : Paid F k k T := Paid.input
  have f : Fixed F (fun x : X × ℕ => (x.1.1.1,x.1.2.2 x.2)) := by circuit
  have v := (j.thenFixed f m).seq (paid_propose _ m (fun i => (a i.1).1.depth_ok))
  have g := (j.fst.fst.pair v).seq (paid_choice _ m (fun i => (a i.1).1.width_ok))
  have r : Fixed F (fun x : (X × ℕ) × ℕ × Bool =>
      if decide (x.2.1 < x.1.1.1.1.depth) && x.2.2 then x.2.1 else x.1.1.1.1.depth) := by circuit
  exact (j.pair (v.pair g)).thenFixed r m

theorem paid_query (a : J → Vote F) (y : ∀ i, (a i).1.money ≤ Λ i) :
    Paid F a (fun i => query (a i)) Λ := by
  have t : Budget Λ := fun i => (a i).1.stretch_one.trans ((a i).1.money_high.trans (y i))
  have p := paid_rows (F:=F) a t (fun i => (a i).1.width_ok.trans
    ((a i).1.money_high.trans (y i)))
  let b := fun i => ((a i).1,(a i).1.rows.1,(a i).1.votes ((a i).1.chooseSlot (a i).2))
  let U := fun i => ((a i).1.rows.1:ℝ)+1
  have h : Budget U := fun i => le_add_of_nonneg_left (by positivity)
  have z : Paid F a b Λ := Paid.input.fst.pair (p.fst.pair (paid_votes a t y))
  apply z.seq
  refine Paid.tabulate t h 1 ?_ Paid.input.fst.fst.fst Paid.input.fst.snd.fst.fst ?_
  · intro i
    dsimp [U,b]
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_right (a i).1.width_ok (by positivity)).trans (y i)
  let X := (Lens F × ℕ × Mem ℕ) × ℕ
  have c : Fixed F (fun x : X => x.1.2.1) := by circuit
  have s : Fixed F (fun x : X => x.1.1.depth) := by circuit
  have k : Fixed F (fun p : (X × ℕ) × ℕ =>
      p.1.1.1.1.write p.1.1.1.2.2 p.1.1.2 p.1.2 p.2) := by circuit
  exact c.payScan s k _ (fun i => h i.1) (fun _ => le_add_of_nonneg_right zero_le_one)

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
