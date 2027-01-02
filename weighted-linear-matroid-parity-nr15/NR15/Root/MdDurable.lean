import NR15.Root.MdTotal
import NR15.Root.MdBinder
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




variable {L : Set (Fin n)} {j k : Fin n}
open Spin.Fold
theorem touches_ne (h : Realizes (stretch π j l) χ Q (stars F j L)) (v : i₀ ∈ L) (hn : j ≠ i₀) :
    ∃ w b x y, Q w b x y ∧ y ≠ 0 ∧ w = π j + π i₀ ∧ b = χ j + χ i₀ := by
  by_contra z
  have t : basisElt F i₀ * basisElt F j ∈ Submodule.span F (tightSet Q) := by
    rw [h.span]
    exact Submodule.subset_span (.inr ⟨i₀,v,Ne.symm hn,rfl⟩)
  have f (d : Ext F (Fin n → F)) (a : d ∈ Submodule.span F (tightSet Q)) : response (coord F j) d i₀ = 0 := by
    induction a using Submodule.span_induction with
    | mem y d =>
      obtain ⟨w,b,x,u⟩ := d
      exact Classical.byContradiction fun q => z ⟨_,_,_,_,u,(fun h => q (by rw [h];simp)),on_boundary (h.bound u).1 hn q⟩
    | zero => simp
    | add _ _ _ _ r t => simp [r,t]
    | smul c _ _ r => simp [r]
  have a := f _ t
  rw [response_axis hn] at a
  simp [axis] at a


def Prominent : Upper (Fin n) → Prop
  | .rise .. => True
  | _ => False

theorem prominent_tiny (m : Upper.Build r₀ c θ π τ χ Q A₀)
    (s : c.FitsLeaves π χ) (y : Prominent c)
    (w : ∀ i ∈ c.zone, χ i = -1) : Tiny c.zone := by
  induction m with
  | real | cut | merge => exact False.elim y
  | @raise c _ _ _ _ _ _ l j _ _ _ b t u _ _ _ _ _ a _ =>
    have v := (b.ordinary s w).column_node w u (a _ t)
    obtain ⟨k,h,d⟩ := b.other s u
    refine ⟨k,j,Set.Subset.antisymm (fun _ p => only_pair v h u d p) ?_⟩
    rintro _ (rfl|rfl) <;> assumption
  | adjust _ _ e h =>
    exact h (s.congr (fun i t => ⟨(e _ t).1.symm,(e _ t).2.2.1.symm⟩))
      y (fun _ t => (e _ t).2.2.1.trans (w _ t))

theorem prominent_live (m : Upper.Build r₀ c θ π τ χ Q A₀)
    (s : c.FitsLeaves π χ) (y : Prominent c) (v : ¬Tiny c.zone) :
    ∃ i ∈ c.zone, χ i ≠ -1 := by
  by_contra! t
  exact v (prominent_tiny m s y t)

theorem no_emptiness (m : Upper.Build r₀ c θ π (stretch τ j l) χ Q A₀)
    (u : Realizes (stretch τ j l) χ Q (stars F j c.zone))
    (s : c.FitsLeaves π χ) (g : c.Lasting θ χ)
    (h : ∀ i, χ i = 1 ∨ χ i = -1)
    (y : Prominent c) (v : ¬Tiny c.zone)
    (p : j ∈ c.zone) (e : k ∈ c.zone) :
    ∃ i ∈ c.zone, edge j k χ i ≠ -1 := by
  by_cases f : j = k
  · rw [f,edge_self]
    exact prominent_live m s y v
  obtain ⟨w,b,x,z,t,a,_,r⟩ := touches_ne u e f
  have o : ∀ i, χ i % 2 = 1 := by intro i;rcases h i with h|h <;> rw [h] <;> decide
  obtain ⟨ρ,Z,q,P,G,B,E,X,b₀⟩ := m.reversal o t a
  have same : ∑ i, edge j k χ i = ∑ i, twist Z χ i := by
    rw [edge_sum,total_twist _ b₀.link.nodup,b₀.balance,r]
    simp [gap,switch,Ne.symm f]
  have stable := (g.across (W:=[]) s b₀.changes (by simp)).2
  rw [List.append_nil] at stable
  obtain ⟨i,t₁,t₂⟩ := prominent_live b₀.build stable y v
  by_contra! w
  have l : ∀ a ∈ (univ : Finset (Fin n)), edge j k χ a ≤ twist Z χ a := by
    intro a _
    by_cases g : a ∈ c.zone
    · rw [w _ g]
      unfold twist
      have := h a
      split <;> omega
    have b : a ∉ Z := fun t => g (b₀.link.subset a t)
    rw [edge_away (show a ≠ j from fun x => g (x.symm ▸ p)) (show a ≠ k from fun x => g (x.symm ▸ e)),twist,if_neg b]
  exact t₂ (((Finset.sum_eq_sum_iff_of_le l).mp same _ (mem_univ i)).symm.trans (w _ t₁))

theorem Lock.durable (b : Lock κ o c θ π χ l a₀)
    (s : c.FitsLeaves π χ) (g : c.Lasting θ χ)
    (h : ∀ i, χ i = 1 ∨ χ i = -1) (v : ¬ Tiny c.zone)
    (p : ∀ i ∈ c.zone, π₁ i = stretch a₀.price a₀.axis l i)
    (q : ∀ i ∈ c.zone, ρ i = a₀.axis) :
    (Upper.cut l c.full).FitsLeaves π₁ χ ∧
      (Upper.cut l c.full).Lasting ρ χ := by
  have m := b.kept.clean.build
  have r := b.pin
  obtain ⟨P,G,A,x,k,t,u,_,_,_,_,_,_,_,a,_,d,_⟩ := b
  have g₀ : Realizes (stretch a₀.price a₀.axis l) χ a₀.core (stars F a₀.axis c.zone) :=
    d.symm ▸ a l u
  have z (i : Fin n) (w : i ∈ c.zone) :
      π₁ i % 2 = a₀.price a₀.axis % 2 + l % 2 ∨
      π₁ i % 2 = a₀.price a₀.axis % 2 + l % 2 - 2 := by
    have y := Spin.EvenCost.same (m.parity s) g₀ w
    rw [p _ w,stretch]
    split <;> omega
  refine ⟨⟨prominent_live (c:=.rise l c) m s trivial v,?_,fun i u => m.other s u⟩,?_⟩
  · intro i t k l
    have a := z i t
    have b := z k l
    omega
  intro i t
  rw [q _ t]
  exact no_emptiness (c:=.rise l c) m g₀ s g h trivial v r t

theorem Locked.durable (b : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (s : d.FitsLeaves π χ) (g : d.Lasting θ χ)
    (h : ∀ i, χ i = 1 ∨ χ i = -1) (v : ∀ i ∈ S₀, ¬ Tiny (Γ i).zone)
    (x : Freeze Γ time cards π π₁ ρ)
    (p : ∀ i ∈ c.zone, i ∉ c.hidden → π₁ i = π i) :
    c.FitsLeaves π₁ χ ∧ c.Lasting ρ χ := by
  induction b with
  | plain t =>
    exact ⟨Spin.Structure.EvenFees.congr s (fun i e => (p i e (by simp [Upper.hidden])).symm),trivial⟩
  | freeze j _ u =>
    exact u.durable s g h (v _ (mem_singleton_self _)) (x.visible j) (x.name j)
  | @merge o a b c d _ _ _ _ _ _ _ l m _ e u w =>
    rw [← l.layout.filling.zone,← m.layout.filling.zone] at e
    obtain ⟨y,z⟩ := u s.1 g.1 (fun _ a => v _ (mem_union_left _ a))
      (fun i t a => p _ (.inl t) (fun j => (show _ ∨ _ from j).elim a
        (fun r => Set.disjoint_left.mp e t (d.hidden_subset r))))
    obtain ⟨m,n⟩ := w s.2 g.2 (fun _ a => v _ (mem_union_right _ a))
      (fun i t a => p _ (.inr t) (fun j => (show _ ∨ _ from j).elim
        (fun r => Set.disjoint_right.mp e t (c.hidden_subset r)) a))
    exact ⟨⟨y,m⟩,z,n⟩
  | rise _ _ _ _ _ _ _ _ _ _ _ _ u => exact u s g v p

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




variable {r r' : Fin n → Fin n}

def Retains (c : Upper (Fin n)) (r : Fin n → Fin n) :=
  ∀ i ∈ c.zone, i ∉ c.hidden → r i ∈ c.zone ∧ r i ∉ c.hidden

theorem Gather.retains (b : Gather Γ slot time o c d S₀)
    (s : Refill.Labels r θ d) (x : c.Separate) : Retains c r := by
  induction b with
  | plain t =>
    exact fun i m _ => ⟨Refill.real_in s m,fun p => p.elim⟩
  | freeze j => exact fun i m v => (v m).elim
  | @merge o a b c d _ _ l m _ u v =>
    obtain ⟨a₀,b₀,q⟩ := x
    intro i t f
    rcases (show _ ∨ _ from t) with t|t
    · obtain ⟨w,z⟩ := u s.1 a₀ i t (fun h => f (.inl h))
      exact ⟨.inl w,fun h => (show _ ∨ _ from h).elim z
        (fun e => Set.disjoint_left.mp q w (d.hidden_subset e))⟩
    obtain ⟨w,z⟩ := v s.2 b₀ i t (fun h => f (.inr h))
    exact ⟨.inr w,fun h => (show _ ∨ _ from h).elim
      (fun e => Set.disjoint_right.mp q w (c.hidden_subset e)) z⟩
  | rise _ _ u => exact u s x

theorem retained_names (t : β.Pairs (Refill.localName r))
    (p : ∀ i ∈ β.zone, ∀ k, r' k = i ↔ r k = i) :
    β.Pairs (Refill.localName r') := by
  induction β with
  | void => trivial
  | pair j i =>
    obtain ⟨a,b,c⟩ := t
    have e := p j (.inl rfl)
    exact ⟨(e _).mpr a,(e _).mpr b,fun k h => c k ((e _).mp h)⟩
  | merge _ _ x y =>
    exact ⟨x t.1 (fun i h => p _ (.inl h)),y t.2 (fun i h => p _ (.inr h))⟩
  | stretchBy _ _ x => exact x t p

theorem Gather.rename (b : Gather Γ slot time o c d S₀)
    (s : Refill.Labels r θ d) (x : c.Separate)
    (p : ∀ i ∈ c.zone, i ∉ c.hidden → ∀ k, r' k = i ↔ r k = i)
    (obs : ∀ g ∈ S₀, ∀ i ∈ (Γ g).zone,
      r' i = ρ i ∧ ∀ k, k ∈ (Γ g).zone ↔ r' k = r' i) :
    Refill.Labels r' ρ c := by
  induction b with
  | plain t => exact retained_names s (fun i t => p i t (fun h => h.elim))
  | freeze j => exact obs j (mem_singleton_self _)
  | @merge o a b c d _ _ l m _ u v =>
    obtain ⟨a₀,b₀,q⟩ := x
    exact ⟨u s.1 a₀ (fun i t a => p _ (.inl t) (fun j => (show _ ∨ _ from j).elim a
      (fun r => Set.disjoint_left.mp q t (d.hidden_subset r))))
      (fun _ a => obs _ (mem_union_left _ a)),
      v s.2 b₀ (fun i t a => p _ (.inr t) (fun j => (show _ ∨ _ from j).elim
        (fun r => Set.disjoint_right.mp q t (c.hidden_subset r)) a))
      (fun _ a => obs _ (mem_union_right _ a))⟩
  | rise _ _ u => exact u s x p obs

def newName (c : Upper (Fin n)) (r ρ : Fin n → Fin n) :=
  fun i => if i ∈ c.hidden then ρ i else r i

theorem Locked.names (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀)
    (h : Freeze Γ time cards π π₁ ρ) (s : Refill.Labels r θ d)
    (u : ∀ i ∉ d.zone, r i = i) (w : ∀ i, r (r i) = r i) (x : c.Separate) :
    let r' := newName c r ρ
    Refill.Labels r' ρ c ∧ (∀ i ∉ c.zone, r' i = i) ∧ (∀ i, r' (r' i) = r' i) := by
  intro r'
  have prior (i : Fin n) (t : i ∉ c.hidden) : r' i = r i := if_neg t
  have old (i : Fin n) (t : i ∉ c.hidden) : r i ∉ c.hidden := by
    by_cases b : i ∈ c.zone
    · exact (a.layout.retains s x i b t).2
    rw [u i (by rw [← a.layout.filling.zone];exact b)]; exact t
  have name (g : V) (i : Fin n) (v : i ∈ (Γ g).zone) :
      r' i = (cards g).axis :=
    (if_pos (a.layout.filling.subset (mem_univ g) v)).trans (h.name g i v)
  have top (i : Fin n) (t : i ∈ c.hidden) : r' i ∈ c.hidden := by
    obtain ⟨g,p,v⟩ := a.layout.filling.complete t
    rw [name g _ v]
    exact a.layout.filling.subset p (a.records g).pin
  have saved (i : Fin n) (t : i ∈ c.hidden) : r i ∈ c.hidden := by
    obtain ⟨g,p,v⟩ := a.layout.filling.complete t
    have y : Refill.Labels r θ (Γ g) := by
      have y₀ : ∀ {o c d S₀}, Gather Γ slot time o c d S₀ → Refill.Labels r θ d →
          g ∈ S₀ → Refill.Labels r θ (Γ g) := by
        intro o c d S₀ u t m
        induction u with
        | plain => simp at m
        | freeze j => obtain rfl := mem_singleton.mp m; exact t
        | merge _ _ _ l q => exact (mem_union.mp m).elim (l t.1) (q t.2)
        | rise _ _ l => exact l t m
      exact y₀ a.layout s p
    have z := Refill.Labels.inside (c:=.rise (time g) (Γ g)) y
      (a.records g).kept.clean.build v
    exact a.layout.filling.subset p z
  refine ⟨a.layout.rename s x ?_ ?_,?_,?_⟩
  · intro i e t k
    by_cases v : k ∈ c.hidden
    · exact iff_of_false (fun q => t (q ▸ top k v)) (fun q => t (q ▸ saved k v))
    rw [prior _ v]
  · intro g _ i p
    refine ⟨(name _ _ p).trans (h.name g i p).symm,?_⟩
    intro k
    rw [name g i p]
    refine ⟨fun q => name _ _ q,fun q => ?_⟩
    by_cases e : k ∈ c.hidden
    · obtain ⟨j,_,v⟩ := a.layout.filling.complete e
      have eq : j = g := a.ledger.injective ((name j _ v).symm.trans q)
      exact eq ▸ v
    rw [prior _ e] at q
    exact (old k e (q.symm ▸ a.layout.filling.subset (mem_univ g) (a.records g).pin)).elim
  · intro i p
    rw [prior _ (fun j => p (c.hidden_subset j)),u _ (by rw [← a.layout.filling.zone]; exact p)]
  intro i
  by_cases t : i ∈ c.hidden
  · obtain ⟨g,_,p⟩ := a.layout.filling.complete t
    rw [name g i p]
    exact name g _ (a.records g).pin
  rw [prior _ t,prior _ (old i t),w]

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
namespace Lens

variable {J : Type*} {Λ : J → ℝ}
variable {z : Lens F} {m : Mem ℕ}
variable {I : Finset ℕ} {r : Size} {tickets : vertices I → Ticket F n}

def invoice (z : Lens F) (m : Mem ℕ) (b : Mem ℤ) :=
  tab (0:ℤ) z.width (fun i => if m i < z.depth then b i + z.ledger m i else b i)

def title (z : Lens F) (m : Mem ℕ) :=
  tab 0 z.width (fun i => if m i < z.depth then z.pivot (m i) else z.width)

def spanAt (z : Lens F) (m : Mem ℕ) :=
  tab 0 z.width (fun i => if m i < z.depth then (z.length (m i)).toNat else 0)

def hiddenAt (z : Lens F) (m : Mem ℕ) :=
  tab false z.width (fun i => decide (m i < z.depth))

def namesAt (z : Lens F) (m x : Mem ℕ) :=
  tab 0 z.width (fun i => if m i < z.depth then z.pivot (m i) else x i)

def receipt (z : Lens F) (m : Mem ℕ) (b : Mem ℤ) :=
  tab (0:ℤ) z.width (fun i =>
    if z.pivot (m i) = i then z.invoice m b i - z.length (m i)
    else z.invoice m b i + z.length (m i))

def stamp (z : Lens F) (m : Mem ℕ) (b : Mem ℤ) : Ledger.Stamp :=
  ((z.width,z.bits),z.receipt m b,z.title m)

theorem invoice_eq (y : Organized n z) (i : Fin n) (b : Mem ℤ) :
    z.invoice (z.cover r) b i.val = z.assign r b i.val := by
  rw [invoice,tab_in _ _ (i.isLt.trans_eq y.width.symm)]
  dsimp only [assign]
  split
  next h => rw [y.ledger_ok i,min_eq_right (Nat.succ_le_of_lt h)]
  rfl

theorem Ready.note (e : Ready z r c d I θ π τ Q A₀)
    (h : Locked (orderTag n z.tape) θ π (signs (z.tone n)) (tree d I) (position I)
      (wait d I) tickets 0 c d univ τ Q A₀)
    (v : Organized n z) (b : Mem ℤ) (t : ∀ i : Fin n, b i.val = π i)
    (x : ℕ) (q : ((range n).filter (fun i => z.bits i)).card ≤ x) :
    Ledger.Stamp.Recorded (z.stamp (z.cover r) b) h.ledger x ∧
    (∀ g, ∀ i ∈ (tree d I g).zone,
      z.spanAt (z.cover r) i.val = (wait d I g).toNat) ∧
    (∀ i : Fin n, z.hiddenAt (z.cover r) i.val = true ↔ i ∈ c.hidden) := by
  have age (g : vertices I) :
      z.length g.val = wait d I g := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,_⟩ := h.records g
    have u := u.time
    change z.length (position I g - (tree d I g).nodes + (tree d I g).nodes) = _ at u
    have l := (h.layout.every (mem_univ g)).1
    rw [zero_add] at l
    rwa [Nat.sub_add_cancel l] at u
  refine ⟨⟨e.width,q,?_,?_,?_,rfl⟩,?_,?_⟩
  · intro g i p
    have k : z.cover r i.val < z.depth := by
      rw [(e.hit g.property i).mpr p]
      exact e.queries.narrow _ g.property
    change z.title (z.cover r) _ = _
    rw [title,tab_in _ _ (i.isLt.trans_eq e.width.symm)]
    have m := (e.placement h g p).1
    rw [owner,if_pos k] at m
    exact (if_pos k).trans m
  · intro i p
    have k := e.empty i (fun j l => p ⟨j,l⟩)
    change z.title (z.cover r) _ = _
    rw [title,tab_in _ _ (i.isLt.trans_eq e.width.symm)]
    simp [k,e.width]
  · intro g i p
    have u := (e.hit g.property i).mpr p
    have k := e.queries.narrow _ g.property
    obtain ⟨l,z₁⟩ := e.placement h g p
    rw [owner,u,if_pos k] at l
    rw [u] at z₁
    change z.receipt (z.cover r) _ _ = (tickets g).price i
    rw [receipt,tab_in _ _ (i.isLt.trans_eq e.width.symm)]
    rw [invoice_eq v i b,assign,u,if_pos k,t,z₁,age g,l]
    simp only [Fin.val_inj,NR53.Wedge.stretch]
    split <;> omega
  · intro g i p
    have u := (e.hit g.property i).mpr p
    have k := e.queries.narrow _ g.property
    rw [spanAt,tab_in _ _ (i.isLt.trans_eq e.width.symm)]
    rw [u,if_pos k,age g]
  intro i
  rw [hiddenAt,tab_in _ _ (i.isLt.trans_eq e.width.symm),decide_eq_true_eq,e.clear]

abbrev Bundle (F : Type) := (Replace.Packet F × Replace.Packet F) ×
  (Mem ℤ × Mem ℕ × Mem ℕ × Mem Bool) × Ledger.Stamp
abbrev Seed (F : Type) := Vote F × Mem ℤ × Mem ℕ

def freezeCode (x : Seed F) : Bundle F :=
  let z := x.1.1
  let m := query x.1
  ((z.activeTape x.1.2,z.coldTape x.1.2),
   (z.invoice m x.2.1,z.namesAt m x.2.2,z.spanAt m,z.hiddenAt m),z.stamp m x.2.1)

theorem paid_freeze (a : J → Seed F) (t : ∀ i, (a i).1.1.toll ≤ Λ i) :
    Paid F a (fun i => freezeCode (a i)) Λ := by
  let x := fun i => (a i).1
  let y := fun i => (a i).1.1
  let m := fun i => query (x i)
  have p : ∀ i, (y i).money ≤ Λ i := fun i => (y i).money_le_toll.trans (t i)
  have v : ∀ i, (y i).stretch ≤ Λ i := fun i => (y i).money_high.trans (p i)
  have h : Budget Λ := fun i => (y i).stretch_one.trans (v i)
  have d : ∀ i, ((y i).width:ℝ) ≤ Λ i := fun i => (y i).width_ok.trans (v i)
  have e : Paid F a a Λ := Paid.input
  have u := e.fst.seq (paid_split x p)
  have l := (e.fst.fst.pair u.snd.snd).seq (paid_ledger _ t)
  let X := (Lens F × Mem ℕ) × (Mem ℤ × Mem ℕ) × Mem ℤ
  let b : J → X := fun i => ((y i,m i),(a i).2,(y i).ledger (m i))
  have g : Paid F a b Λ := (e.fst.fst.pair u.snd.snd).pair (e.snd.pair l)
  have w : Fixed F (fun o : X => o.1.1.width) := by circuit
  have z : Fixed F (fun _ : X => (0:ℤ)) := by circuit
  have o : Fixed F (fun _ : X => (0:ℕ)) := by circuit
  have f : Fixed F (fun _ : X => false) := by circuit
  have c : Fixed F (fun o : X × ℕ =>
      if o.1.1.2 o.2 < o.1.1.1.depth then o.1.2.1.1 o.2 + o.1.2.2 o.2
      else o.1.2.1.1 o.2) := by circuit
  have a₀ : Fixed F (fun o : X × ℕ =>
      if o.1.1.2 o.2 < o.1.1.1.depth then o.1.1.1.pivot (o.1.1.2 o.2)
      else o.1.2.1.2 o.2) := by circuit
  have b₀ : Fixed F (fun o : X × ℕ =>
      if o.1.1.2 o.2 < o.1.1.1.depth then (o.1.1.1.length (o.1.1.2 o.2)).toNat
      else 0) := by circuit
  have z₀ : Fixed F (fun o : X × ℕ =>
      decide (o.1.1.2 o.2 < o.1.1.1.depth)) := by circuit
  have r₀ : Fixed F (fun o : X × ℕ =>
      if o.1.1.2 o.2 < o.1.1.1.depth then o.1.1.1.pivot (o.1.1.2 o.2)
      else o.1.1.1.width) := by circuit
  have i₀ := g.seq (w.payTab z c b h d)
  have s₀ := g.seq (w.payTab o a₀ b h d)
  have s₁ := g.seq (w.payTab o b₀ b h d)
  have s₂ := g.seq (w.payTab f z₀ b h d)
  have s₃ := g.seq (w.payTab o r₀ b h d)
  let Y := X × Mem ℤ
  have d₀ : Fixed F (fun o : Y × ℕ =>
    if o.1.1.1.1.pivot (o.1.1.1.2 o.2) = o.2 then
      o.1.2 o.2 - o.1.1.1.1.length (o.1.1.1.2 o.2)
    else o.1.2 o.2 + o.1.1.1.1.length (o.1.1.1.2 o.2)) := by circuit
  have v₀ : Fixed F (fun o : Y => o.1.1.1.width) := by circuit
  have r : Fixed F (fun o : Y => (0:ℤ)) := by circuit
  have s₄ := (g.pair i₀).seq (v₀.payTab r d₀ _ h d)
  exact (u.fst.pair u.snd.fst).pair ((i₀.pair (s₀.pair (s₁.pair s₂))).pair
    ((e.fst.fst.fst.fst.pair e.fst.fst.snd.snd).pair (s₄.pair s₃)))

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
