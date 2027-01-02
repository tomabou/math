import NR15.Root.MdTrim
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

variable {z : Lens F} {I : Finset ℕ} {j t : ℕ} {r : Size} {a : Fin n}
local notation "κ₀" => (orderTag n (tape z))

def bonus (z : Lens F) (i j : ℕ) :=
  ∑ k ∈ range j, if z.pivot k = i then z.length k else 0

def loss (z : Lens F) (i j : ℕ) :=
  ∑ k ∈ range j, if z.zone k i then z.length k else 0

def inc (z : Lens F) (i j : ℕ) := 2*z.bonus i j - z.loss i j

theorem inc_zero (z : Lens F) (i : ℕ) : z.inc i 0 = 0 := by simp [inc,bonus,loss]

theorem inc_add (z : Lens F) (i j : ℕ) :
    z.inc i (j+1) = z.inc i j + (2 * (if z.pivot j = i then z.length j else 0)
      - (if z.zone j i then z.length j else 0)) := by
  simp only [inc,bonus,loss,sum_range_succ]
  ring

theorem silent {L : Set (Fin n)} (x : (κ₀).Span o (o+t) L) (h : a ∉ L) :
    z.inc a.val (o+t) = z.inc a.val o := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : o+t < o+t.succ := by omega
    have y : z.zone (o+t) a.val ≠ true := fun p => h (x.inside _ (by omega) e _ p)
    obtain ⟨j,p,m⟩ := x.active _ (by omega) e
    change z.pivot (o+t) = j.val at p
    have q : z.pivot (o+t) ≠ a.val := by
      intro b
      obtain rfl := Fin.ext (p.symm.trans b)
      exact y m
    have u := ih ⟨fun i k v => x.inside _ k (v.trans e),
      fun i k v => x.active _ k (v.trans e),
      fun i j k v d => x.nested i j k v (d.trans e)⟩
    rw [← Nat.add_assoc,inc_add,u]
    simp [q,y]

theorem no_rise (e : Spin.Kept (κ₀).Known r₀ o β π τ χ Q A₀)
    (b : β.nodes = 0) (p : a ∈ β.zone) : π a = τ a := by
  induction e with
  | void => exact False.elim p
  | pair _ v _ => exact v _ p
  | merge _ _ _ u v =>
    rw [Spin.Structure.nodes] at b
    exact (show _ ∨ _ from p).elim (u (by omega)) (v (by omega))
  | raise => simp [Spin.Structure.nodes] at b
  | adjust _ _ h r => exact (h a p).1.symm.trans ((r b p).trans (h a p).2.1)

theorem rise_inc (e : Upper.Kept (κ₀).Known r₀ o c θ π τ χ Q A₀)
    (b : Ripe c) (p : a ∈ c.zone) :
    π a + z.inc a.val (o+c.nodes) = τ a + z.inc a.val o := by
  induction e with
  | @real _ β _ _ _ _ _ _ y =>
    change β.nodes = 0 at b
    rw [Upper.nodes,b,add_zero,no_rise y b p]
  | cut _ _ _ v _ => rw [Upper.nodes,add_zero,v _ p]
  | @merge o c d _ _ _ _ _ _ _ _ u v h x y =>
    rw [Upper.nodes,← Nat.add_assoc]
    rcases (show a ∈ c.zone ∨ a ∈ d.zone from p) with e|e
    · rw [silent v.taped.span (Set.disjoint_left.mp h e)]
      exact x b.1 e
    rw [y b.2 e,silent u.taped.span (Set.disjoint_right.mp h e)]
  | @raise o c _ _ _ _ _ _ l j _ _ _ _ _ _ _ _ _ _ _ _ _ g t =>
    rw [Upper.nodes,← Nat.add_assoc,inc_add]
    have k : z.zone (o+c.nodes) a.val = true := (g.area _).mpr p
    have y : z.pivot (o+c.nodes) = j.val := g.pin
    have q : z.length (o+c.nodes) = l := g.time
    have m := t b p
    simp only [NR53.Wedge.stretch,y,q,k,Fin.val_inj,↓reduceIte]
    split <;> omega
  | adjust _ _ v u => rw [← (v a p).1,← (v a p).2.1,u b p]

theorem kept_positive (e : Upper.Kept (κ₀).Known r₀ o c θ π τ χ Q A₀)
    (b : Ripe c) (m : o ≤ j) (h : j < o+c.nodes) : 0 < z.length j := by
  induction e with
  | @real _ β _ _ _ _ _ _ y =>
    change β.nodes = 0 at b
    rw [Upper.nodes,b] at h
    omega
  | cut => rw [Upper.nodes] at h; omega
  | @merge o c d _ _ _ _ _ _ _ _ _ _ _ x y =>
    rw [Upper.nodes,← Nat.add_assoc] at h
    rcases lt_or_ge j (o+c.nodes) with t|t
    · exact x b.1 m t
    exact y b.2 t h
  | @raise o c _ _ _ _ _ _ l _ _ _ _ _ pos _ _ _ _ _ _ _ _ g t =>
    rw [Upper.nodes,← Nat.add_assoc] at h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with h|h
    · subst j
      exact (show z.length (o+c.nodes) = l from g.time).symm ▸ pos
    exact t b m h
  | adjust _ _ _ u => exact u b m h

theorem Ready.positive (e : Ready z r c d I θ π τ Q A₀) (p : i < z.depth) :
    0 < z.length i := kept_positive e.tape e.ripe (Nat.zero_le _)
      (by simpa only [zero_add,e.depth] using p)

theorem entering {g' : V} (g : Gather Γ slot time o c d S₀)
    (v : Ripe d) (t : g' ∈ S₀) : Ripe (Γ g') := by
  induction g with
  | plain => simp at t
  | freeze j => obtain rfl := mem_singleton.mp t; exact v
  | merge _ _ _ x y => exact (mem_union.mp t).elim (x v.1) (y v.2)
  | rise _ _ u => exact u v t

variable {tickets : vertices I → Ticket F n}

def assign (z : Lens F) (r : Size) (b : Mem ℤ) (i : ℕ) :=
  if z.cover r i < z.depth then b i + z.inc i (z.cover r i+1) else b i

def owner (z : Lens F) (r : Size) (i : ℕ) :=
  if z.cover r i < z.depth then z.pivot (z.cover r i) else i

theorem Ready.placement (e : Ready z r c d I θ π τ Q A₀)
    (h : Locked κ₀ θ π (signs (z.tone n)) (tree d I) (position I) (wait d I)
      tickets 0 c d univ τ Q A₀)
    (g : vertices I) (t : a ∈ (tree d I g).zone) :
    z.owner r a.val = (tickets g).axis.val ∧
      π a + z.inc a.val (z.cover r a.val + 1) =
      NR53.Wedge.stretch (tickets g).price (tickets g).axis (wait d I g) a := by
  have p := h.records g
  have y := p.kept
  have k := (h.layout.every (mem_univ g)).1
  rw [zero_add] at k
  have u : z.cover r a.val = g.val := (e.hit g.property a).mpr t
  have w := e.queries.narrow _ g.property
  rw [owner,u,if_pos w]
  constructor
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,slot,_⟩ := p
    have t : z.pivot (position I g - (tree d I g).nodes + (tree d I g).nodes)
        = (tickets g).axis.val := slot.pin
    rwa [Nat.sub_add_cancel k] at t
  have r₀ : Ripe (Upper.rise (wait d I g) (tree d I g)) :=
    show Ripe (tree d I g) from entering h.layout e.ripe (mem_univ g)
  have b := rise_inc y r₀ (a:=a) t
  have f : (κ₀).Fresh 0 d.zone := fun _ k => False.elim ((Nat.not_lt_zero _) k)
  have v := h.freshAt e.odd f (mem_univ g)
  have s : (κ₀).Span 0 (0+(position I g - (tree d I g).nodes))
      {i | ∃ j < position I g - (tree d I g).nodes, z.zone j i.val} := by
    rw [zero_add]
    have l := e.tape.taped.span
    have k : position I g - (tree d I g).nodes ≤ 0+d.nodes :=
      (Nat.sub_le _ _).trans (h.layout.every (mem_univ g)).2.1.le
    refine ⟨fun i _ p _ u => ⟨i,p,u⟩,fun i l₀ p => l.active i l₀ (p.trans_le k),
      fun i j u y t => l.nested i j u y (t.trans_le k)⟩
  have a₁ := silent s (a:=a) (fun ⟨j,u,m⟩ => v j u a t m)
  rw [zero_add,inc_zero] at a₁
  rw [Upper.nodes,← Nat.add_assoc,Nat.sub_add_cancel k,a₁,add_zero] at b
  exact b

theorem Ready.code (e : Ready z r c d I θ π τ Q A₀)
    (h : Locked κ₀ θ π (signs (z.tone n)) (tree d I) (position I) (wait d I)
      tickets 0 c d univ τ Q A₀)
    (b : Mem ℤ) (t : ∀ i : Fin n, b i.val = π i) :
    ∃ p : Fin n → Fin n, (∀ i : Fin n, z.owner r i.val = (p i).val) ∧
      Freeze (tree d I) (wait d I) tickets π (fun i => z.assign r b i.val) p := by
  have m : ∀ i : Fin n, z.owner r i.val < n := by
    intro i
    rcases e.pair i with k|k
    · simp [owner,k]
    let g : vertices I := ⟨_,k⟩
    have s := (e.placement h g (a:=i) ((e.hit k i).mp rfl)).1
    rw [s]
    exact Fin.isLt _
  refine ⟨fun i => ⟨_,m i⟩,fun i => rfl,?_,?_,?_⟩
  · intro g i k
    exact Fin.ext (e.placement h g k).1
  · intro g i k
    have l : z.cover r i.val < z.depth := by
      rw [(e.hit g.property i).mpr k]
      exact e.queries.narrow _ g.property
    rw [assign,if_pos l,t]
    exact (e.placement h g k).2
  intro i k
  have q := e.empty i (fun j p => k ⟨j,p⟩)
  simp [assign,q,t]

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
