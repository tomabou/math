import NR53.WindowDisplay
import NR53.BranchedState
import NR53.EventsPort

/-! The shared table, stack depths and component order are independent of trial prices. One rank array supports both pivot tests at every trial time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut

section
variable {v : Grid F} {base : Mem ℕ} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}

structure Stored (z : Depot F) (v : Grid F) : Prop where
  grid : Displays (axes z) z v
  order : anchored z
  depth : ∀ i : Fin (axes z), TrueDepth (z.2 i.val)

def Preferred (z : Depot F) (base : Mem ℕ) (t : ℕ) :=
  Numbering (axes z) base ∧ ∀ pivot, Begin (axes z) (start z 0) base pivot t

theorem Stored.change (u : Stored z v) :
    Stored (increase z r live b) v :=
  ⟨increase_grid u.grid,u.order,u.depth⟩

theorem inspected (a : Ready A w J S L z) (u : Stored z v)
    (e : Preferred z base (4*M+2)) :
    Extra.Prepared (axes z) (trials z r M) (v,base) := by
  obtain ⟨n,U,H,i,j,D,R,P,f,m,g,c⟩ := a
  have q := u.grid
  have o := u.order
  have b := u.depth
  unfold Preferred axes at e
  unfold anchored at o
  rw [axes,c.length] at q b ⊢
  rw [c.length] at o e
  obtain ⟨A₀,r₀,C₀,m₀,y,x⟩ := q
  rw [(printed c.stack.root.data).1,(printed c.stack.root.data).2] at y
  refine ⟨U,H,i,D,R,P,A₀,r₀,C₀,m₀,c.checked M,o,⟨?_,b,e⟩,y,⟨?_,x.value⟩⟩
  · change 0 < 4*M+2;omega
  intro k
  exact (x.source k).trans (c.stack.root.data.input k)

/-! Raising dummy endpoint prices does not change the entry tie test. Such endpoints lie in isolated components of height zero. -/
section
open Ordinary

theorem Preferred.change (e : Preferred z base t) (a : Ready A w J S L z)
    (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S) :
    Preferred (increase z r live b) base t := by
  obtain ⟨n,U,H,inst,inst',D,R,P,f,m,g,c⟩ := a
  let q := (raised z.1.1 r live z.1.2 b).2
  unfold Preferred axes at e ⊢
  rw [c.length] at e
  rw [show (increase z r live b).1.1.1.1.1 = n from c.length]
  refine ⟨e.1,?_⟩
  intro pivot i
  have j := e.2 pivot i
  change Marked base pivot t (evalAt n q) (piles n (start z 0))
    {k | currentPin n (start z 0) k = currentPin n (start z 0) i}
    (currentPin n (start z 0) i)
  rw [(printed c.stack.root.data).1] at j ⊢
  by_cases e' : f (Wedge.home R i)
  · exact Marked.empty (c.flat _ ⟨_,e',Or.inl rfl⟩)
  refine j.move ?_ (fun _ _ => rfl) ?_
  · change Wedge.home R (Wedge.home R i) = Wedge.home R i
    simp only [Wedge.home,R.own]
  intro k y
  have x : ∀ i' : ↥S, m (g i') ≠ k := by
    rintro i' rfl
    have u := c.pins.marked i'
    change Wedge.home R (m (g i')) = Wedge.home R i at y
    apply e'
    rw [← y,Wedge.home,(c.aux.single _ u).mate.1,c.aux.head _ u]
    exact u
  have l' : k.val < z.1.1.1.1.1 := by rw [c.length];exact k.isLt
  change z.1.1.2 k.val = q k.val
  simp only [q,raised,tab_in _ _ l',c.unchanged l k x,Nat.cast_zero,mul_zero,add_zero]

theorem raised_probe (a : Ready A w J S L z) (u : Stored z v)
    (e : Preferred z base (4*M+2)) (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S) :
    Extra.Prepared (axes z) (trials (increase z r live b) r M) (v,base) :=
  inspected (a.adjust (L':={L with price := fun i => L.price i - (b i.val:ℤ)}) l (fun _ => rfl))
    u.change (e.change a l)

end

end

/-! A whole family of probes can share a numerical rectangle. No trial computation needs to read the matrix snapshots of the old stack. -/
section
variable {v : RankedGrid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}

def Valid (x : Job F) : Prop :=
  ∃ (p h : ℕ) (A : Mat F x.1.1.1 p) (w : Fin p → ℤ) (J : Selection p)
    (S : Selection x.1.1.1) (L : Prices x.1.1.1 h),
    Ready A w J S L x.2 ∧ ∀ i : Fin x.1.1.1, x.1.2.2.2 i.val = true ↔ i ∈ S

structure Setup (x : Job F) (v : RankedGrid F) (K N s : ℕ) : Prop where
  valid : Valid x
  stored : Stored x.2 v.1
  fit : Padding (rows x.2) (axes x.2) K N s
  room : rows x.2+1+x.1.1.1 ≤ K

theorem Setup.trial (u : Setup x v K₀ N₀ s₀) (e : Preferred x.2 v.2 (4*M+2)) :
    Extra.Prepared (axes x.2) (Events.trial x M) v := by
  obtain ⟨p,h,A,w,J,S,L,a,l⟩ := u.valid
  exact raised_probe a u.stored e l

def control (z : Depot F) : Depot F :=
  (((thinData z.1.1.1,z.1.1.2),z.1.2),fun i => thinPile (z.2 i))

def parts (x : Job F) : Job F := (x.1,control x.2)

abbrev Ticket (F : Type) := (Job F × ℕ) × (ℕ × ℕ) × ℕ × RankedGrid F

def ticket (x : Job F) (v : RankedGrid F) (K N s M : ℕ) : Ticket F :=
  ((parts x,M),(K,N),s,v)

def fee (δ : ℝ) (x : Job F) (K N s M : ℕ) :=
  work x + moveTime δ K N s (4*M+2)

theorem work_le (δ : ℝ) (x : Job F) (K N s M : ℕ) :
    work x ≤ fee δ x K N s M :=
  le_add_of_nonneg_right (by unfold moveTime;positivity)

end

end Window

end NR53.Branched
