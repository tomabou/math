import NR53.TraceSeen
import NR53.TraceForm

/-! Removing a normalized pin preserves all unrevealed exterior contacts. The same formula covers either side of the bipartition. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}
variable {κ : Archive F I} {g : ℕ → Form F (I → F)} {a₀ a₁ m n : ℕ}

section

set_option linter.unusedSectionVars false

def undone (K : Form F V) (j : I) (v : V) (h : v j = 1) :=
  K.pull (shear j v h).symm.toLinearMap

theorem undone_entry (K : Form F V) (j : I) (v : V) (h : v j = 1) (i k : I) :
    (undone K j v h).val (axis F i) (axis F k) =
    K.val (axis F i) (axis F k) - offset j v i * K.val (axis F j) (axis F k) -
      offset j v k * K.val (axis F i) (axis F j) := by
  change K.val ((shear j v h).symm (axis F i)) ((shear j v h).symm (axis F k)) = _
  simp [shear_symm,map_sub,map_smul,K.alt]

def Archive.Agrees (κ : Archive F I) (n : ℕ) (K H : Form F V) :=
  ∀ i k, ¬κ.Seen n i k → K.val (axis F i) (axis F k) = H.val (axis F i) (axis F k)

theorem Archive.Agrees.far (m : κ.Agrees n K (A.plus (H.pull (rebase j v))))
    (d : ∀ i ∈ L, ∀ k, κ.Seen n i k → k ∈ L) (u : j ∈ L)
    (g : ∀ i ∉ L, A.val (axis F i) = 0) (b : ∀ i ∉ L, v i = 0)
    (h : v j = 1) (f : k ∉ L) (w : ¬κ.Seen n i k) :
    (undone K j v h).val (axis F i) (axis F k) = H.val (axis F i) (axis F k) := by
  have q : offset j v k = 0 := by
    have e : j ≠ k := fun z => f (z ▸ u)
    simp [offset,b _ f,axis,e]
  have z (i : I) (e : ¬κ.Seen n i k) :
      K.val (axis F i) (axis F k) =
        H.val (axis F i) (axis F k) + offset j v i * H.val (axis F j) (axis F k) := by
    rw [m _ _ e]
    change A.val _ _ + (H.pull (rebase j v)).val _ _ = _
    rw [A.skew,g _ f,rebase_entry,q]
    simp
  rw [undone_entry,z i w,z j (fun y => f (d j u _ y)),q]
  simp [offset,h,axis]

end

/-! Advance past one recorded lift and restrict its outer form to its children. -/
section

set_option linter.unusedSectionVars false

theorem Archive.Agrees.next (m : κ.Agrees n K (A.plus (H.pull (rebase j v))))
    (d : ∀ i ∈ L, ∀ k, κ.Seen n i k → k ∈ L) (u : j ∈ L)
    (g : ∀ i ∉ L, A.val (axis F i) = 0) (b : ∀ i ∉ L, v i = 0)
    (h : v j = 1) (e : ∀ i ∈ L, κ.zone n i) :
    κ.Agrees (n+1) (undone K j v h) H := by
  intro i k w
  have f : ¬κ.Seen n i k := fun a => w (a.mono (Nat.le_succ n))
  by_cases t : k ∈ L
  · have a : i ∉ L := fun x => w ⟨n,Nat.lt_succ_self n,e _ x,e _ t⟩
    rw [(undone K j v h).skew,H.skew,m.far d u g b h a (fun y => f y.swap)]
  exact m.far d u g b h t f

def Blank (α : Structure I) (H : Form F V) :=
  ∀ i k, α.together i k → H.val (axis F i) (axis F k) = 0

theorem Blank.at_lift (d : Blank (.stretchBy l α) H) (u : j ∈ α.zone) (v : V) (A : Form F V)
    (x : i ∈ α.zone) (y : k ∈ α.zone) :
    (A.plus (H.pull (rebase j v))).val (axis F i) (axis F k) = A.val (axis F i) (axis F k) := by
  change A.val _ _ + (H.pull (rebase j v)).val _ _ = _
  rw [rebase_entry,d _ _ ⟨x,y⟩,d _ _ ⟨u,y⟩,d _ _ ⟨x,u⟩]
  simp

theorem Blank.down (d : Blank (.stretchBy l α) H) (u : j ∈ α.zone)
    (v : V) (e : Blank α A) :
    Blank α (A.plus (H.pull (rebase j v))) := by
  intro i k t
  rw [d.at_lift u v A (Structure.member t).1 (Structure.member t).2,e _ _ t]

theorem Blank.left (d : Blank (.merge α β) H) (y : Disjoint α.zone β.zone)
    (g : Built r β π p s P₀ A₀) : Blank α (forestForm H A₀) := by
  intro i k t
  rw [forest_outside _ g.operator g.confined
    (Set.disjoint_left.mp y (Structure.member t).1)
    (Set.disjoint_left.mp y (Structure.member t).2),d _ _ (.inl t)]

end

/-! A mathematical trace of inverse shears, specified independently of how the rectangular implementation batches its updates. -/
section

set_option linter.unusedSectionVars false

namespace Archive

def Follows (κ : Archive F I) (g : ℕ → Form F V) :=
  ∀ n < κ.count, ∀ (i : I), (κ.flags n).1 = (κ.axes i).val →
    ∀ h : κ.col n i = 1, g (n+1) = undone (g n) i (κ.col n) h

def changeAt (κ : Archive F I) (n : ℕ) (A : Form F V) : Form F V :=
  if h : ∃ i, (κ.flags n).1 = (κ.axes i).val ∧ κ.col n i = 1
  then undone A h.choose (κ.col n) h.choose_spec.2 else A

def motion (κ : Archive F I) (K : Form F V) := scan K κ.changeAt

theorem follows_motion (κ : Archive F I) (K : Form F V) : κ.Follows (κ.motion K) := by
  intro n _ i e y
  have w : ∃ i, (κ.flags n).1 = (κ.axes i).val ∧ κ.col n i = 1 := ⟨i,e,y⟩
  have d : w.choose = i := κ.axes.injective (Fin.ext (w.choose_spec.1.symm.trans e))
  change κ.changeAt n (κ.motion K n) = _
  rw [changeAt,dite_eq_left w]
  subst i
  rfl

theorem Follows.move (f : κ.Follows g) (e : κ.Known o L π p s l j v A₀)
    (h : v j = 1) : g (o+1) = undone (g o) j v h := by
  have d : κ.col o j = 1 := by rw [e.row,h]
  rw [f o e.valid j e.pin d]
  congr 1
  exact e.row

end Archive

end

/-! The current form, masked by earlier postorder records, uniquely supplies the contact data at a lift and at the final root. -/
section

set_option linter.unusedSectionVars false

theorem Taped.read_node (e : Taped κ.Known r o α π p s P₀ A₀)
    (d : κ.Fresh o α.zone) (blank : Blank (.stretchBy l α) H)
    (u : j ∈ α.zone) (x : Blank α A)
    (m : κ.Agrees (o+α.nodes) (g (o+α.nodes)) (A.plus (H.pull (rebase j v)))) :
    κ.Readout g (o+α.nodes) α.zone A := by
  intro i a k b
  split
  next t => exact (x i k (e.past d a t)).symm
  next t => exact (m i k t).trans (blank.at_lift u v A a b)

theorem Taped.read_root (e : Taped κ.Known r 0 α π p s P₀ A₀)
    (blank : Blank α H)
    (m : κ.Agrees (0+α.nodes) (g (0+α.nodes)) H) :
    κ.Readout g (0+α.nodes) Set.univ H := by
  intro i _ k _
  split
  next t =>
    obtain ⟨a,b,x,y⟩ := t
    exact (blank i k (e.kins (Nat.zero_le a) b x y)).symm
  next t => exact m i k t

end

/-! A postorder induction proves all saved forms and the boundary invariant for every prefix, including merges, price adjustments, and zero-record leaves. -/
section

set_option linter.unusedSectionVars false

theorem Kept.walk (e : Kept κ.Known r o α π p s P₀ A₀) (f : κ.Follows g)
    (d : κ.Fresh o α.zone) (a : Blank α H) (m : κ.Agrees o (g o) (forestForm H A₀)) :
    Routed κ (κ.Readout g) r o α π p s P₀ A₀ ∧
      κ.Agrees (o+α.nodes) (g (o+α.nodes)) H := by
  induction e generalizing H with
  | void =>
    rw [forest_base] at m
    exact ⟨.void,m⟩
  | pair u v w =>
    rw [forest_base] at m
    exact ⟨.pair u v w,m⟩
  | @merge o α β _ _ _ _ _ _ _ u v t x y =>
    rw [forest_chain _ _ v.taped.built.operator v.taped.built.confined.one] at m
    obtain ⟨b,c⟩ := x (d.sub Set.subset_union_left) (a.left t v.taped.built) m
    obtain ⟨b',c'⟩ := y (d.next t u.taped.span) (fun _ _ h => a _ _ (.inr h)) c
    rw [Structure.nodes,← Nat.add_assoc]
    exact ⟨.merge b b' t,c'⟩
  | @raise o α π p s P₀ A₀ l j v h A e pos held allow legal off cross small range all req x =>
    have r₀ := (isolated (h:=h) held off small).one
    rw [forest_chain _ _ (lift_spin _ _ _ _) r₀,forest_lift] at m
    obtain ⟨b,c⟩ := x d (a.down held v cross) m
    have q := e.taped.read_node d a held cross c
    refine ⟨.raise b pos held allow legal off cross small range all req q,?_⟩
    rw [Structure.nodes,← Nat.add_assoc,f.move req h]
    exact c.next (fun _ u _ z => e.taped.span.past d u z)
      held off small h (fun i => (req.area i).mpr)
  | adjust _ u v x =>
    obtain ⟨b,c⟩ := x d a m
    exact ⟨.adjust b u v,c⟩

theorem Kept.routes (e : Kept κ.Known r 0 α π p s P₀ A₀)
    (w : κ.count = α.nodes) (z : Blank α H) :
    Routed κ (κ.Readout (κ.motion (forestForm H A₀))) r 0 α π p s P₀ A₀ ∧
      κ.Readout (κ.motion (forestForm H A₀)) κ.count Set.univ H := by
  obtain ⟨b,c⟩ := e.walk (κ.follows_motion _) (by intro i h; omega) z (fun _ _ _ => rfl)
  have t := e.taped.read_root z c
  rw [zero_add,← w] at t
  exact ⟨b,t⟩

end

end Spin

end NR53.Wedge
