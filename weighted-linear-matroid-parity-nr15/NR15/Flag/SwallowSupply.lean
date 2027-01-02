import NR15.Flag.SwallowFiled
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

namespace Edition
variable (v : Edition d₀ Z₀ P (e.room q) v₀) (q₂ : root e.p q)
local notation "Y₁" => (Flock.settled e.p d₀.Y (e.room q))
local notation "Q₁" => (Flock.guests e.p q e.code e.s d₀.A)
local notation "P₁" => (Q₁ ⊔ fieldRows e.s e.ξ Y₁)

include v

theorem opened (h : under e.p q r) (c : Child e.p r q₀) (l : rank e.p q₀ < rank e.p q) :
    ∃ a : Receipt e q₀, Published d₀ v₀ a :=
  (v.records q₀ ⟨Flock.branch c (l.trans_eq h.2.1),Flock.lower l⟩).imp fun _ r => r.1

include q₂

theorem outside :
    OutsideData e.p q e.V e.s e.E Y₁ Q₁ e.code e.stamp v₀.1 v₀.2.1 (e.cutoff q) := by
  constructor
  · exact fun c i h => .inl ⟨i,mem_univ _,rfl,h,rfl⟩
  · intro r h i f z j g
    exact Flock.settled_empty (fun _ u => Flock.tiny q₂ h f z g u) _
  · intro r h z u l
    obtain ⟨a,y⟩ := v.opened h u l
    exact y.ownership
  · intro r h z u l
    obtain ⟨a,y⟩ := v.opened h u l
    exact y.clock.trans (e.sent (Flock.lower l))
  intro r h z u l
  obtain ⟨a,y⟩ := v.opened h u l
  refine ⟨a.out,y.ledger,?_,?_⟩
  · intro i c g
    rw [y.card]
    exact .inr ⟨z,y.root,l,by rw [y.arms];exact a.delivered i c g⟩
  intro j m
  have atRow : Y₁ j = d₀.Y z j := Flock.settled_top ⟨y.root,Flock.lower l⟩ m
    (fun _ v b => Flock.direct q₂ h u l m v b) _
  rw [atRow,y.entire,a.on_row]

theorem welcome : Welcome e.p q e.s e.Ψ e.ξ Y₁ P₁ Q₁ e.code v₀.1 v₀.2.2.1 := by
  refine ⟨le_sup_left,fun i c h => .inr ⟨i,mem_univ _,rfl,h,rfl⟩,?_,
    v.trial q q₂ le_rfl,?_,?_⟩
  · intro r u i m
    exact Flock.settled_empty (fun _ t => Flock.blocked q₂ u m t) _
  · intro r u c j m h
    exact ⟨_,.inl ⟨j,mem_univ _,rfl,h,rfl⟩,fun _ y d t => v.raw y d j (t.dom m)⟩
  intro r u z h l c j m
  obtain ⟨a,y⟩ := v.opened u h l
  rw [y.card,a.packet_eq] at m
  have w : ∃ b, cargo e.E a.out c j b := ⟨_,m,rfl⟩
  obtain ⟨b,f⟩ := w
  refine ⟨b,.inr ⟨z,y.root,l,by rw [y.arms];exact a.belongs f⟩,?_⟩
  rintro rfl
  exact (y.trial j b f).parent h

theorem supply :
    Supply e.a e.p q e.V e.s e.E e.Ψ e.ξ Y₁ P₁ Q₁ e.code e.stamp
      v₀.1 v₀.2.1 (e.cutoff q) v₀.2.2.1 := by
  refine ⟨v.outside q₂,v.welcome q₂,v.leaves,e.enough.trans (e.level_le _),e.keys.remote ?_⟩
  intro r h l
  obtain ⟨a,y,_⟩ := v.records r ⟨h,Flock.lower l⟩
  rw [y.arms]
  exact a.full.toSecure

theorem prepare :
    ∃ u : Launch e q, Ready d₀ u ∧ u.z = v₀.1 ∧ u.Z = v₀.2.1 ∧ u.L = v₀.2.2.1 := by
  obtain ⟨seed,g⟩ := launched (r₁':=e.r) e.env.age e.env.inc e.env.dye (v.outside q₂)
    e.env.walk e.env.broad e.fit.dim e.env.high v.leaves e.env.worth (e.first q)
  exact ⟨⟨Y₁,Q₁,_,_,_,seed,v.supply q₂,g⟩,⟨q₂,rfl,fun _ _ => rfl⟩,rfl,rfl,rfl⟩
end Edition
end NR15.Flag.Aux.Vessel.Win
