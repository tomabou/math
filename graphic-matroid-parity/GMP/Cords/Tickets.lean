import GMP.Bands.Match
import GMP.Panels.VectorAge
import GMP.Panels.VectorPolarity

/-!
# A live terminal determines its side by its age

Both ends of a private link have the same age modulo two.
The two ends of a query across consecutive levels have opposite
parity. No tree search is needed to compute these bits.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

theorem issued_polarity (live : h.present g j) :
    ((j-1)%2 = h.tipColor g ↔ h.altitude g j % 2 = 0) := by
  have odd' := live.1
  rw [odd,GMP.Shell.Layout.odd,h.positions.side] at odd'
  change h.level (h.first g) % 2 = 0 ↔ _ at odd'
  have cap := h.first_range g
  have pos := live.2.1
  unfold tipColor side altitude birth
  cases a : (config G.matrix s).base (h.first g) <;>
    rw [a] at odd' <;> simp at odd' ⊢ <;> omega

theorem port_polarity (live : h.present g j) :
    h.polarity (h.inlet g j) = decide (h.age (h.inlet g j) % 2 = 0) := by
  rw [h.age_in live.2.1]
  have eq : h.inAltitude g j % 2 = h.altitude g j % 2 := by
    have := h.extent live
    unfold inAltitude altitude
    omega
  rw [eq]
  simp [inlet,polarity,Layout.color,h.issued_polarity live]

theorem board_polarity (live : h.present g j) (C : SignalSpace n m) :
    h.polarity (h.outlet g j C) = decide (h.age (h.outlet g j C) % 2 = 0) := by
  rw [h.age_out live.2.1]
  simp [outlet,polarity,Layout.color,Layout.exterior,h.issued_polarity live]

theorem ground_side (ok : Ground h.roots x) :
    Refresh.chosen s h.roots x = (config G.matrix s).base x := by
  rcases x with ⟨p,b⟩|z|u
  · rfl
  · exact decide_eq_true ok
  cases ok

namespace Bag

variable {h} (B : h.Bag)

theorem Unused.polarity_eq {B : h.Bag} (valid : B.Unused c₁) :
    h.polarity c₁ = decide (h.age c₁ % 2 = 0) := by
  cases valid with
  | source z _ => rfl
  | enter g j issued new => exact h.port_polarity issued
  | leave e b new => exact h.board_polarity e.live _

theorem lifted_side (lib : Valid h L) (l : B.Unused c₁) (nz : B.lifted c₁ x ≠ 0) :
    Ground h.roots x ∧ B.basisFlag x = decide (h.age c₁ % 2 = 0) := by
  rw [← l.polarity_eq]
  rw [lifted,Refresh.mix] at nz
  split at nz
  · next mem =>
    have gr := B.U_ground mem
    have diff := (B.swap_iff x).mp mem
    rw [h.ground_side gr] at diff
    have ne := B.offset_side lib.lineage nz
    refine ⟨gr,?_⟩
    cases b : (config G.matrix s).base x <;> rw [b] at diff ne <;>
      simp at diff ne <;> exact diff.trans ne.symm
  next mem =>
    have gr := B.stencil_ground lib l nz
    exact ⟨gr,(not_ne_iff.mp (mt (B.swap_iff x).mpr mem)).symm.trans
      ((h.ground_side gr).trans (h.stencil_side nz))⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# The geometric term on an unclipped comparison under S
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

theorem strip_joint (l : h.allocatedRow r) (s : h.allocatedRow w)
    (level : h.rank r = h.rank w+1) (first : Contact.late (h.upTag r) = false)
    (plain : h.suspended w = false) (far : h.Apart r w) :
    h.plate (h.upperPort (h.token r)) (h.lowerPort (h.token w)) =
      h.rawProduct (h.upperPort (h.token r)) (h.lowerPort (h.token w)) := by
  have same : Contact.common (h.upTag r) (h.loTag w) = false := by
    rcases far with z|ne
    · simp [Contact.common,upTag,z]
    simp [Contact.common,upTag,loTag,Ne.symm ne]
  unfold suspended at plain
  have pos : 0 < h.rank r := by omega
  have tie : h.age (h.upperPort (h.token r)) + h.age (h.lowerPort (h.token w)) = 2*k+1 := by
    change h.age (h.upper r false) + h.age (h.lowerFace w false) = _
    rw [h.lower_age]
    have := h.upper_age pos false
    omega
  rw [← (h.up_mark l pos).joined (h.lo_mark s) tie]
  simp only [joinAt,first,plain,same,Bool.false_eq_true,ite_false]

theorem age_socket (shape : b = false → 0 < h.rank r) :
    h.age (h.socket b (h.token r)) % 2 = h.rank r % 2 := by
  cases b with
  | true => exact congrArg (· % 2) (h.lower_age r false)
  | false =>
    change h.age (h.upper r false) % 2 = _
    have := h.upper_age (shape rfl) false
    omega

namespace Bag

variable {h} (B : h.Bag)

theorem material (lib : Valid h L)
    (l : B.sense false r) (s : B.sense false w) (level : h.rank r = h.rank w+1)
    (plain : h.suspended w = false) (free : ¬B.Latched r) (far : h.Apart r w) :
    (B.view false).virtual.A r w =
      h.stencil (h.upperPort (h.token r)) ⬝ᵥ B.current *ᵥ h.stencil (h.lowerPort (h.token w)) := by
  have pos : 0 < h.rank r := by omega
  have off := Bool.eq_false_iff.mpr (mt (B.earlier l level).mp free)
  have eq := h.strip_joint (B.known l) (B.known s) level off plain far
  have left : B.Admitted false (h.upperPort (h.token r)) :=
    B.admit_socket (e := h.token r) rfl l false (fun _ => pos)
  have right : B.Admitted false (h.lowerPort (h.token w)) :=
    B.admit_socket (e := h.token w) rfl s true (by simp)
  have tie : h.age (h.upperPort (h.token r)) + h.age (h.lowerPort (h.token w)) = 2*k+1 := by
    change h.age (h.upper r false) + h.age (h.lowerFace w false) = _
    rw [h.lower_age]
    have := h.upper_age pos false
    omega
  rw [B.corner l s level]
  rw [left.formula right lib tie,eq,CharTwo.add_self_eq_zero,add_zero]

end Bag
end GMP.Panels.FrozenChart

/-!
# Two physical names of one parity

Cancel two equal names before reading a side. Each surviving
name is individually in the support and receives the prescribed
side. In particular no side is inferred from a cancelled entry.
-/

namespace GMP.Cords

open GMP.Queries.Digit (Bit)

open GMP.Cost GMP.Near.Fixed GMP.Rays GMP.Plugs GMP.Shell GMP.Shell.Meta

def sign (z : Bool × Units) : Couple :=
  if z.2.1 = z.2.2 then ((z.1,0),z.1,0)
  else ((z.1,z.2.1),z.1,z.2.2)

def signCode : Formula Bit sign := by fixed_formula

def issue (z : Record × Bool × ℕ) :=
  sign (decide ((Meta.readAt z.1.1 z.2.2).level % 2 = 0),Plugs.access z)

def issueCode : Formula Bit issue := by fixed_formula [signCode,accessCode]

def Uniform (q : Couple) (b : Bool) := q.1.1 = b ∧ q.2.1 = b

theorem same (b : Bool) (w : Units) : Uniform (sign (b,w)) b := by
  unfold sign
  split <;> exact ⟨rfl,rfl⟩

end GMP.Cords

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords

def ticketList (h : FrozenChart G s t k a) (S : Plugs.Store) (b : Bool) (r : Row n m) :=
  Cords.issue ((h.pack.1.1,S),b,r.val)

theorem list_side (S : Plugs.Store) (b : Bool) (r : Row n m) :
    Uniform (h.ticketList S b r) (decide (h.rank r % 2 = 0)) :=
  Cords.same _ _

namespace Bag

variable {h} (B : h.Bag)

theorem as_label (p : h.Primary i) (hit : ∀ x, num x = i → C x ≠ 0)
    (law : ∀ x, C x ≠ 0 → Ground h.roots x ∧ B.basisFlag x = b) :
    B.Labels (b,i) := by
  rcases p with nil|⟨x,eq,_⟩
  · exact ⟨.inl nil⟩
  exact ⟨.inr ⟨x,eq,law x (hit x eq)⟩⟩

theorem as_pair (shown : h.Shows p₁ C)
    (law : ∀ x, C x ≠ 0 → Ground h.roots x ∧ B.basisFlag x = b) :
    B.Carries (Cords.sign (b,p₁)) C := by
  rw [Cords.sign]
  split
  · next same =>
    refine ⟨⟨.inl rfl⟩,⟨.inl rfl⟩,?_⟩
    change p₁.1 = p₁.2 at same
    rw [shown.value,readUnits,same]
    funext x
    simp [readUnits,CharTwo.add_self_eq_zero]
  next ne =>
    change p₁.1 ≠ p₁.2 at ne
    refine ⟨B.as_label shown.left ?_ law,B.as_label shown.right ?_ law,shown.value⟩
    · intro x eq
      rw [shown.value,readUnits,Pi.add_apply,unitOf,unitOf,ite_eq_left eq.symm,
        ite_eq_right (fun e => ne (eq.symm.trans e.symm)),add_zero]
      exact one_ne_zero
    intro x eq
    rw [shown.value,readUnits,Pi.add_apply,unitOf,unitOf,
      ite_eq_right (fun e => ne (e.trans eq)),ite_eq_left eq.symm,zero_add]
    exact one_ne_zero

theorem admit_list (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (on : B.sense false r) (b : Bool) (shape : b = false → 0 < h.rank r) :
    B.Carries (h.ticketList S b r) (h.stencil (h.socket b (h.token r))) := by
  refine B.as_pair (b := decide (h.rank r % 2 = 0))
    (h.virtual_access lib stored (B.known on) b shape) ?_
  intro x nz
  have valid := B.admit_socket (e := h.token r) rfl on b shape
  rw [← valid.lifted_stencil lib] at nz
  rw [← h.age_socket shape]
  exact B.lifted_side lib valid.unused nz

end Bag
end GMP.Panels.FrozenChart
