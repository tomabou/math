import GMP.Stable
import GMP.Rays.Answer

/-!
# No inactive completion column occurs in a live stencil
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {P₁ P₂ : Pole}
  {T : Plugs.Cache} {F : Commit.Face (Flag n m)} {o₁ o₂ : Flag n m}

open GMP.Rays GMP.Refresh
variable {α β : Ticket} {u v : Couple} {rank : ℕ → ℕ}

theorem ordinary_unit (l : B.Unused c₁)
    (nz : h.ordinarySignal c₁ (unitRow m (2*m+n) z₀) ≠ 0) :
    z₀ ∈ B.free := by
  obtain ⟨q,eq,_,hit⟩ := h.signal_now nz
  cases l with
  | source z free =>
    cases eq
    change atom (unitRow m (2*m+n) z) (unitRow m (2*m+n) z₀) ≠ 0 at hit
    obtain rfl : z = z₀ := by simpa [atom,unitRow] using hit
    exact free
  | enter g j live new =>
    cases eq
    change atom (h.first g) (unitRow m (2*m+n) z₀) ≠ 0 at hit
    have bad : h.first g = unitRow m (2*m+n) z₀ := by simpa [atom] using hit
    rcases g with J|p
    · exact (h.source_not_bud (h.peak J) z₀ bad.symm).elim
    cases bad
  | leave e b new =>
    cases eq
    have area := h.encoding_scope (b := b) (x := unitRow m (2*m+n) z₀) e.exit hit
    rcases g : e.group with J|p <;> rw [g,zoneOf] at area
    · exact (h.outside_source (h.peak J) z₀ area).elim
    cases area

theorem stencil_ground (ok : Valid h L) (l : B.Unused c₁) (nz : h.stencil c₁ x ≠ 0) :
    Ground h.roots x := by
  have major := B.stencil_major l nz
  rcases x with e|z|u
  · trivial
  · obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
    have live := left_ne_zero_of_mul hit
    have vis := right_ne_zero_of_mul hit
    rcases B.signal_area l live with ⟨real,ex,_⟩ | ⟨J,_,block⟩
    · rw [h.unaltered ok.lineage real ex] at vis
      obtain rfl : y = inr (inl z) := by simpa [atom] using vis
      exact (mem_sdiff.mp (B.ordinary_unit (z₀ := z) l live)).1
    have near := (h.in_block (h.peak J)).mp
      ((h.glyph_block ok (glyph_uses vis)).symm.trans block)
    exact (h.outside_source (h.peak J) z (near.resolve_right (h.source_not_bud (h.peak J) z))).elim
  exact major.elim

theorem U_ground (mem : x ∈ B.U) : Ground h.roots x := by
  rcases mem_union.mp mem with p|z
  · obtain ⟨i,_,b,rfl⟩ := h.original_iff.mp p
    trivial
  obtain ⟨i,used,rfl⟩ := mem_image.mp z
  exact B.sub used

structure Labels (α : Ticket) : Prop where
  correct : α.2 = 0 ∨ ∃ x, num x = α.2 ∧ Ground h.roots x ∧ B.basisFlag x = α.1

theorem ticket_bound (e : B.Labels α) : Allowed n m α := by
  rw [Allowed]
  rcases e.correct with eq | ⟨x,eq,mem,_⟩
  · rw [eq]
    exact Nat.zero_le _
  rw [← eq,← edgeNo_num x]
  exact mem.bound

end Bag
end GMP.Panels.FrozenChart

/-!
# Realizing a two-by-two physical product in the current tour
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {P₁ P₂ : Pole}
  {T : Plugs.Cache} {F : Commit.Face (Flag n m)} {o₁ o₂ : Flag n m}

open GMP.Rays GMP.Refresh
variable {α β : Ticket} {u v : Couple} {rank : ℕ → ℕ}

open Matrix

structure Carries (u : Couple) (C : SignalSpace n m) : Prop where
  left : B.Labels u.1
  right : B.Labels u.2
  value : C = h.readUnits (u.1.2,u.2.2)

theorem Carries.bound {B : h.Bag} (a : B.Carries u C) : Rays.bounded n m u :=
  ⟨B.ticket_bound a.left,B.ticket_bound a.right⟩

theorem impressed (showing : Tour.Realizes G B.activeAt rot rank)
    (l : B.Labels α) (r : B.Labels β) :
    Rays.contact (imprint rank n α,imprint rank n β) =
      unitOf α.2 ⬝ᵥ B.current *ᵥ unitOf β.2 := by
  have nil : (@unitOf n m 0) = 0 := funext unitOf_zero
  obtain ⟨b,i⟩ := α
  obtain ⟨c,j⟩ := β
  rcases l.correct with eq|⟨x,eq,mx,flagX⟩
  · change i = 0 at eq
    subst i
    rw [absent_left,nil,zero_dotProduct]
  rcases r.correct with f|⟨y,f,my,flagY⟩
  · change j = 0 at f
    subst j
    rw [Rays.symmetry,absent_left,nil,mulVec_zero,dotProduct_zero]
  change num x = i at eq
  change num y = j at f
  change B.basisFlag x = b at flagX
  change B.basisFlag y = c at flagY
  subst i j
  rw [show unitOf (num x) = atom x from funext (unitOf_name x),
    show unitOf (num y) = atom y from funext (unitOf_name y),
    test_atom,mulVec,dotProduct_comm,test_atom]
  change _ = B.current x y
  rw [← edgeNo_num x,← edgeNo_num y]
  cases b <;> cases c
  · rw [B.current_same (flagX.trans flagY.symm)]
    rfl
  · rw [Rays.symmetry,Rays.orient,B.current_sym,B.lookup_entry showing flagY flagX mx]
  · rw [Rays.orient,B.lookup_entry showing flagX flagY my]
  rw [B.current_same (flagX.trans flagY.symm)]
  rfl

theorem stamped_product (showing : Tour.Realizes G B.activeAt rot rank)
    (l : B.Carries u C) (r : B.Carries v E) :
    Rays.inner (images rank n u,images rank n v) = C ⬝ᵥ B.current *ᵥ E := by
  simp only [Rays.inner,images,total,Rays.plus,B.impressed showing l.left r.left,
    B.impressed showing l.left r.right,B.impressed showing l.right r.left,
    B.impressed showing l.right r.right,l.value,r.value,readUnits,mulVec_add,
    add_dotProduct,dotProduct_add]
  ac_rfl

end Bag
end GMP.Panels.FrozenChart

/-!
# Turning a surviving two-unit probe into oriented tickets

The two stored names may cancel. We first replace coincident names
by zeros, so that every surviving name is individually in the
support. Under S its original tree membership is still current.
-/

namespace GMP.Rays

open GMP.Queries.Digit GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode

variable {E X Y : Type} {n m c d i j k : ℕ}
  {reader : E → Digit} {e : E} {rank : ℕ → ℕ}

open GMP.Plugs

def label (a : Array Tree.Row) (i : ℕ) : Ticket := ((Tree.row a i).1,i)

def tags (z : Array Tree.Row × Units) : Couple :=
  if z.2.1 = z.2.2 then ((false,0),false,0)
  else (label z.1 z.2.1,label z.1 z.2.2)

def tagCode : Formula Bit tags := by fixed_formula

def request (z : Array Tree.Row × Contact.Details) :=
  (tags (z.1,z.2.1.1.2),tags (z.1,z.2.1.2.2))

def tagBoth : Formula Bit request := by fixed_formula [tagCode]

end GMP.Rays

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {P₁ P₂ : Pole}
  {T : Plugs.Cache} {F : Commit.Face (Flag n m)} {o₁ o₂ : Flag n m}

open GMP.Rays GMP.Refresh
variable {α β : Ticket} {u v : Couple} {rank : ℕ → ℕ}

theorem chart_side (T : Tree.Chart G s R) (x : Node n m) :
    (Tree.row R (num x)).1 = Refresh.chosen s h.roots x := by
  rcases x with ⟨i,b⟩|z|⟨i,b⟩
  · by_cases a : i ∈ s
    · rw [num,T.selected _ (Instance.mem_positions.mpr a),Refresh.chosen]
      exact (decide_eq_true a).symm
    rw [num,T.other _ (mt Instance.mem_positions.mp a),Refresh.chosen]
    exact (decide_eq_false a).symm
  · have eq := Roots.chart_active T h.hs z
    rw [num,Refresh.chosen]
    by_cases a : T.c z = z
    · rw [T.root z a]
      exact (decide_eq_true (eq.mpr a)).symm
    rw [T.inactive _ a]
    exact (decide_eq_false (mt eq.mp a)).symm
  rw [num,T.aux _ (by unfold aux; omega)]
  rfl

theorem live_label (T : Tree.Chart G s R) (lib : Valid h L)
    (l : B.Admitted false c₁) (name : h.Primary i)
    (present : ∀ x, num x = i → h.stencil c₁ x ≠ 0) :
    B.Labels (Rays.label R i) := by
  rcases name with eq|⟨x,eq,_⟩
  · exact ⟨.inl eq⟩
  have nz := present x eq
  have stable := (not_ne_iff.mp (mt (B.swap_iff x).mpr (l.misses lib nz)))
  exact ⟨.inr ⟨x,eq,B.stencil_ground lib l.unused nz,
    stable.symm.trans ((chart_side (h := h) T x).symm.trans (by rw [eq]; rfl))⟩⟩

theorem tickets (T : Tree.Chart G s R) (lib : Valid h L)
    (l : B.Admitted false c₁) (shown : h.Shows p₁ (h.stencil c₁)) :
    B.Carries (tags (R,p₁)) (h.stencil c₁) := by
  rw [tags]
  split
  · next same =>
    refine ⟨⟨.inl rfl⟩,⟨.inl rfl⟩,?_⟩
    change p₁.1 = p₁.2 at same
    rw [shown.value,readUnits,same]
    funext x
    simp [readUnits,CharTwo.add_self_eq_zero]
  next ne =>
    change p₁.1 ≠ p₁.2 at ne
    refine ⟨B.live_label T lib l shown.left ?_,B.live_label T lib l shown.right ?_,shown.value⟩
    · intro x eq
      rw [shown.value,readUnits,Pi.add_apply,unitOf,unitOf,ite_eq_left eq.symm,
        ite_eq_right (fun e => ne (eq.symm.trans e.symm)),add_zero]
      exact one_ne_zero
    intro x eq
    rw [shown.value,readUnits,Pi.add_apply,unitOf,unitOf,
      ite_eq_right (fun e => ne (e.trans eq)),ite_eq_left eq.symm,zero_add]
    exact one_ne_zero

end Bag
end GMP.Panels.FrozenChart
