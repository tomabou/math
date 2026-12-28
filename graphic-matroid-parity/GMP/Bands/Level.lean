import GMP.Rays
import GMP.Panels.ForcedReach

/-!
# Extracting the two types of row registration

An upper or lower name consists of a shell number, a step, and a
Boolean. Exterior rows are in class zero. At any one level, a
nonzero shell number specifies a unique step for each direction.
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

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

def crest (r : Row n m) := (h.word r).shell

def upTag (r : Row n m) : Mark :=
  (h.crest r,(h.word r).step,!turn (h.word r) r.val)

def loTag (r : Row n m) : Mark :=
  (h.crest r,(h.word r).step,turn (h.word r) r.val)

theorem up_mark (on : h.allocatedRow r) (pos : 0 < h.rank r) :
    h.Named (h.upperPort (h.token r)) (h.upTag r) :=
  h.socket_named (e := h.token r) rfl on false (fun _ => pos)

theorem lo_mark (on : h.allocatedRow r) :
    h.Named (h.lowerPort (h.token r)) (h.loTag r) :=
  h.socket_named (e := h.token r) rfl on true (fun e => False.elim (by contradiction))

theorem crest_at (read : h.unpack r = some (.inr v₀)) :
    h.crest r = (h.pin v₀.group v₀.step false).1 := by
  rw [crest,h.word_of read]
  exact congrArg Prod.fst (h.word_position v₀ false)

theorem crest_zero (on : h.allocatedRow r) (root : h.rank r = 0) :
    h.crest r = 0 := by
  rcases read : h.unpack r with _|z|e
  · exact (h.unpack_empty.mp read on).elim
  · rw [crest,h.word_of read]
    rfl
  have pos := e.live.2.1
  have eq := h.degree read
  have lim := h.extent e.live
  unfold indexLevel inAltitude altitude at eq
  omega

theorem mouth_of_crest (on : h.allocatedRow r) (p : 0 < h.crest r) :
    ∃ J, h.Mouth J r ∧ h.crest r = h.topID J := by
  obtain ⟨e,t⟩ := h.unpack_draft (r := r)
    (Nat.pos_of_ne_zero (fun z => p.ne' (h.crest_zero on z)))
  rcases eq : e.group with J | l
  · exact ⟨J,⟨e,t,eq⟩,by rw [h.crest_at t,eq]; rfl⟩
  rw [h.crest_at t,eq] at p
  exact (Nat.lt_irrefl _ p).elim

theorem crest_iff (on : h.allocatedRow r) :
    h.crest r = h.topID J ↔ h.Mouth J r := by
  constructor
  · intro eq
    obtain ⟨K,v,nm⟩ := h.mouth_of_crest on (eq.symm ▸ h.id_pos J)
    exact (h.id_inj (nm.symm.trans eq)) ▸ v
  rintro ⟨u,t,eq⟩
  rw [h.crest_at t,eq]
  rfl

theorem crest_limit (on : h.allocatedRow r) : h.crest r < numRows n m := by
  by_cases pos : 0 < h.crest r
  · obtain ⟨J,_,eq⟩ := h.mouth_of_crest on pos
    have z := h.id_bound (h.bud J.val)
    rw [h.positions.size] at z
    rw [eq,topID]
    unfold numRows numRecords Tree.capacity at *
    omega
  unfold numRows numRecords Tree.capacity
  omega

theorem at_entrance (read : h.unpack r = some (.inr v₀)) (sg : Scene.descends h r) :
    h.upTag r = h.pin v₀.group v₀.step false ∧
    h.loTag r = h.pin v₀.group v₀.step true := by
  rw [upTag,loTag,crest,(h.turn_iff _).mpr sg,h.word_of read]
  exact ⟨h.word_position _ _,h.word_position _ _⟩

theorem at_return (read : h.unpack r = some (.inr v₀)) (sg : ¬Scene.descends h r) :
    h.upTag r = h.pin v₀.group v₀.step true ∧
    h.loTag r = h.pin v₀.group v₀.step false := by
  have o := Bool.eq_false_iff.mpr (mt (h.turn_iff _).mp sg)
  rw [upTag,loTag,crest,o,h.word_of read]
  exact ⟨h.word_position _ _,h.word_position _ _⟩

end GMP.Panels.FrozenChart

/-!
# Entrances and exits at one height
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

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

theorem high_crest (on : h.allocatedRow r) (level : h.rank r = d+1) :
    h.High J d r ↔ h.crest r = h.topID J ∧ (h.upTag r).2.2 = true := by
  rw [High,← h.crest_iff on,← h.turn_iff]
  simp only [upTag,level,true_and,Bool.not_eq_true',Bool.not_eq_true]

theorem low_crest (on : h.allocatedRow r) (level : h.rank r = d+1) :
    h.Low J d r ↔ h.crest r = h.topID J ∧ (h.loTag r).2.2 = true := by
  rw [Low,← h.crest_iff on,← h.turn_iff]
  exact and_congr_right fun _ => and_iff_right level

def suspended (r : Row n m) := Contact.late (h.loTag r)

theorem high_labels (up : h.High J d r) :
    ∃ e, h.unpack r = some (.inr e) ∧ e.group = .inl J ∧
      d+1+(h.base J.val+e.step) = 2*k+2 ∧
      h.upTag r = (h.topID J,e.step,true) ∧ h.loTag r = (h.topID J,e.step,false) := by
  obtain ⟨u,read,eq,bnd⟩ := up.facts
  have z := h.at_return read up.2.2
  rw [eq] at z
  exact ⟨u,read,eq,bnd,z⟩

theorem low_labels (lo : h.Low J d r) :
    ∃ e, h.unpack r = some (.inr e) ∧ e.group = .inl J ∧
      h.base J.val+e.step = d+1 ∧
      h.upTag r = (h.topID J,e.step,false) ∧ h.loTag r = (h.topID J,e.step,true) := by
  obtain ⟨u,read,eq,bnd,_⟩ := lo.facts
  have z := h.at_entrance read lo.2.2
  rw [eq] at z
  exact ⟨u,read,eq,bnd,z⟩

theorem suspended_iff (on : h.allocatedRow r) :
    h.suspended r = true ↔ 0 < h.crest r ∧ ¬Scene.descends h r := by
  constructor
  · intro p
    obtain ⟨J,j,_,_,_,eq⟩ := (h.lo_mark on).postponed p
    have ct : h.crest r = h.topID J := congrArg Prod.fst eq
    rw [ct,← h.turn_iff]
    have tf : turn (h.word r) r.val = false := congrArg (fun z => z.2.2) eq
    exact ⟨h.id_pos J,by rw [tf]; decide⟩
  rintro ⟨pos,up⟩
  obtain ⟨J,mouth,_⟩ := h.mouth_of_crest on pos
  have ht := Nat.pos_of_ne_zero (fun z => pos.ne' (h.crest_zero on z))
  have cap := h.rank_bound r
  obtain ⟨e,_,_,bnd,_,eq⟩ := h.high_labels
    (show h.High J (h.rank r-1) r from ⟨mouth,by omega,up⟩)
  have le := h.start_le (h.peak J)
  rw [suspended,eq]
  exact decide_eq_true (by omega : 1 < e.step)

theorem ordinary_at (on : h.allocatedRow r)
    (lo : h.suspended r = false) (name : h.crest r = h.topID J) :
    0 < h.rank r ∧ Scene.descends h r := by
  have pos := (h.id_pos J).trans_eq name.symm
  have active := Bool.eq_false_iff.mp lo
  exact ⟨Nat.pos_of_ne_zero (fun z => pos.ne' (h.crest_zero on z)),
    not_not.mp (fun a => active ((h.suspended_iff on).mpr ⟨pos,a⟩))⟩

theorem hung_at (on : h.allocatedRow r) (hi : h.suspended r = true) :
    ∃ J, h.High J (h.rank r-1) r := by
  obtain ⟨p,up⟩ := (h.suspended_iff on).mp hi
  obtain ⟨J,w,_⟩ := h.mouth_of_crest on p
  have hp := Nat.pos_of_ne_zero (fun z => p.ne' (h.crest_zero on z))
  exact ⟨J,w,by omega,up⟩

end GMP.Panels.FrozenChart

/-!
# When a query can be answered by a class lookup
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

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

namespace Bag

variable {h} (B : h.Bag)

theorem kept_at (decr : (B.view ε).initial.Refines D₁) (kept : D₁.keep r = true) :
    B.sense ε r := of_decide_eq_true (decr.kept r kept)

theorem free_grade (l : B.sense ε r) (read : h.unpack r = some (.inr v₀))
    (id : v₀.group = .inl J) :
    B.count (.inl J) < v₀.step ∧ B.height J ≤ k := by
  have live := (B.at_draft read).mp l
  unfold usable at live
  rw [id] at live
  have ok := B.at_shell.mp live
  refine ⟨ok.1,le_of_not_gt fun hi => ?_⟩
  have b := h.start_le (h.peak J)
  exact ok.2.1 ⟨by unfold height at hi; omega,.inr hi⟩

theorem at_low (l : B.sense ε r) (p : h.Low J d r) : B.height J < d+1 := by
  obtain ⟨e,read,id,grade,_⟩ := p.facts
  unfold height
  have := (B.free_grade l read id).1
  omega

theorem at_high (l : B.sense ε r) (gr : h.rank r ≤ k) (p : h.High J d r) :
    ∃ j, B.count (.inl J) + 1 < j ∧
      h.lowerPort (h.token r) = h.inlet (.inl J) j := by
  obtain ⟨e,read,id,grade⟩ := p.facts
  have lim := (B.free_grade l read id).2
  have hh := p.2.1
  unfold height at lim
  refine ⟨e.step,by omega,?_⟩
  rw [Scene.bottom_inlet (e := h.token r) read p.2.2,id]

def Latched (r : Row n m) := ∃ J d, B.height J < d ∧ h.Low J d r

theorem latched_of (level : h.rank r = d+1) (on : B.Latched r) :
    ∃ J, B.height J < d ∧ h.Low J d r := by
  obtain ⟨J,i,t,s⟩ := on
  obtain rfl := Nat.succ.inj (level.symm.trans s.2.1)
  exact ⟨J,t,s⟩

theorem forced_iff (on : B.sense ε r) (other : B.sense ε w) (le : h.rank r = h.rank w) :
    B.forced r w ↔ B.Latched w ∧ h.crest r = h.crest w ∧
      (h.upTag r).2.2 = true := by
  constructor
  · rintro ⟨J,i,t,s,u⟩
    obtain ⟨left,ex⟩ := (h.high_crest (B.known on) s.2.1).mp s
    exact ⟨⟨J,i,t,u⟩,left.trans ((h.crest_iff (B.known other)).mpr u.1).symm,ex⟩
  rintro ⟨⟨J,i,t,s⟩,same,ex⟩
  exact ⟨J,i,t,(h.high_crest (B.known on) (le.trans s.2.1)).mpr
    ⟨same.trans ((h.crest_iff (B.known other)).mpr s.1),ex⟩,s⟩

theorem forced_latched (v : B.forced r w) : B.Latched w := by
  obtain ⟨J,d,t,_,lo⟩ := v
  exact ⟨J,d,t,lo⟩

theorem latched_link (level : h.rank r = d+1) (live : B.Latched r) :
    ∃ J, B.height J < d ∧ h.Low J d r ∧ Contact.late (h.upTag r) = true ∧
      ∀ y, B.table (h.upperPort (h.token r)) y = h.plate (h.upperPort (h.token r)) y := by
  obtain ⟨J,b,lo⟩ := B.latched_of level live
  obtain ⟨e,read,id,grade,label,_⟩ := h.low_labels lo
  have lt : B.count (.inl J)+1 < e.step := by unfold height at b; omega
  refine ⟨J,b,lo,?_,?_⟩
  · rw [label]
    exact decide_eq_true (by omega : 1 < e.step)
  intro y
  rw [Scene.top_inlet (e := h.token r) read lo.2.2,id,B.private_contact lt]

end Bag
end GMP.Panels.FrozenChart
