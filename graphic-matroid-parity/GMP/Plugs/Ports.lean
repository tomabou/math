import GMP.Plugs.Generate
import GMP.Recover.Jump
import GMP.Common.ScanSignal
import GMP.Mutual.Exit

/-!
# Two numerical names for a physical column

The values used by the routine are natural-number indices. Each
refers to an input endpoint or a vertex, with zero reserved for
a missing name. No equality test on a whole column is needed.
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

def Primary (i : ℕ) := i = 0 ∨ ∃ x, num x = i ∧ h.major x

def readUnits (_h : FrozenChart G s t k a) (w : Units) : SignalSpace n m :=
  unitOf w.1 + unitOf w.2

structure Shows (w : Units) (C : SignalSpace n m) : Prop where
  left : h.Primary w.1
  right : h.Primary w.2
  value : C = h.readUnits w

theorem shows_nil : h.Shows (0,0) 0 := by
  refine ⟨.inl rfl,.inl rfl,?_⟩
  funext x
  simp [readUnits]

theorem shows_vacant : h.Shows (units L 0) (h.coefficients 0) := by
  rw [show h.coefficients 0 = 0 by ext; simp [coefficients]]
  exact h.shows_nil

theorem primary_symbol (ok : t.known x = true ∨ h.major x)
    (hit : ∀ y, q = some y → Physical.Uses (h.code x) y) :
    h.Primary (Probe.symbol q) := by
  rcases q with _|y
  · exact .inl rfl
  exact .inr ⟨y,rfl,h.glyph_major ok (hit _ rfl)⟩

theorem read_glyph (q : Option (Node n m)) (y : Node n m) :
    (if q = some y then (1:Bit) else 0) = unitOf (Probe.symbol q) y := by
  rcases q with _|u
  · exact (unitOf_zero y).symm
  symm
  rw [show Probe.symbol (some u) = num u by rfl,unitOf_name]
  simp [atom]

theorem ordinary_units (lib : Valid h L) (ok : t.known x = true ∨ h.major x) :
    h.Shows (units L (num x)) (h.coefficients (atom x)) := by
  rw [units,ite_eq_right (positive x).ne',lib.codes,h.singleton_value]
  refine ⟨h.primary_symbol (q := (h.code x).1) ok (fun _ e => .inl e),
    h.primary_symbol (q := (h.code x).2) ok (fun _ e => .inr e),?_⟩
  funext y
  exact congrArg₂ (· + ·) (read_glyph _ y) (read_glyph _ y)

theorem major_name (old : Original G s i) : h.Primary i := by
  rcases old with nil|⟨v,e,r⟩
  · exact .inl nil
  exact .inr ⟨v,e,h.primary v r⟩

theorem transformed_units (lib : Valid h L) (sc : h.scanned J j x)
    (high : k < h.level x) :
    h.Shows (Common.names (L,(units L (num x)).1,innermost (L,num x),h.level x)).1.2
      (h.coefficients (h.unitBasis x)) := by
  obtain ⟨i,v,hard,fst,atX⟩ := h.scan_switch lib sc high
  obtain ⟨r,q⟩ := h.high_names lib
  rw [units,ite_eq_right (positive x).ne',lib.codes,h.inner_at lib,atX,Probe.encode,fst]
  obtain ⟨_,a,b,_,value⟩ := q _ _ hard _ fst
  exact ⟨h.major_name a,h.major_name b,value⟩

end GMP.Panels.FrozenChart

/-!
# Numerical records for entrances, loose pairs and sources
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

open Face.Stair

theorem vector_atom {u : h.Trace}
    (eq : Layout.argument h.ports.bud h.ports.src u = atom x)
    (ok : h.ports.allowed u x) :
    h.ports.vector u = atom x := by
  funext y
  rw [Layout.Ports.vector,eq]
  split
  · rfl
  next off => exact (ite_eq_right (show x ≠ y from fun e => off (e ▸ ok))).symm

theorem source_units (lib : Valid h L) (mem : z₀ ∈ h.roots) :
    h.Shows (units L (num (unitRow m (2*m+n) z₀))) (h.stencil (h.supply z₀)) := by
  have ok : h.ports.allowed (.inr (.inr z₀)) (unitRow m (2*m+n) z₀) :=
    ⟨h.source_level mem,rfl⟩
  have eq : h.ordinarySignal (h.supply z₀) = atom (unitRow m (2*m+n) z₀) :=
    h.vector_atom rfl ok
  rw [stencil,eq]
  exact h.ordinary_units lib (.inr trivial)

theorem entrance_units (lib : Valid h L) (pos : 0 < j) (g : h.Group) :
    h.Shows (units L (if j = 1 then num (h.first g) else 0)) (h.stencil (h.inlet g j)) := by
  have ok : t.known (h.first g) = true ∨ h.major (h.first g) := by
    cases g with
    | inl J => exact .inl (h.pending (h.peak J)).1.1
    | inr p => exact .inr trivial
  by_cases front : j = 1
  · subst j
    have f : h.future (.inl (g,1-1,0)) = false := rfl
    have eq : h.ordinarySignal (h.inlet g 1) = atom (h.first g) := by
      rw [inlet,ordinarySignal,ite_eq_right (fun b => Bool.false_ne_true (f.symm.trans b))]
      exact h.vector_atom rfl (h.first_allowed g)
    rw [ite_eq_left rfl,stencil,eq]
    exact h.ordinary_units lib ok
  have lat : h.future (.inl (g,j-1,0)) = true := decide_eq_true (show j-1 ≠ 0 by omega)
  rw [ite_eq_right front,stencil,inlet,ordinarySignal,ite_eq_left lat]
  exact h.shows_vacant

theorem direct_units (lib : Valid h L) (p : h.Loose) :
    h.Shows (units L (2*p.val.val+2)) (h.stencil (h.outlet (.inr p) 1 (h.directVector p))) := by
  have len : h.lengths univ (.inr p) = 1 := by simp [h.loose_length]
  have pos : 0 < h.lengths univ (.inr p) := by omega
  have hit : h.last (.inr p) univ (.inl (p.val,true)) ≠ 0 := by simp [last,atom]
  have ok := h.last_allowed pos hit 0
  rw [len] at ok
  have gate : h.gate (.inr p) 1 (.inl (p.val,true)) := ok
  rw [stencil,h.exit_signal,directVector,h.scaled_atom,ite_eq_left gate]
  exact h.ordinary_units lib (x := .inl (p.val,true)) (.inr trivial)

theorem nil_units (J : h.Peak) (j : ℕ) :
    h.Shows (units L 0) (h.stencil (h.outlet (.inl J) j 0)) := by
  rw [stencil,h.exit_signal,map_zero]
  exact h.shows_vacant

end GMP.Panels.FrozenChart

/-!
# Relating a pair of physical probes to the public metadata
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

def target (k : ℕ) (L : Library) (a : Meta) : Units :=
  let x := exitName a
  let g := (packet (L.1,x)).2.2.2.1
  if a.kind = 3 ∧ k < g then
    (Common.names (L,(units L x).1,innermost (L,x),g)).1.2
  else units L x

theorem classified (k : ℕ) (L : Library) (A : Array Meta) (i : ℕ) :
    let a := Meta.readAt A i
    listAt (k,L,A) i = (units L (entrance a),target k L a) := by
  simp only [listAt,chosen,request,target,Bool.and_eq_true,decide_eq_true_eq]
  split <;> rfl

theorem ordered (kind x u y v H j f : ℕ) :
    let a := Layout.ordered kind x u y v H j f
    entrance a = x ∧ exitName a = y ∧ a.kind = kind := by
  unfold Layout.ordered
  split <;> exact ⟨rfl,rfl,rfl⟩

end GMP.Plugs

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

theorem entrance_field (e : h.Draft) :
    Plugs.entrance (h.info (.inr e)) = if e.step = 1 then num (h.first e.group) else 0 := by
  obtain ⟨J|p,j,q,t,c⟩ := e
  · cases q <;> simp only [info,record,h.shell_record] <;>
      exact (Plugs.ordered _ _ _ _ _ _ _ _).1
  obtain rfl := h.size_direct t
  simp only [info,record,h.direct_record]
  exact (Plugs.ordered _ _ _ _ _ _ _ _).1

theorem scan_target (lib : Valid h L) (sc : h.scanned J j x) :
    h.Shows (Plugs.target k L (h.record (.inl J) j (some x))) (h.coefficients (h.unitBasis x)) := by
  rw [record,h.shell_record]
  obtain ⟨_,name,kind⟩ := Plugs.ordered 3 (if j = 1 then h.topID J else 0)
    (2*k+2-(h.birth (.inl J)+j)) (num x) (h.birth (.inl J)+j)
    (h.topID J) j (GMP.Shell.Meta.firstId (h.zeroSlot J j))
  have grade : (packet (L.1,num x)).2.2.2.1 = h.level x := by
    rw [lib.source,packet_at]
  simp only [Plugs.target,name,kind,grade,true_and]
  split
  · next high => exact h.transformed_units lib sc high
  next low =>
    rw [h.low_basis (le_of_not_gt low)]
    exact h.ordinary_units lib (.inl (h.member_known (h.peak J).1.1 sc.1))

theorem exit_field (lib : Valid h L) (e : h.Draft) :
    h.Shows (Plugs.target k L (h.info (.inr e)))
      (h.stencil (h.outlet e.group e.step (h.standard e.group e.key))) := by
  obtain ⟨J|p,j,q,t,c⟩ := e
  · cases q with
    | some x =>
      have sc : h.scanned J j x := c
      change h.Shows _ (h.stencil (h.outlet (.inl J) j (h.unitBasis x)))
      rw [h.switch_stencil sc t.2.1]
      exact h.scan_target lib sc
    | none =>
      rw [info,record,h.shell_record]
      obtain ⟨_,name,kind⟩ := Plugs.ordered 4 (if j = 1 then h.topID J else 0)
        (2*k+2-(h.birth (.inl J)+j)) 0 (h.birth (.inl J)+j)
        (h.topID J) j (GMP.Shell.Meta.firstId (h.zeroSlot J j))
      simp only [Plugs.target,name,kind,show (4 : ℕ) ≠ 3 by decide,false_and,ite_false]
      exact h.nil_units J j
  obtain rfl := h.size_direct t
  rw [info,record,h.direct_record]
  obtain ⟨_,name,kind⟩ := Plugs.ordered 1 (2*p.val.val+1) (h.level (.inl (p.val,false)))
    (2*p.val.val+2) (h.birth (.inr p)+1) 0 0 0
  simp only [Plugs.target,name,kind,show (1 : ℕ) ≠ 3 by decide,false_and,ite_false]
  exact h.direct_units lib p

end GMP.Panels.FrozenChart

/-!
# Looking up a virtual port

The first half of a central record and its duplicate carry opposite
orientations. A comparison uses the exit exactly when the side of the
comparison agrees with the direction of the position.
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

abbrev Record := Array Meta × Store

def turn (a : Meta) (i : ℕ) :=
  a.entranceHigh && !decide (i%2 = 1)

def leaves (a : Meta) (b : Bool) (i : ℕ) : Bool :=
  if b then turn a i else !turn a i

def access (z : Record × Bool × ℕ) : Units :=
  let a := Meta.readAt z.1.1 z.2.2
  let u := z.1.2[z.2.2]?.getD empty
  if leaves a z.2.1 z.2.2 then u.2 else u.1

def accessCode : Formula Bit access := by fixed_formula

end GMP.Plugs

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

open GMP.Shell.Meta

theorem turn_iff (r : Row n m) :
    turn (h.word r) r.val = true ↔ Scene.descends h r := by
  simp only [Scene.descends,second,Plugs.turn,Bool.and_eq_true,Bool.not_eq_true']

theorem access_word (stored : Materialized (k,L,h.pack.1.1) S) (b : Bool) (r : Row n m) :
    access ((h.pack.1.1,S),b,r.val) =
      if leaves (h.word r) b r.val then Plugs.target k L (h.word r)
      else units L (Plugs.entrance (h.word r)) := by
  have eq := stored.2 r.val (by rw [h.row_count]; exact r.isLt)
  simp only [access,eq,Option.getD_some,classified]
  rfl

attribute [local irreducible] pack

noncomputable def socket (b : Bool) (e : h.Badge) :=
  if b then h.lowerPort e else h.upperPort e

theorem socket_at (read : h.unpack r = some (.inr v₀)) (b : Bool)
    {e : h.Badge} (side : e.row = r) :
    h.socket b e =
      if leaves (h.word r) b r.val then
        h.outlet v₀.group v₀.step (h.encoding v₀.group v₀.key e.actual)
      else h.inlet v₀.group v₀.step := by
  subst r
  have eq := (h.turn_iff _).trans (Scene.descends_iff read)
  cases b <;> simp only [socket,upperPort,lowerPort,lowerFace,upper,read,north,south,
    leaves,Bool.false_eq_true,ite_true,ite_false,Bool.not_eq_true']
  · by_cases w : turn (h.word e.row) e.row.val = true
    · rw [ite_eq_left (eq.mp w),ite_eq_right (by simp [w])]
    rw [ite_eq_right (mt eq.mpr w),ite_eq_left (Bool.eq_false_iff.mpr w)]
  exact if_congr eq.symm rfl rfl

theorem draft_access (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (read : h.unpack r = some (.inr v₀)) (b : Bool) :
    h.Shows (access ((h.pack.1.1,S),b,r.val)) (h.stencil (h.socket b (h.token r))) := by
  rw [h.access_word stored,h.socket_at read b (e := h.token r) rfl]
  split
  · rw [h.word_of read]
    change h.Shows _
      (h.stencil (h.outlet v₀.group v₀.step (h.encoding v₀.group v₀.key false)))
    rw [h.standard_signal]
    exact h.exit_field lib v₀
  rw [h.word_of read,h.entrance_field]
  exact h.entrance_units lib v₀.live.2.1 _

theorem virtual_access (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (on : h.allocatedRow r) (b : Bool) (shape : b = false → 0 < h.rank r) :
    h.Shows (access ((h.pack.1.1,S),b,r.val)) (h.stencil (h.socket b (h.token r))) := by
  rcases read : h.unpack r with _|z|e
  · exact (h.unpack_empty.mp read on).elim
  · have low : h.rank r = 0 := h.rank_of read
    have bt : b = true := Bool.eq_true_of_not_eq_false (fun eq => (shape eq).ne low.symm)
    subst b
    rw [h.access_word stored,h.word_of read]
    have eq : h.socket true (h.token r) = h.supply z.val := by
      change h.lowerFace r false = _
      rw [lowerFace,read]
    rw [eq]
    exact h.source_units lib z.property
  exact h.draft_access lib stored read b

end GMP.Panels.FrozenChart
