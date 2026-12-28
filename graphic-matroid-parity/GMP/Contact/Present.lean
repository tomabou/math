import GMP.Contact.Physical
import GMP.Panels.BagClosed
import GMP.Mutual

/-!
# The two regimes for a live row

S closes a maximal shell on first use. T closes one only when its
height reaches the middle. Both conditions imply the local
admissibility hypothesis needed for short versions.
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

variable {h} (B : h.Bag) {ε : Bool}

structure Admitted (ε : Bool) (c : h.Terminal) : Prop where
  unused : B.Unused c
  valid : B.OpenProbe c
  loose : ε = false → ∀ J, h.terminalShell c = some J → B.count (inl J) = 0

theorem at_input (live : h.present g j) (on : B.live ε g j q) :
    B.Admitted ε (h.inlet g j) := by
  refine ⟨.enter g j live on.1,?_,?_⟩
  · rcases g with J|p
    · intro _
      exact B.open_t.mp (fun c => (on.2 J rfl).1 ⟨c.1,.inr (c.2.resolve_left (by decide))⟩)
    trivial
  intro eq J name
  rcases g with K|p
  · obtain rfl : K = J := Option.some.inj name
    exact Nat.eq_zero_of_not_pos (fun p => (on.2 K rfl).1 ⟨p,.inl eq⟩)
  contradiction

theorem at_output (on : B.usable ε v₀) (b : Bool) :
    B.Admitted ε (h.outlet v₀.group v₀.step (h.encoding v₀.group v₀.key b)) := by
  refine ⟨.leave v₀ b on.1,?_,?_⟩
  · obtain ⟨J|p,j,q,t,cp⟩ := v₀
    · rcases q with _|x
      · intro x nz
        exact (nz (by cases b <;> rfl)).elim
      exact (B.exit_permitted (J := J) (j := j) (x := x) cp b).mpr
        ((on.2 J rfl).2 _ rfl)
    trivial
  intro eq J name
  obtain ⟨K|p,j,q,t,cp⟩ := v₀
  · obtain rfl : K = J := Option.some.inj name
    exact Nat.eq_zero_of_not_pos (fun p => (on.2 K rfl).1 ⟨p,.inl eq⟩)
  contradiction

theorem admit_socket {e : h.Badge} (side : e.row = r) (on : B.sense ε r)
    (b : Bool) (shape : b = false → 0 < h.rank r) :
    B.Admitted ε (h.socket b e) := by
  rcases read : h.unpack r with _|z|u
  · exact ((h.unpack_empty.mp read) (B.known on)).elim
  · have low : h.rank r = 0 := h.rank_of read
    have bt : b = true := Bool.eq_true_of_not_eq_false (fun eq => (shape eq).ne low.symm)
    subst b
    change B.Admitted _ (h.lowerFace e.row e.actual)
    rw [side,lowerFace,read]
    exact ⟨.source _ ((B.at_root read).mp on),trivial,fun _ _ bad => by contradiction⟩
  rw [h.socket_at read b side]
  split
  · exact B.at_output ((B.at_draft read).mp on) _
  exact B.at_input u.live ((B.at_draft read).mp on)

end Bag
end GMP.Panels.FrozenChart

/-!
# Reading the two ends of an adjacent test

The first input of a test uses the upper orientation. The second
input uses the lower orientation. Each end supplies at most two
original names. `presented` returns both the raw product and the
entry after the private and maximal-shell tests.
-/

namespace GMP.Contact

open GMP.Search GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell GMP.Plugs

variable {k m n j c d : ℕ} {A : Array Meta}

abbrev Pole := Mark × Units
abbrev Shelf := Record × Cache
abbrev Table := Array Tree.Row × Shelf
abbrev Question := Table × Commit.Cell
abbrev Details := (Pole × Pole) × Bit × Bit

def pole (z : Shelf × Bool × Spot) : Pole :=
  (markAt (z.1.1.1,z.2.1,z.2.2.2),Plugs.select z)

def poleCode : Formula Bit pole := by fixed_formula [markCode,selectCode]

def ends (z : Shelf × Commit.Cell) : Pole × Pole :=
  (pole (z.1,false,z.2.2.1),pole (z.1,true,z.2.2.2))

def endsCode : Formula Bit ends := by fixed_formula [poleCode]

def physical (z : Array Tree.Row × Units × Units) := (Probe.contact z).1

def physicalCode : Formula Bit physical := ⟨_,Probe.contact_checked,fun _ => rfl⟩

def paired (z : Array Tree.Row × Pole × Pole) : Details :=
  let w := physical (z.1,z.2.1.2,z.2.2.2)
  (z.2,w,joinAt (z.2.1.1,z.2.2.1,w))

def pairedCode : Formula Bit paired := by fixed_formula [physicalCode,joinCode]

def presented (z : Question) := paired (z.1.1,ends (z.1.2,z.2))

def presentCode : Formula Bit presented := 
  (Formula.focus (h := fun z : Question => (z.1.2,z.2))
    (.pair (.snd (.fst .arg)) (.snd .arg)) endsCode).save
      (Formula.focus (h := fun z : Question × Pole × Pole => (z.1.1.1,z.2))
        (.pair (.fst (.fst (.fst .arg))) (.snd .arg)) pairedCode)

end GMP.Contact

/-!
# From row numbers to mathematical contacts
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

structure Describes (ε : Bool) (c : h.Terminal) (z : Pole) : Prop where
  live : B.Admitted ε c
  mark : h.Named c z.1
  units : h.Shows z.2 (h.stencil c)

structure InHand (ε : Bool) (c₁ c₂ : h.Terminal) (z : Details) : Prop where
  left : B.Describes ε c₁ z.1.1
  right : B.Describes ε c₂ z.1.2
  tie : h.age c₁ + h.age c₂ = 2*k+1
  raw : z.2.1 = h.rawProduct c₁ c₂
  clipped : z.2.2 = h.plate c₁ c₂

attribute [local irreducible] pack

theorem describe (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (page : h.Cached F T) (hit : Preloaded F o) (on : B.sense ε o.2)
    (b : Bool) (shape : b = false → 0 < h.rank o.2) :
    B.Describes ε (h.socket b (h.namesAt.atFlag o))
      (Contact.pole (((h.pack.1.1,S),T),b,address o)) :=
  ⟨B.admit_socket (Scene.address_row o) on b shape,
   h.socket_named (Scene.address_row o) (B.known on) b shape,
   h.flagged lib stored (page o hit) (B.known on) b shape⟩

theorem packed_info (base : Tree.Chart G s R)
    (l : B.Describes ε c₁ P₁) (r : B.Describes ε c₂ P₂)
    (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    B.InHand ε c₁ c₂ (Contact.paired (R,P₁,P₂)) := by
  have actual : Contact.physical (R,P₁.2,P₂.2) = h.rawProduct c₁ c₂ :=
    h.shows_contact base l.units r.units
  refine ⟨l,r,tie,actual,?_⟩
  change joinAt (P₁.1,P₂.1,Contact.physical (R,P₁.2,P₂.2)) = _
  rw [actual,l.mark.joined r.mark tie]

theorem level_tie (l : h.rank o₁.2 = d+1) (r : h.rank o₂.2 = d) :
    h.age (h.upperPort (h.namesAt.atFlag o₁)) + h.age (h.lowerPort (h.namesAt.atFlag o₂)) =
      2*k+1 := by
  have left : h.rank (h.namesAt.atFlag o₁).row = d+1 := by rw [Scene.address_row,l]
  have step := h.upper_age (r := (h.namesAt.atFlag o₁).row) (by omega) (h.namesAt.atFlag o₁).actual
  rw [upperPort,lowerPort,h.lower_age,Scene.address_row o₂,r]
  omega

theorem presentation (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (base : Tree.Chart G s R) (page : h.Cached F T)
    (u : Preloaded F o₁) (v : Preloaded F o₂)
    (l : B.sense ε o₁.2) (first : h.rank o₁.2 = d+1)
    (r : B.sense ε o₂.2) (second : h.rank o₂.2 = d) :
    B.InHand ε (h.upperPort (h.namesAt.atFlag o₁)) (h.lowerPort (h.namesAt.atFlag o₂))
      (presentCode.run ((R,(h.pack.1.1,S),T),d,address o₁,address o₂)).1 := by
  rw [presentCode.value]
  exact B.packed_info base (B.describe lib stored page u l false (fun _ => by omega))
    (B.describe lib stored page v r true (fun eq => by contradiction))
    (level_tie first second)

end Bag
end GMP.Panels.FrozenChart
