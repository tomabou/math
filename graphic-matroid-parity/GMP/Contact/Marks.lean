import GMP.Plugs.Select
import GMP.Panels.SheetPrivate
import GMP.Panels.KeyNow
import GMP.Panels.KeyTone
import GMP.Mutual.Small

/-!
# Reading a chain position

The fields of a mark are the maximal shell, position from the start
of its chain, and direction (true for an exit). Direct pairs and
sources have zero in both numerical fields.
-/

namespace GMP.Contact

open GMP.Search GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell GMP.Plugs

variable {k m n j c d : ℕ} {A : Array Meta}

abbrev Mark := ℕ × ℕ × Bool

def markAt (z : Array Meta × Bool × ℕ) : Mark :=
  let a := Meta.readAt z.1 z.2.2
  (a.shell,a.step,leaves a z.2.1 z.2.2)

def markCode : Formula Bit markAt := by fixed_formula

def late (v : Mark) := !v.2.2 && decide (1 < v.2.1)

def link (v w : Mark) : Bit :=
  if w.2.2 && decide (v.1 = w.1) && decide (v.2.1 = w.2.1+1) then 1 else 0

def common (v w : Mark) := !decide (v.1 = 0) && decide (v.1 = w.1)

def joinAt (z : Mark × Mark × Bit) : Bit :=
  if late z.1 then link z.1 z.2.1
  else if late z.2.1 then link z.2.1 z.1
  else if common z.1 z.2.1 then 0 else z.2.2

def joinCode : Formula Bit joinAt := by fixed_formula

end GMP.Contact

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

def pin : h.Group → ℕ → Bool → Mark
  | inl J,j,b => (h.topID J,j,b)
  | inr _,_,b => (0,0,b)

inductive Named : h.Terminal → Mark → Prop where
  | src (z : Fin n) : Named (h.supply z) (0,0,false)
  | input (g : h.Group) (j : ℕ) (live : h.present g j) :
      Named (h.inlet g j) (h.pin g j false)
  | output (e : h.Draft) (b : Bool) :
      Named (h.outlet e.group e.step (h.encoding e.group e.key b)) (h.pin e.group e.step true)

theorem word_position (e : h.Draft) (b : Bool) :
    let a := h.info (.inr e)
    (a.shell,a.step,b) = h.pin e.group e.step b := by
  obtain ⟨J|p,j,q,t,c⟩ := e
  · obtain ⟨eq,step,_⟩ := h.record_fields J j q
    dsimp only [info,pin]
    rw [eq,step]
  dsimp only [info,record,pin]
  rw [h.direct_record]
  obtain ⟨_,_,_,sh,atJ,_⟩ := ordered_props 1 (2*p.val.val+1)
    (h.level (.inl (p.val,false))) (2*p.val.val+2) (h.birth (.inr p)+1) 0 0 0
  rw [sh,atJ]

attribute [local irreducible] pack

theorem socket_named {e : h.Badge} (side : e.row = r) (on : h.allocatedRow r)
    (b : Bool) (shape : b = false → 0 < h.rank r) :
    h.Named (h.socket b e) (markAt (h.pack.1.1,b,r.val)) := by
  change h.Named _ ((h.word r).shell,(h.word r).step,leaves (h.word r) b r.val)
  rcases read : h.unpack r with _|z|u
  · exact (h.unpack_empty.mp read on).elim
  · have low : h.rank r = 0 := h.rank_of read
    have bt : b = true := Bool.eq_true_of_not_eq_false (fun eq => (shape eq).ne low.symm)
    subst b
    change h.Named (h.lowerFace e.row e.actual) _
    rw [side,lowerFace,read,h.word_of read]
    exact .src _
  rw [h.socket_at read b side]
  cases turn : leaves (h.word r) b r.val
  · rw [h.word_of read,h.word_position]
    exact .input u.group u.step u.live
  rw [h.word_of read,h.word_position]
  exact .output u e.actual

theorem named_at (o : Flag n m) (on : h.allocatedRow o.2)
    (b : Bool) (shape : b = false → 0 < h.rank o.2) :
    h.Named (h.socket b (h.namesAt.atFlag o)) (markCode.run (h.pack.1.1,b,o.2.val)).1 ∧
    h.Named (h.socket b (h.token o.2)) (markCode.run (h.pack.1.1,b,o.2.val)).1 := by
  rw [markCode.value]
  exact ⟨h.socket_named (Scene.address_row o) on b shape,h.socket_named rfl on b shape⟩

end GMP.Panels.FrozenChart

/-!
# Resolving a private entrance by two scalar comparisons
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

namespace Named

variable {h}

theorem postponed (r : h.Named c₁ v₁) (p : Contact.late v₁ = true) :
    ∃ J : h.Peak, ∃ j, h.present (inl J) j ∧ 1 < j ∧
      c₁ = h.inlet (inl J) j ∧ v₁ = (h.topID J,j,false) := by
  cases r with
  | src => exact (Bool.false_ne_true p).elim
  | input g j live =>
    rcases g with J|u
    · exact ⟨J,j,live,of_decide_eq_true p,rfl,rfl⟩
    exact (Bool.false_ne_true p).elim
  | output e b =>
    rcases g : e.group with J|u <;> rw [g] at p <;> exact (Bool.false_ne_true p).elim

theorem early (r : h.Named c₁ v₁) (p : Contact.late v₁ = false) :
    ∃ e, c₁ = some e ∧ h.future e = false := by
  cases r with
  | src => exact ⟨_,rfl,rfl⟩
  | input g j live =>
    refine ⟨_,rfl,?_⟩
    have le : j ≤ 1 := by
      rcases g with J|u
      · exact le_of_not_gt (of_decide_eq_false p)
      exact live.2.2
    exact decide_eq_false (not_ne_iff.mpr (Nat.sub_eq_zero_of_le le))
  | output => exact ⟨_,rfl,rfl⟩

theorem matched (r : h.Named c₁ v₁) (J : h.Peak) (gt : 1 < j) :
    (v₁.2.2 = true ∧ h.topID J = v₁.1 ∧ j = v₁.2.1+1) ↔
    ∃ C, c₁ = h.outlet (inl J) (j-1) C := by
  cases r with
  | src => simp [supply,outlet]
  | input g j live =>
    cases g <;> simp [pin,inlet,outlet]
  | output e b =>
    obtain ⟨K|p,l,q,ok,g⟩ := e
    · have pos := ok.2.1
      simp only [pin,eq_self,true_and,outlet,Option.some.injEq,
        Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨eq,u⟩
        exact ⟨_,(h.id_inj eq).symm,by omega,rfl⟩
      rintro ⟨C,eq,u,_⟩
      exact ⟨congrArg h.topID eq.symm,by omega⟩
    simp [pin,outlet,(h.id_pos J).ne']

theorem private_entry (r : h.Named c₁ v₁) (s : h.Named c₂ v₂) (p : Contact.late v₁ = true) :
    h.plate c₁ c₂ = Contact.link v₁ v₂ := by
  obtain ⟨J,j,live,gt,rfl,rfl⟩ := r.postponed p
  simp only [Contact.link,Bool.and_eq_true,decide_eq_true_eq,and_assoc,s.matched J gt]
  split
  · next eq =>
    obtain ⟨C,rfl⟩ := eq
    exact h.input_one live gt C
  next off =>
    by_contra hit
    exact off (h.input_link gt hit)

end Named
end GMP.Panels.FrozenChart
