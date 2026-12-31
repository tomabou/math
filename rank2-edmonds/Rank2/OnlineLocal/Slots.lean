import Rank2.OnlineLocal.Records
import Rank2.Internal.Seat

/-! Reversible point updates for the local layout. Moving a site
evicts any previous occupant and clears its previous slot. This
also covers unreachable continuations with a repeated site. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Online.Address Local
variable {I J : Type} [Address I] {m q : ℕ}

abbrev Links (I J : Type) := Memo I (Option J)

namespace Links
noncomputable def lookup (u : Links I J) := u.table fun _ => none

def get (u : Links I J) (i : I) : Run (Option J) :=
  Online.chain (u.read i) fun j => .step (j.getD none) 4

@[simp] theorem get_val (u : Links I J) (i : I) : (get u i).val = lookup u i := rfl

theorem get_cost (u : Links I J) (i : I) :
    Charge (get u i) (price (span I)+20) := Charge.chain (u.read_cost i) (Charge.step _ _)

def replace (u : Links I J) (old : Option I) (i : I) (v : J) : Run (Links I J) :=
  Online.chain (old.elim (Run.step u 4) fun j => u.put j none)
    fun a => a.put i (some v)

theorem replace_val [DecidableEq I] (u : Links I J) (old : Option I) (i : I) (v : J) (j : I) :
    lookup (replace u old i v).val j =
      if j=i then some v else if old = some j then none else lookup u j := by
  cases old with
  | none => simp [replace,chain,lookup,Function.update_apply,Option.elim,Run.step]
  | some k =>
    by_cases he : j=k <;> simp [replace,chain,lookup,Function.update_apply,Option.elim,he,Ne.symm]

theorem replace_cost (u : Links I J) (old : Option I) (i : I) (v : J) :
    Charge (replace u old i v) (price (span I)+price (span I)+16) := by
  unfold replace
  apply Charge.chain
  · cases old
    · exact (Charge.step _ _).weaken (by have := price_pos (span I);omega)
    exact u.put_cost _ _
  exact Memo.put_cost _ _ _

end Links

structure Seats (m q : ℕ) where
  slot : Links (Fin q) (Fin m)
  site : Links (Fin m) (Fin q)
  inv : ∀ j i, Links.lookup slot j = some i ↔ Links.lookup site i = some j

namespace Seats

noncomputable def spec (s : Seats m q) : Layout m q where
  slot := Links.lookup s.slot
  unique := fun {_ _ _} hi hj => Option.some.inj (((s.inv _ _).mp hi).symm.trans ((s.inv _ _).mp hj))

def empty (m q : ℕ) : Seats m q where
  slot := Memo.empty _ _
  site := Memo.empty _ _
  inv := by simp [Links.lookup]

@[simp] theorem spec_empty (m q : ℕ) : (empty m q).spec = Layout.empty m q := by
  simp [spec,empty,Links.lookup,Layout.empty]

def get (s : Seats m q) (j : Fin q) : Run (Option (Fin m)) := Links.get s.slot j

@[simp] theorem get_val (s : Seats m q) (j : Fin q) : (s.get j).val = s.spec.slot j := rfl

theorem get_cost (s : Seats m q) (j : Fin q) : Charge (s.get j) (price q+20) :=
  Links.get_cost _ _

private theorem active {A : Type} (p q : Prop) [Decidable p] [Decidable q]
    (i t : A) (x : Option A) :
    (if p then some i else if q then none else x) = some t ↔
      (p ∧ i=t) ∨ (¬p ∧ ¬q ∧ x = some t) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

def place (s : Seats m q) (i : Fin m) (j : Fin q) : Run (Seats m q) :=
  let x := Links.get s.slot j
  let y := Links.get s.site i
  let a := Links.replace s.slot y.val j i
  let b := Links.replace s.site x.val i j
  ⟨⟨a.val,b.val,by
    intro z t
    simp only [a,b,x,y,Links.replace_val,Links.get_val]
    simp only [active]
    constructor
    · rintro (⟨hz,ht⟩|⟨hz,ha,hb⟩)
      · exact Or.inl ⟨ht.symm,hz.symm⟩
      · refine Or.inr ⟨?_,?_,(s.inv _ _).mp hb⟩
        · rintro rfl;exact ha ((s.inv _ _).mp hb)
        · intro h
          exact hz (Option.some.inj (((s.inv _ _).mp hb).symm.trans ((s.inv _ _).mp h)))
    · rintro (⟨ht,hz⟩|⟨ht,ha,hb⟩)
      · exact Or.inl ⟨hz.symm,ht.symm⟩
      · refine Or.inr ⟨?_,?_,(s.inv _ _).mpr hb⟩
        · rintro rfl;exact ha ((s.inv _ _).mpr hb)
        · intro h
          exact ht (Option.some.inj (((s.inv _ _).mpr hb).symm.trans ((s.inv _ _).mpr h)))⟩,x.work+y.work+a.work+b.work+48,max (max x.peak y.peak) (max a.peak b.peak)⟩

theorem place_val (s : Seats m q) (i : Fin m) (j : Fin q) :
    (s.place i j).val.spec = Layout.Seat.adopt s.spec i j := by
  unfold place spec Layout.Seat.adopt
  congr 1
  funext z
  simp only [Links.replace_val,Links.get_val,s.inv]

theorem place_cost (s : Seats m q) (i : Fin m) (j : Fin q) :
    Charge (s.place i j) (3*price q + 3*price m + 120) := by
  have ⟨hx,hp⟩ := s.get_cost j
  have ⟨hy,hq⟩ : Charge (Links.get s.site i) (price m+20) := Links.get_cost _ _
  have ⟨ha,hr⟩ : Charge (Links.replace s.slot (Links.get s.site i).val j i)
      (price q+price q+16) := Links.replace_cost _ _ _ _
  have ⟨hb,hs⟩ : Charge (Links.replace s.site (s.get j).val i j)
      (price m+price m+16) := Links.replace_cost _ _ _ _
  simp only [get,show span (Fin m) = m from rfl,show span (Fin q) = q from rfl] at hx hy ha hb hp hq hr hs
  constructor <;> simp only [place,hp,hq,hr,hs,max_self]
  omega

end Seats
end Rank2.OnlineLocal
