import FastLDMI.Forest.Root

/-!
# Equality at the root

The matrix with duplicated hubs can be tested on precisely the chosen
terminals. The minors of the physical and duplicated matrices need not
agree for each fixed arm. Existence for a fixed terminal set does agree.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {J t : Finset V} {B A : Matrix V V K} {C : Change V K}
  {P R : Rep V K} {q : V → ℤ}

theorem apart_horizontal (P : Rep V K) (p : Plane P) :
    Apart P (graph univ 0) ↔ Shows P ∅ := by simpa using Apart.coord p ∅

theorem graph_apart (A : Matrix V V K) (J : Finset V) :
    Apart (graph J 0) (graph univ A) ↔ Reg A J := by
  constructor
  · intro s x h
    let v := Sum.elim x (A *ᵥ x)
    have u : On (graph J 0) v := coord_on.mpr ⟨h.1,h.2⟩
    have y : On (graph univ A) v := (graph_horizontal ..).mpr rfl
    exact fun i => congrFun (s _ u y) (inl i)
  · intro s v e f
    obtain ⟨h,g⟩ := coord_on.mp e
    have z := (graph_horizontal ..).mp f
    rw [z] at g
    have y : pos v = 0 := funext (s _ ⟨h,g⟩)
    exact pos_mom y (by rw [z,y,mulVec_zero]; rfl)

def Displays (C : Change V K) (A : Matrix V V K) :=
  Same (C * graph univ A) (graph univ 0)

theorem Displays.test (p : Displays C A) (u : Iso C) (J : Finset V) :
    Shows (C * graph J 0) ∅ ↔ Reg A J := by
  rw [← apart_horizontal _ (u.map (coord_plane _)),← graph_apart,
    ← u.apart (graph J 0) (graph univ A)]
  exact ⟨fun g x h e => g _ h ((p.on_iff x).mp e),
    fun g x h e => g _ h ((p.on_iff x).mpr e)⟩

namespace Table
open Bundle
variable {g : V → I} {T : Tables g K} {a : Heads g} {S : Table V K}

structure Physical (S : Table V K) (t : Finset V) (B A : Matrix V V K) : Prop
    extends Root S t B where
  displays : Displays (slide B * S.map) A
  commutes : turn K t * S.map = S.map * turn K t

namespace Physical
variable (e : Physical S t B A)
include e

theorem test (J : Finset V) :
    Shows ((S.close t B).state J) ∅ ↔ Reg A (J ∆ t) := by
  rw [close_state,state,← Matrix.mul_assoc,Matrix.mul_assoc (slide B) (turn K t) S.map,
    e.commutes,← Matrix.mul_assoc,Matrix.mul_assoc (slide B * S.map) (turn K t),
    ← ((turn_coord K t J).map (slide B * S.map)).test]
  exact e.displays.test ((slide_iso e.alt).mul e.safe.iso) _

theorem bound (j : S.legal J) (r : Reg A (J ∆ t)) : cost S.q t ≤ S.fee J :=
  e.lower j ((e.test J).mpr r)

theorem equality (j : S.legal J) :
    Reg A (J ∆ t) ∧ S.fee J = cost S.q t ↔
    ∃ P, S.Exact J P ∧ Shows (slide (tight (flipPrice S.q t) B) * turn K t * P) ∅ := by
  rw [← e.test,e.exact j]

end Physical

theorem at_root (full : ∀ i, (T i).Good (a i)) (u : Iso C) :
    (∃ P, (join g T).offers P ∧ Shows (C * P) ∅) ↔
    ∃ d, Port.Distinct (Port.hub a) d ∧
      Shows (C * graph (Port.spread (Port.hub a) d) 0) ∅ := by
  let E := C⁻¹ * graph univ 0
  have p : Plane E := u.inv.map (coord_plane _)
  have z (P : Rep V K) (e : Plane P) : Shows (C * P) ∅ ↔ Apart P E := by
    rw [← apart_horizontal _ (u.map e),u.pull]
  have s := fun i => (full i).toSafe
  have w : (∃ P, (join g T).offers P ∧ Shows (C * P) ∅) ↔
      Accept (g := g) (fun i => (T i).offers) E := by
    constructor
    · rintro ⟨P,y,r⟩
      obtain ⟨R,k,a⟩ := split_offers s y
      obtain ⟨_,_,v⟩ := y
      exact ⟨R,k,(a.apart E).mpr ((z P v.plane).mp r)⟩
    · rintro ⟨R,k,a⟩
      have e := plane (fun i => (full i).full.plane _ (k i))
      exact ⟨_,offers_join s k,(z _ e).mpr a⟩
  rw [w,Port.admit p (fun i => (full i).full)]
  constructor
  · rintro ⟨J,y,k⟩
    obtain ⟨d,m,rfl⟩ := y.spread
    exact ⟨d,m,(z _ (coord_plane _)).mpr k⟩
  · rintro ⟨d,m,k⟩
    exact ⟨_,m.picks,(z _ (coord_plane _)).mp k⟩

theorem equality_support (full : ∀ i, (T i).Good (a i))
    (w : Physical (join g T) t B A) :
    (∃ J, (join g T).legal J ∧ Reg A (J ∆ t) ∧
        (join g T).fee J = cost (join g T).q t) ↔
    ∃ d, Port.Distinct (Port.hub a) d ∧
      Reg (tight (flipPrice (join g T).q t) B) (Port.spread (Port.hub a) d ∆ t) := by
  have e := at_root full ((slide_iso (tight_alt w.alt (flipPrice (join g T).q t))).mul
    (turn_iso K t))
  simp only [close_coord] at e
  rw [← e]
  constructor
  · rintro ⟨J,j,r⟩
    obtain ⟨P,u,y⟩ := (w.equality j).mp r
    exact ⟨_,⟨_,j,u⟩,y⟩
  · rintro ⟨P,⟨J,j,u⟩,y⟩
    exact ⟨J,j,(w.equality j).mpr ⟨P,u,y⟩⟩

end Table
end FastLDMI.Polar
