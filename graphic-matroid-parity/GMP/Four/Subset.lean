import GMP.Four.Free

/-!
# The color read on two free edges

If the first split is crossed by the sum of two free edges, the
first distinction between their locations occurs at exactly that
level. Its support is contained in the varying rows and equals
their set whenever all of them give the same split.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

def Uniform (m : Scene V E U Y C) (y : Y) (d : ℕ) (p : Pattern) :=
  ∀ A, m.group d y A → (m.row y).Split (m.value A) p

structure Tinted (m : Scene V E U Y C) (y : Y) (d : ℕ) (p : Pattern) (c : C) : Prop where
  name : m.cuts.name d (m.group d y) = c
  uniform : m.Uniform y d p ∨ Mono m.cuts.color (m.group d y) c

theorem belongs (h : m.Sound) (prev : m.Below d) (early : m.Early y d p)
    (fx : m.Free (d+1) x) (fz : m.Free (d+1) z)
    (ix : m.T.Inside (m.row y).region x) (iz : m.T.Inside (m.row y).region z)
    (a : m.delta d x z A) : m.group d y A := by
  obtain ⟨u,hu,_⟩ := id ix
  refine ⟨a.1,?_⟩
  by_contra not
  exact a.2 ((constant_at h prev early.prior a.1 fx ix not hu).symm.trans
    (constant_at h prev early.prior a.1 fz iz not hu))

variable {F : Support E}

theorem distinguishes (h : m.Sound) (prev : m.Below d) (early : m.Early y d p)
    (split : (m.row y).Split (m.value A) p) (lev : m.cuts.level A = d)
    (free : ∀ x ∈ F, m.Free (d+1) x) (fp : F.Duo x z)
    (g : (m.aux y p).Both (F.bit m.T)) : m.delta d x z A := by
  obtain ⟨r,s,rp,_,_,on⟩ := free_cross h prev early.prior lev free (split.cross g).flip
  refine ⟨lev,?_⟩
  rcases fp.all rp.1 with rfl|rfl <;> rcases fp.all rp.2.1 with rfl|rfl
  all_goals first | exact on | exact Ne.symm on | exact (rp.2.2 rfl).elim

theorem free_pair (h : m.Sound) (prev : m.Below d) (early : m.Early y d p)
    (tint : m.Tinted y d p c) (free : ∀ x ∈ F, m.Free (d+1) x)
    (g : (m.aux y p).Both (F.bit m.T)) :
    ∃ x z, F.Duo x z ∧ m.First d x z ∧ m.cuts.name d (m.delta d x z) = c := by
  obtain ⟨A,lev,split⟩ := early.chosen
  obtain ⟨x,z,fp,ix,iz,hit⟩ := free_cross h prev early.prior lev free (split.cross g).flip
  have fx := free x fp.1
  have fz := free z fp.2.1
  have q : m.parts d none x z :=
    early.prior.parts h prev ix iz (fx.le (Nat.le_succ _)) (fz.le (Nat.le_succ _))
  have a : Has (m.delta d x z) := ⟨A,lev,hit⟩
  have sub : ∀ B, m.delta d x z B → m.group d y B := fun _ => belongs h prev early fx fz ix iz
  refine ⟨x,z,fp,⟨q,a⟩,?_⟩
  rcases tint.uniform with all'|mono
  · have eq : m.delta d x z = m.group d y :=
      funext fun B => propext ⟨sub B,fun v => distinguishes h prev early (all' _ v) v.1 free fp g⟩
    rw [eq,tint.name]
  exact m.cuts.mono a (fun B v => mono B (sub B v))

end Scene
end GMP.Four
