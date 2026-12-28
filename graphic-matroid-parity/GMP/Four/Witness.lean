import GMP.Four.Claims

/-!
# Common witnesses and their auxiliary paths
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

def Shared (m : Scene V E U Y C) (A : U) (x z : E) (y : Y) :=
  m.lookup (m.base A) x y ∧ m.lookup (m.base A) z y

theorem pick (h : m.Sound) (d : (m.rep A).Duo x z) (a : allow b (m.cuts.color A)) :
    ∃ y, m.Shared A x z y ∧ allow b (m.low.color y) := by
  obtain ⟨y,k,l,c⟩ := (h.heads d).pick a
  exact ⟨y,⟨k,l⟩,c⟩

theorem color (h : m.Sound) (d : (m.rep A).Duo x z)
    (a : ∀ y, m.Shared A x z y → m.low.color y = c) : m.cuts.color A = c :=
  (h.heads d).common (fun y k l => a y ⟨k,l⟩)

namespace Shared

theorem level (a : m.Shared A x z y) : m.low.level y = m.base A := a.1.1

theorem pair (a : m.Shared A x z y) (h : m.Sound) (d : (m.rep A).Duo x z) : m.Two y x z :=
  ⟨a.level.symm ▸ h.free d,a.level.symm ▸ h.free d.swap,a.1.2,a.2.2⟩

theorem connected (a : m.Shared A x z y) (h : m.Sound) (d : (m.rep A).Duo x z)
    (prev : m.Below i) (lt : m.base A < i)
    (part : m.parts (m.base A) b x z) (ok : allow b (m.low.color y)) :
    ∃ p, m.Resolved y p ∧ m.Connected y p x z := by
  obtain ⟨p,pr⟩ := prev y (a.level.trans_lt lt)
  exact ⟨p,pr,pr.located.visible (a.pair h d) (by rw [a.level]; exact part) ok⟩

theorem through (a : m.Shared A x z y) (h : m.Sound) (d : (m.rep A).Duo x z)
    (prev : m.Below i) (lt : m.base A < i)
    (part : m.parts (m.base A) b x z) (ok : allow b (m.low.color y))
    (rx : r ≠ x) (rz : r ≠ z) (mid : m.T.Separates r x z) :
    ∃ p, m.Resolved y p ∧ ∃ j, (m.aux y p).hit j (m.T.side x) ∧
      (m.aux y p).hit j (m.T.side z) ∧ (m.aux y p).hit j (m.T.side r) := by
  obtain ⟨p,pf,j,g,k⟩ := a.connected h d prev lt part ok
  exact ⟨p,pf,j,g,k,Tree.Uses.through g k rx rz mid⟩

theorem covers (a : m.Shared A x z y) (h : m.Sound) (d : (m.rep A).Duo x z)
    (prev : m.Below i) (lt : m.base A < i)
    (part : m.parts (m.base A) b x z) (ok : allow b (m.low.color y))
    (rx : r ≠ x) (rz : r ≠ z) (mid : m.T.Separates r x z)
    (free : m.Free (m.base A) r) : m.reads r y := by
  obtain ⟨_,pf,_,_,_,g⟩ := a.through h d prev lt part ok rx rz mid
  exact pf.clean.touched (by rw [a.level]; exact free) g

end Shared
end Scene
end GMP.Four
