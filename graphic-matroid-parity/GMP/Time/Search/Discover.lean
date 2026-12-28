import GMP.Time.Search.Chart
import UMP.HITwoGrow

/-!
# Actual Grow operations on physical codes

The mate test is made in the old chart. When both endpoints are
touched, the pair is installed before the new lower position can
become visible.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V} {s : State V Bit}
  {x y z : V} {k i j : ℕ} {M : V → V → Bit} {p : V → Code V}

structure Discovery (c : Config V) (s : State V Bit) (k : ℕ) (x y : V) : Prop where
  core : c.Core s
  space : c.Space s
  line : c.Virgin s y
  real : c.real y = true
  mate : c.real (c.mate y) = true
  slot : ∃ i, c.model.vl s k i = some x
  hit : c.model.edge s x y = true

namespace Discovery

variable (h : Discovery c s k x y)

theorem of_scan (core : c.Core s) (space : c.Space s)
    (slot : c.model.vl s k i = some x) (inp : (c.model (F := Bit)).input j = some y)
    (unseen : c.model.unseen s y = true) (hit : c.model.edge s x y = true) :
    Discovery c s k x y := by
  obtain ⟨line,_,_,real,mate⟩ := core.virgin inp unseen
  exact ⟨core,space,line,real,mate,⟨i,slot⟩,hit⟩

include h

theorem valid : (c.make s x y (c.pair y)).Valid c.base s.A := by
  obtain ⟨_,slot⟩ := h.slot
  exact h.core.instant_valid h.space h.line slot h.hit

theorem prepared (z w : V) (e : s.block z = s.block w) :
    (c.prepare s x y).block z = (c.prepare s x y).block w := by
  simp [Config.prepare,h.core.pair_whole h.line z w e,e]

theorem added (z : V) (kz : (c.prepare s x y).known z = true) :
    s.known z = true ∨ c.real z = true := by
  simp only [Config.prepare,Config.pair,Bool.or_eq_true,beq_iff_eq] at kz
  rcases kz with e|rfl|rfl
  · exact .inl e
  · exact .inr h.real
  · exact .inr h.mate

theorem plain (a : Chart c M s p) :
    Advances c M s (c.discover s k x y false) p p := by
  refine a.static (t := c.discover s k x y false) rfl h.prepared ?_ h.added ?_
  · intro z e
    simp [Config.discover,Config.lower,Config.prepare,e]
  · intro z e
    simp [Config.discover,Config.lower,Config.prepare,e]

theorem insertion :
    Insertion c s (c.discover s k x y true) (c.make s x y (c.pair y)) (c.mate y) := by
  have w : Whole (c.make s x y (c.pair y)) s.block :=
    h.core.whole h.space (h.core.pair_whole h.line)
  refine ⟨h.valid,c.grow_two _ _ _,w,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z t e
    exact State.preserved _ _ _ _ _ (h.prepared z t e) (w z t e)
  · intro z t hz ht
    exact State.joined _ _ _ _ _ hz ht
  · intro z kz
    simp [Config.discover,Config.instant,State.join,Config.lower,State.pivot,Config.prepare,kz]
  · intro z old kz
    have no1 : z ≠ c.reserve s.used (!c.base x) := old.1
    have no2 : z ≠ c.reserve s.used (c.base x) := old.2
    apply h.added
    simpa [Config.discover,Config.instant,State.join,Config.lower,State.pivot,Config.make,
      no1,no2] using kz
  · intro z hz
    simp only [Config.make,Bool.or_eq_true] at hz
    simp only [Config.discover,Config.instant,State.join,Config.lower,State.pivot,
      Config.prepare,Config.make,ite_true,Bool.or_eq_true]
    exact hz.imp_left (Or.imp_left Or.inr)
  · intro z lz
    simp [Config.discover,Config.instant,State.join,Config.lower,State.pivot,Config.prepare,lz]
  · exact fun _ l => h.space.old (.inl l)
  · simp [Config.discover,Config.instant,State.join,Config.lower,State.pivot]
  · intro z hz touch
    rw [Config.make_old (h.valid.old_of_adj touch)] at hz
    have e : z = y ∨ z = c.mate y := by simpa [Config.pair] using hz
    refine ⟨(h.line.fresh z e).2,?_⟩
    rcases e with rfl|rfl <;>
      simp [Config.discover,Config.instant,State.join,Config.lower]

end Discovery

def discoverCode (c : Config V) (s : State V Bit) (M : V → V → Bit) (p : V → Code V)
    (x y : V) (both : Bool) : V → Code V :=
  if both then patch (c.make s x y (c.pair y)) M p (c.mate y) else p

theorem Discovery.advance (h : Discovery c s k x y) (a : Chart c M s p) (flag : Bool) :
    Advances c M s (c.discover s k x y flag) p (discoverCode c s M p x y flag) := by
  cases flag
  · exact h.plain a
  · exact h.insertion.advance a

end GMP.Search.Physical

