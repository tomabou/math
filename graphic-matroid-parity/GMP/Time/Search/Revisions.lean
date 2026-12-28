import GMP.Time.Search.Lineage
import GMP.Time.Search.Registry

/-!
# The written code array determines a single patch trace

Numerical names are injective, including the optional zero. In
particular the history statement is about the same dictionary that
is read on the scalar side of the refinement.
-/

namespace GMP.Search

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Change

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {d : Change.Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {u v : PhysicalMap n m} {p : Probe.Codes} {r : Roll.Data}

namespace Probe

theorem symbol_inj : Function.Injective (@symbol n m) := by
  rintro (_|a) (_|b) <;> simp [symbol,Names.injective.eq_iff,(positive _).ne',(positive _).ne]

theorem encode_inj : Function.Injective (@encode n m) := by
  rintro ⟨a,b⟩ ⟨x,y⟩
  simp [encode,symbol_inj.eq_iff]

theorem Stores.unique (a : Stores p u) (b : Stores p v) : u = v := by
  funext x
  exact encode_inj ((a.reads _).symm.trans (b.reads x))

end Probe

namespace Change

theorem Lineage.revise {a : Probe.Rows}
    (prev : Lineage G.matrix s t u) (ok : valid G.matrix s t) (post : valid G.matrix s w)
    (act : Action G.matrix s t k x y w d xs live)
    (T : Tree.Chart G s a) (hs : UMP.Independent G.matrix s)
    (old : Physical.Chart (config G.matrix s) (baseAt G s) t u)
    (h : Probe.Stores p u) (new : Probe.Stores (Change.revise (d,a,p)).1.2 v) :
    Lineage G.matrix s w v := by
  cases act with
  | discover z both =>
    cases both
    · have eq := new.unique h
      subst v
      exact .plain prev ok old z post
    · let c := config G.matrix s
      let q := c.make t x y (c.pair y)
      have nz : (lowerPlan G.matrix s t k x y true).bud ≠ 0 :=
        ne_of_gt (Names.positive q.bud)
      simp only [Change.revise,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false] at new
      have eq := new.unique (Probe.patch_stores T hs h q (c.mate y))
      subst v
      exact .both prev ok old z post
  | reuse z found diff =>
    have eq := new.unique h
    subst v
    exact .reuse prev ok old z found diff post
  | @insert f g z found arm =>
    let c := config G.matrix s
    let q := c.step t f g
    have nz : (insertPlan G.matrix s t k x y f g).bud ≠ 0 := ne_of_gt (Names.positive q.bud)
    simp only [Change.revise,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false] at new
    have eq := new.unique (Probe.patch_stores T hs h q (f.low.head?.getD g))
    subst v
    exact .insert prev ok old z found arm post

theorem Registry.Ready.lineage {a : Registry} (h : a.Ready G s t u)
    (prev : Lineage G.matrix s t u) (hs : UMP.Independent G.matrix s)
    (post : valid G.matrix s w) (act : Action G.matrix s t k x y w d xs live)
    (roll : r = Roll.encode ((config G.matrix s).height w) live xs)
    (v : PhysicalMap n m) (new : (Registry.publish ((d,r),a)).1.2.Ready G s w v) :
    Lineage G.matrix s w v := by
  have tr := (h.group.publish h.ok post act roll).1
  have tc := (h.flags.publish h.ok act roll).1
  obtain ⟨T⟩ := h.chart
  apply prev.revise h.ok post act T hs h.physical h.codes
  have out := new.codes
  rcases a with ⟨a,b,v,i⟩
  simp only [Registry.group,Registry.flags] at tr tc
  simp only [Registry.publish,Cost.bind,Cost.frame,ret,tr,tc,Registry.group] at out
  exact out

end Change
end GMP.Search
