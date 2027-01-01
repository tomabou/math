import WLMI.ThreadBits.Laws
import WLMI.ThreadBits.Join

/-! # Typed loop predicates for an arbitrary stack, using the generated mirrors -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.Model WLMI.Twin
variable {K X Y U : Type} [Field K] [DecidableEq K] {C : Machine K} {k : ℕ}
    {I : Link X X} {J : Link Y Y} {G : Link U U} {c : Cmd K X Y} {S : Link K K}

def domainOf (_ : Program S I J c c) := I

def codomainOf (_ : Program S I J c c) := J

theorem Laws.pop (L : Laws C)
    {p : Cmd K X (List U)} {a : Cmd K X Y} {f : Cmd K (X × U × List U × Y) Y}
    (hf : Program C.link (pair I (pair G (pair (stack G) J))) J f f)
    (x : X) (us : List U) (s : Y)
    (hp : Runs C k (tree p) (I.repr x) ((stack G).repr us))
    (ha : Runs C k (tree a) (I.repr x) (J.repr s))
    (P : List U → Y → Prop) (hi : P us s)
    (hs : ∀ u ys t, P (u::ys) t →
      C.safe k (tree f) ((pair I (pair G (pair (stack G) J))).repr (x,u,ys,t)) ∧
      P ys (f.run (x,u,ys,t)).1) :
    C.safe k (tree (.unwind p a f)) (I.repr x) := by
  apply L.unwind (fun ys v => ∃ zs t, ys = zs.map (G.repr (K:=ℚ)) ∧ v = J.repr t ∧ P zs t)
    hp.check ha.check
  · rw [hp.value,ha.value]
    exact ⟨us,s,rfl,rfl,hi⟩
  intro u ys v h
  obtain ⟨zs,t,he,rfl,ht⟩ := h
  cases zs with
  | nil => cases he
  | cons z zs =>
    rw [List.map_cons] at he
    injection he with hu hy
    subst u ys
    obtain ⟨hc,hh⟩ := hs z zs t ht
    exact ⟨hc,zs,_,rfl,L.run hf (x,z,zs,t),hh⟩

end WLMI.ThreadBits
end
