import GMP.Queries.Anchor.Node

/-!
# Query with a correction specified by the opening coordinates
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

variable {A S Y X Z : Type} {a d k b u c j : ℕ} {E : Bridge.Config} {t : Test a d A Y}
  {R : Account (Row (Item A)) S} {g : Guide A d}
  {s : Node a d A S} {x : Multiset (Row (Item A))} {rate : ℕ → ℕ}
  {reader : Reader Z (Item A)} {query : Machine S Z (Item A) X} {z : Z}
  {r : Item A → Bit} {test : ℕ → Item A × Tuple (d+1) → Y → Bit}
  {y : Y} {i : X} {P : Item A → Prop}

def ask (blank : A) (a d : ℕ) (t : Test a d A Y) (reader : Reader Z (Item A))
    (query : Machine S Z (Item A) X) : Machine (Node a d A S) Z (Item A) (Y × X) :=
  fun w =>
    let r := frame (Bridge.seek a t (defaultRow blank d) reader query)
      (w.1.1.1,(w.1.1.2,w.1.2),w.2)
    ((((r.1.1,r.1.2.1.1),r.1.2.1.2),r.1.2.2),r.2)

theorem ask_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (blank : A) (hr : Checked Bit reader) (hq : Checked Bit query) :
    Checked Bit (ask blank a d t reader query) := by
  certify_cost [Bridge.seek_checked (.pair .index sc) (tuple (d+1)) w
    (defaultRow blank d) hr hq]

def Guide.answers (g : Guide A d) (P : Item A → Prop) (r : Item A → Bit)
    (raw : Item A × Tuple (d+1) → Bit) :=
  ∀ v, g.permits v → Correction g.cuts v P r raw

theorem Active.ask (h : Active E t g b u R s x k) (l : Legal E.M x)
    (w : Works (viewTest t) rate) (pos : 0 < E.F) (cover : E.N ≤ E.F^a)
    (reports : Net.reports a t test) (live : ∀ f ∈ x.map Prod.snd, P f)
    (ok : g.answers P r (fun e => test E.h e y))
    (check : Tests reader z r (x.map Prod.snd) c)
    (child : ∀ p k, R s.2.2.2 p k → Legal (E.capacity a) p →
      (∀ f ∈ p.map Prod.snd, f ∈ x.map Prod.snd) → Bridge.Solves query s.2.2.2 z i p r j)
    (blank : A) :
    Bridge.Solves (Anchor.ask blank a d t reader query) s z (y,i) x r
      (Bridge.queryCost a (rate E.h) c j) := by
  obtain ⟨_,f,v,V,_,m,allow,sub,cv,h',_⟩ := h
  obtain ⟨pot,eq⟩ := m.potential cv sub (ok v allow)
  have matrix (U) (le : U ≤ V) (B) (e : x = Bridge.input U B) :
      Bridge.raw U r (fun w => test E.h w y) pot := by
    apply eq _ le
    intro u hu
    apply live
    rw [e]
    exact Multiset.mem_map.mpr ⟨_, Multiset.mem_add.mpr
      (.inl (Multiset.mem_map.mpr ⟨u,hu,rfl⟩)),rfl⟩
  obtain ⟨back,res⟩ := h'.seek l w pos (m.fit.shrink sub) cover reports matrix check child (defaultRow blank d)
  refine ⟨?_,res⟩
  simp only [Anchor.ask,frame,back]

end GMP.Queries.Anchor
