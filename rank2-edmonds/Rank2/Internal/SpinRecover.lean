import Rank2.Internal.SpinClass

/-! A common partition for the enlarged graph can be extracted just
once. Passing all enlarged tests contradicts the exposed nonzero
minor by the bounded-degree radial descent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Bag (Graph)
open Rank2.Prime (Edge H clean)
open Cut

def lead : Fin samples := ⟨0,by decide⟩

variable {m n l : ℕ} {K : Type} [Field K] [DecidableEq K]
    {M : Surface m K} {s : Fin 6 → Fin m} {u v : K} {c : Fin samples → K}
    {τ : Fin n → Fin m} {σ : Fin l → Fin m} {f : Fin m → Fin m} {r : Directory m}

def finalAt (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) (c : Fin samples → K)
    (e : Fin samples) := W (step₂ M s u v (c e))

structure Survey (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) (c : Fin samples → K)
    (τ : Fin n → Fin m) : Prop where
  base : Ready M
  seed : Seed M.lhs M.mid M.rhs s τ
  direction : Direction M s u v
  distinct : Function.Injective c
  picked : ∀ i, Picked M s u v (c i)
  saved : ∀ i, Saved M s u v (c i) τ

namespace Survey
variable (hs : Survey M s u v c τ)
include hs

theorem original : Graph (Edge (W M)) := by
  obtain ⟨_,_,_,_,h,_⟩ := hs.seed.source
  exact h.roots.graph

theorem origin (e : Fin samples) :
    Pulse.Includes (clean (W M)) (clean (finalAt M s u v c e)) :=
  (hs.picked e).origin (r := true) hs.base (hs.saved e).ready

theorem graph (e : Fin samples) : Graph (Edge (finalAt M s u v c e)) := by
  have hd := (hs.saved e).ready.standard
  let Z := finalAt M s u v c e
  have he (i j : Fin m) : H Z j i = - H Z i j := by
    rw [H,H,←Rank2.Prime.clean_H Z j i,←Rank2.Prime.clean_H Z i j]
    exact hd.skew i j
  constructor
  · intro i j
    change (H Z i j ≠ 0 ↔ H Z j i ≠ 0)
    rw [he i j,neg_ne_zero]
  · intro i h
    exact ((Plain.clean_edge Z i i).mpr h) (hd.loop i)
  · intro S hp hq
    obtain ⟨i,hi,j,hj,h⟩ := hs.original.meet S hp hq
    exact ⟨i,hi,j,hj,viewing (hs.origin e) i j h⟩

theorem retained (e : Fin samples) :
    Kept (view (W M) τ) (view (finalAt M s u v c e) τ) := (hs.saved e).retained

theorem prime (e : Fin samples) : Naji.Prime (Bag.induce (Edge (finalAt M s u v c e)) τ) := by
  rw [←view_graph,(hs.retained e).same]
  exact hs.seed.path.prime

theorem keeps (e i : Fin samples) :
    Pulse.Includes (clean (finalAt M s u v c e)) (clean (finalAt M s u v c i)) :=
  (hs.picked i).keeps (r := true) (hs.picked e).clear (hs.saved e).ready (hs.saved i).ready

theorem same (e i : Fin samples) :
    Edge (finalAt M s u v c e) = Edge (finalAt M s u v c i) := by
  ext x y
  exact ⟨viewing (hs.keeps e i) x y,viewing (hs.keeps i e) x y⟩

omit [DecidableEq K] hs in
theorem centers (hf : Partitioned (Edge (W M)) (Edge (finalAt M s u v c lead)) τ f) :
    Centers (Edge (W M)) f τ := by
  obtain ⟨h,p,x,y,z,hc,hr,rfl⟩ := hf
  exact hr.centers

theorem frame (hf : Partitioned (Edge (W M)) (Edge (finalAt M s u v c lead)) τ f)
    (hl : Slots (Bag.heads f) σ) (e : Fin samples) : Frame (finalAt M s u v c e) f σ := by
  obtain ⟨h,p,x,y,z,hc,hr,rfl⟩ := hf
  rw [hs.same lead e] at hc
  exact hr.frame (viewing (hs.origin e)) hc hl

theorem marked (hf : Partitioned (Edge (W M)) (Edge (finalAt M s u v c lead)) τ f)
    (hl : Slots (Bag.heads f) σ) (e : Fin samples) :
    Marked (view (finalAt M s u v c e) σ) :=
  enlarged_mark (hs.retained e) hl (centers hf) (hs.origin e)

theorem impossible (hf : Partitioned (Edge (W M)) (Edge (finalAt M s u v c lead)) τ f)
    (hl : Slots (Bag.heads f) σ) (hp : ∀ i, Passed (finalAt M s u v c i) f σ) : False := by
  obtain ⟨x,y,z,p,hc,hr,hb⟩ := hs.seed.source
  have he := equal hs.distinct hs.base hs.picked (fun i => (hs.saved i).ready)
  have hw := recover (W := W M) (Y := finalAt M s u v c) hc hr (centers hf) hl he
    lead (hs.retained lead) (hs.origin lead) (hs.keeps lead) hp
  exact hb _ hw ((hs.saved lead).ready.broken ((hs.picked lead).minor hs.direction))

end Survey
end Rank2.Internal.Sack.Spin
