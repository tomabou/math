import Rank2.Internal.SackPivot

/-! A shortest path is unnecessary. Take one edge across the set
of failing columns and one across the failing rows in that column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live)
open Transfer Pencil Bundle
variable {m n : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {W : Cells m K} {f : Fin m → Fin m} {σ τ : Fin n → Fin m}
    {p : Fin m → Fin m} {d : Bool}
    {i j : Fin n} {x y z r u t v k l : Fin m}

def Bad (W : Cells m K) (f p : Fin m → Fin m) (d : Bool) (u t : Fin m) :=
  f u ≠ f t ∧ (d = true → Live (Edge W) f u) ∧ ¬ Check W f p u t

def Blocked (W : Cells m K) (f p : Fin m → Fin m) (d : Bool) (t : Fin m) :=
  ¬Live (Edge W) f t ∧ ∃ u, Bad W f p d u t

def Stage (W : Cells m K) (f p : Fin m → Fin m) (d : Bool) :=
  d = false → ∀ t, Safe W f p t

def Column (W : Cells m K) (f p : Fin m → Fin m) (d : Bool) (t l : Fin m) :=
  Blocked W f p d t ∧ Edge W t l ∧ ¬Blocked W f p d l

def Row (W : Cells m K) (f p : Fin m → Fin m) (d : Bool) (t u k : Fin m) :=
  Bad W f p d u t ∧ Edge W k u ∧ f k ≠ f t ∧
  (d = true → Live (Edge W) f k) ∧ Check W f p k t

theorem Stage.false_of_absent (hs : Pairs W f p)
    (hn : ∀ t, ¬Blocked W f p true t) : Stage W f p false := by
  intro _ t u e hu
  by_contra he
  exact hn t ⟨fun ht => he (hs e hu ht),u,e,fun _ => hu,he⟩

theorem dormant (h : ¬Live (Edge W) f t) (he : Edge W t l) : f l = f t :=
  by_contra fun e => h ⟨l,e,he⟩

namespace Frame
variable (h : Frame W f σ)
include h

theorem blocked (hp : Pivots W f p) (hw : Cut.Alternates W)
    (ha : Cut.Atomic (Cut.web W hw) Set.univ) (hn : ¬Naji.Prime (Edge W))
    (hb : Stage W f p false) : ∃ t, Blocked W f p false t := by
  obtain ⟨u,t,e,ht⟩ := h.failing hp hw ha hn
  exact ⟨t,fun he => ht (hp.flip h.part hw e (hb rfl _) (hb rfl _) he),
    u,e,by simp,ht⟩

theorem column (he : ∃ t, Blocked W f p d t) : ∃ t l, Column W f p d t l := by
  obtain ⟨t,ht⟩ := he
  obtain ⟨t,ht,l,hl,e⟩ := h.graph.meet {u | Blocked W f p d u}
    ⟨_,ht⟩ ⟨f t,fun g => g.1 (h.live t)⟩
  exact ⟨t,l,ht,e,hl⟩

theorem row_all (hs : Stage W f p false) (he : Blocked W f p false t) :
    ∃ u k, Row W f p false t u k := by
  obtain ⟨u,hu⟩ := he.2
  obtain ⟨u,hu,k,hk,e⟩ := h.graph.meet {u | Bad W f p false u t}
    ⟨_,hu⟩ ⟨t,fun e => e.1 rfl⟩
  have hku := dormant (t := u) (fun g => hu.2.2 (hs rfl _ hu.1 g)) e
  have hkt : f k ≠ f t := hku ▸ hu.1
  exact ⟨u,k,hu,h.graph.symm e,hkt,by simp,by_contra fun g => hk ⟨hkt,by simp,g⟩⟩

theorem connected_live (hx : f x = x) (ex : Edge W x (f t))
    {P : Fin m → Prop} (ph : P x)
    (step : ∀ u k, f u ≠ f t → f k ≠ f t → Live (Edge W) f u → Live (Edge W) f k →
      Edge W u k → P u → P k) (hu : Live (Edge W) f u) (e : f u ≠ f t) : P u := by
  have hi : h.rep.at x ≠ h.rep.at t := mt (h.rep.eq _ _).mp (by rw [hx]; exact h.graph.ne ex)
  have rep (j) (hj : j ≠ h.rep.at t) : P (σ j) := by
    apply Exchange.away_induct h.prime (h.rep.at t) (p := fun i => P (σ i)) _ hi _ hj
    · intro i j hi hj g pp
      exact step _ _ (fun e => hi (h.rep.inj (e.trans (h.rep.value _).symm)))
        (fun e => hj (h.rep.inj (e.trans (h.rep.value _).symm)))
        (h.rep.ready i) (h.rep.ready j) g pp
    rw [h.vertex hx]; exact ph
  have hj := mt (h.rep.eq u t).mp e
  obtain ⟨j,hj',hne,ej⟩ := h.prime.other _ _ hj
  have uj : f (σ j) ≠ f u := fun e => hj' (h.rep.inj (e.trans (h.rep.value _).symm))
  have jt : f (σ j) ≠ f t := fun e => hne (h.rep.inj (e.trans (h.rep.value _).symm))
  refine step _ _ jt e (h.rep.ready _) hu ?_ (rep _ hne)
  apply (h.between uj).mpr
  rw [h.fix,←h.val u]
  exact ⟨h.rep.ready _,hu,h.prime.symm ej⟩

theorem row_live (hp : Pivots W f p) (hw : Cut.Alternates W)
    (he : Blocked W f p true t) : ∃ u k, Row W f p true t u k := by
  obtain ⟨u,eu,hu,gh⟩ := he.2
  by_contra ht
  apply gh
  refine h.connected_live (P := fun i => Check W f p i t) (hp _).1 (hp.edge h.part t)
    (Cut.Web.fits_row (G := Cut.web W hw) (hp.edge h.part t) t) ?_ (hu rfl) eu
  intro k i ek ei hk hi e g
  exact by_contra fun hh => ht ⟨i,k,⟨ei,fun _ => hi,hh⟩,e,ek,fun _ => hk,g⟩

theorem row (hp : Pivots W f p) (hw : Cut.Alternates W)
    (hs : Stage W f p d) (he : Blocked W f p d t) :
    ∃ u k, Row W f p d t u k := by
  cases d
  · exact h.row_all hs he
  exact h.row_live hp hw he

end Frame
end Rank2.Internal.Sack
