import Rank2.Internal.SeatSubmit
import Rank2.Reduce.Clause

/-! Each charged record can be tested against its original problem.
A nonzero link comes from two genuine live positions in that problem. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m


structure Genuine (B : Mid m K) (D : Matrix T J K) (P : Area m) (t : Eqn m K) : Prop where
  source : Source B D P t
  left : t.l.1 ∈ P
  right : t.r.1 ∈ P
  kill : t.c = 0 → t.r = t.l
  active : t.c ≠ 0 → ∃ v, Clip B D P v ∧ v t.l ≠ 0

theorem Genuine.replace {t : Eqn m K} {R : Matrix T I K}
    (h : Genuine B D P t) (he : Share D R) : Genuine B R P t where
  source v hv := h.source v (he.clip.mpr hv)
  left := h.left
  right := h.right
  kill := h.kill
  active h₀ := by
    obtain ⟨v,hv,ht⟩ := h.active h₀
    exact ⟨v,he.clip.mp hv,ht⟩

namespace Layout
variable {s : Layout m q} {H : Flat q K} {r' : Line q} {σ : Type} {g : Gauge K} {h : ℕ}

theorem Reported.genuine (hH : Reported s B D H) (a : s.Pin) :
    Genuine B D s.area (s.rule H a) := by
  have he := hH.valid.nz (s.index a)
  refine ⟨fun v hv => (hH.rules v).mpr hv a,a.property,?_,?_,?_⟩
  · change (s.peer H.toRoute a).1 ∈ s.area
    by_cases ha : s.index a ∈ H.live
    · obtain ⟨b,hb⟩ := hH.pin_root a ha
      rw [peer_index ha hb]; exact b.property
    · simpa [peer,ha] using a.property
  · intro hz
    have ha := mt he.mpr (show ¬ H.wt (s.index a) ≠ 0 from not_not.mpr hz)
    change s.peer H.toRoute a = a.val
    simp [peer,ha]
  · intro hn
    refine ⟨_,hH.fill (hH.valid.axis (H.root (s.index a))),?_⟩
    change s.fill _ a.val ≠ 0
    rw [fill_at,Flat.axis_self]; exact hn

def tag (B : Mid m K) (D : Matrix T J K) (P : Area m) (x : σ) (r : Clause m σ) (c : K) :=
  r.origin = x ∧ Genuine B D P (r.ends.eqn c)

open Large Large.Flow Code Internal
variable [DecidableEq K]

abbrev Submit (m q : ℕ) := Both (Flat.Weights q) (File m)

def gather (s : Layout m q) : Code (Submit m q) (Book.Stack m s.Pin) :=
  .pair (.tab fun a => .atIdx .fst (s.index a)) .snd

def publish (s : Layout m q) (L : Route q) (x : σ) (b : Page m σ) :
    Flow (Submit m q) (File m) (Page m σ) :=
  (Seat.list s).bind fun positions =>
    (Seat.submit s L x positions b).bind fun y => exec .snd y

theorem publish_ok {b₀ : Book m σ K} (hH : Reported s B D H)
    (hh : ∀ i, height g (H.wt i) ≤ h) (hb : b₀.Sound g h) (x₀ : σ) :
    ∃ b', b₀.Added b' g h (Clip B D s.area) (tag B D s.area x₀) ∧
      Holds (s.publish H.toRoute x₀ b₀.page) (height g) (H.wt,b₀.file) b'.file b'.page
        (92*q+(58*m+2)*(b₀.left-b'.left)) (Flat.tax m h) := by
  obtain ⟨b',ha,hs⟩ := Seat.submit_ok s x₀ hb hH.valid hh (Seat.positions s)
  have hu := Seat.list_ok g (W:=Submit m q) (H.wt,b₀.file) s
  have hv : Meets ((.snd : Code (Submit m q) (File m)).run (height g) (H.wt,b'.file))
      b'.file 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx := hs.bind (f:=fun y => exec .snd y) (exec_spec hv _)
  refine ⟨b',ha.map (fun v => (Seat.complete s H v).trans (hH.rules v)) ?_,
    (hu.bind hx).weaken ?_ (by omega)⟩
  · rintro _ _ ⟨u,_,rfl,rfl⟩
    refine ⟨rfl,?_⟩
    simpa only [Seat.entry,Seat.edge_eq,rule,weight,Seat.pin_index] using
      hH.genuine (Seat.pin s u)
  · have := Seat.length_le s; omega
end Layout
end Rank2.Local
