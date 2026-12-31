import Rank2.Retain.Outside

/-! A short group which passed its three tests. -/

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

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}
variable {E E' : Finset (Line m)} {G : Area m} {φ : K →+* F} {uF : Line m → F}

def Exhausted (B : Mid m K) (H : Flat m K) (j : Fin m) (S : Area m) :=
  ∀ e : T, e.1 ∈ H.toRoute.dead → e.1 ∉ S →
    ∀ α, Stops B S (H.axis (j,α)) (Pi.single e 1)

def Terminal (B : Mid m K) (D : Matrix T J K) (H : Flat m K) (j : Fin m) (S : Area m) :=
  ∀ α, Clip B D S (H.axis (j,α))

def Obeys (B : Mid m K) (l : Log m K) (E : Finset T) (j : Fin m) (S : Area m) :=
  ∀ e ∈ l.page.active, e ∉ E → e ∉ l.page.own j →
    ∀ o, l.recs e = some o → ∀ α, Stops B S (l.flat.axis (j,α)) (normal o (l.raw e))

structure Clear (B : Mid m K) (D : Matrix T J K) (l : Log m K) (E : Finset T)
    (j : Fin m) (S : Area m) : Prop where
  range : Pocket l.flat.toRoute j S
  done : Exhausted B l.flat j S
  terminal : Terminal B D l.flat j S
  obeys : Obeys B l E j S

theorem Clear.mono (hs : Clear B D l E j S) (he : E ⊆ E') : Clear B D l E' j S :=
  { hs with obeys := fun e h hn => hs.obeys e h (mt (@he e) hn) }

theorem Exhausted.off (hd : Exhausted B H j S) (he : e.1 ∈ H.toRoute.dead) (α : Fin 2) :
    outside B S (H.axis (j,α)) e = 0 := by
  unfold outside
  split
  · rfl
  next hn => exact (stops_single _).mp (hd e he hn α)


theorem Clear.consistent (hl : Clean g h B D l) (hs : Clear B D l E j S) (α : Fin 2) :
    Consistent l E (liftHom m K) (outside B S (l.flat.axis (j,α))) := by
  intro e hE o he
  by_cases hd : o.ends.l.1 ∈ l.flat.toRoute.dead
  · rw [hs.done.off hd,hs.done.off ((hl.dead he).mp hd),mul_zero]
  have hd' := mt (hl.dead he).mpr hd
  by_cases ho : o.ends.l.1 ∈ l.flat.toRoute.zone j
  · rw [outside,outside,ite_eq_left (hs.range.base ho),
      ite_eq_left (hs.range.base ((hl.peers he).mp ho)),mul_zero]
  have hz := hs.obeys e ((Page.at_active (u:=l.page) he).mpr hd) hE
    (mt (Page.at_own (u:=l.page) he).mp ho) o he α
  rw [outside,outside,ite_eq_right (mt (hs.range.mem hd).mp ho),
    ite_eq_right (mt (hs.range.mem hd').mp (mt (hl.peers he).mpr ho))]
  exact (stops_at _ _).mp hz

theorem Clear.zero (hl : Clean g h B D l) (hs : Clear B D l E j S) :
    let f := liftHom m K
    (l.flat.rows j).map f * res ((B * proj S K).map f) (displacement (Large.boolSet univ) 0) *
      (B.map f - (B * proj S K).map f) * (normals l E).map f = 0 := by
  intro f
  rw [project_row (Flat.on_zone hl.valid hs.range)]
  ext α e
  have hc := normal_iff.mpr (hs.consistent hl α)
  have hh := outside_row B S (l.flat.rows j) α
  dsimp only at hh
  change (outside B S ((l.flat.rows j).row α)) ᵥ* _ = 0 at hc
  rw [← hh] at hc
  exact congrFun hc e

theorem Clear.pass (hl : Clean g h B D l) (hs : Clear B D l E j S) :
    let f := liftHom m K
    (l.flat.rows j).map f * res ((B * proj S K).map f) (displacement (Large.boolSet univ) 0) *
      D.map f = 0 := by
  intro f
  rw [project_row (Flat.on_zone hl.valid hs.range)]
  ext α r
  exact congrFun (congrFun (clip_iff.mp (hs.terminal α)) ()) r

end Rank2.Local

