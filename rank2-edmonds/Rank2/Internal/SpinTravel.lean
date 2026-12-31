import Rank2.Internal.SpinSamples
import Rank2.Internal.Translation
import Rank2.Internal.Evidence

/-! Relate the two numerical updates both to the reversible graph
motions and to one displacement of the scalar transfer. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Transfer Pencil Surface Bridge
open Rank2.Prime (clean Edge Standard)

variable {m n d h : ℕ} {K : Type} [Field K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {u v t : K} {i : Fin m} {M : Surface m K}
    {τ : Fin n → Fin m}

theorem ready (hi : Setup g h z a C b) : Ready (initial a C b) :=
  ⟨hi.pairwise,hi.active⟩

theorem Ready.standard (hm : Ready M) : Standard (clean (W M)) :=
  Rank2.Prime.standard hm.frame hm.localAt

theorem Ready.travel (hm : Ready M) (hd : M.det i t ≠ 0) (hn : Ready (M.update i t)) :
    Travel (W M) (W (M.update i t)) i := by
  have hr := of_regular ((M.det_iff i t).mp hd)
  rw [Scene.update_general M hr] at hn ⊢
  have hh := Pulse.pair hm.frame hr hn.frame hm.standard hn.standard
  exact ⟨hm.standard,hn.standard,hh.1,hh.2⟩

def sites (s : Fin 6 → Fin m) : Fin 2 → Fin m := ![s 5,s 4]
def values (u v t : K) (r : Bool) : Fin 2 → K := ![t*u,if r then t*v else 0]
def shifts (s : Fin 6 → Fin m) (u v t : K) (r : Bool) :=
  Bundle.extend (sites s) (values u v t r)

theorem shifts_eq (s : Fin 6 → Fin m) (u v t : K) (r : Bool) :
    shifts s u v t r = spike (s 5) (t*u) + (if r then spike (s 4) (t*v) else 0) := by
  funext i
  cases r <;> simp [shifts,Bundle.extend,Fin.sum_univ_two,sites,values,spike_apply,eq_comm] <;> rfl

def Reached (a : Left m K) (C : Mid m K) (b : Right m K) (x : Fin m → K)
    (N : Surface m K) : Prop :=
  ∃ S, Resolves C (scales x) S ∧ N = Surface.point a C S b

theorem Clear.reached (hc : Clear (initial a C b) s u v t) (r : Bool) :
    Reached a C b (shifts s u v t r) (turn (initial a C b) s u v t r) := by
  have hr : regular C (scales (spike (s 5) (t*u))) :=
    ((initial a C b).det_iff _ _).mp hc.left
  have he : step₁ (initial a C b) s u t = Surface.point a C (res C (scales (spike (s 5) (t*u)))) b := by
    rw [step₁,initial,update_eq (of_regular hr),zero_add]; rfl
  rw [shifts_eq]
  cases r
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact ⟨_,of_regular hr,he⟩
  · have hr' := ((step₁ (initial a C b) s u t).det_iff _ _).mp hc.right
    rw [he] at hr'
    have hs : regular (advance C (res C (scales (spike (s 5) (t*u)))))
        (scales (spike (s 4) (t*v))) := hr'
    simp only [ite_true,Reached,scales_add,turn,step₂,he]
    exact ⟨_,(of_regular hr).compose (of_regular hs),update_point (of_regular hs) a b⟩

variable [DecidableEq K]

theorem Picked.travel (hp : Picked M s u v t) (hm : Ready M) (hy : Ready (step₁ M s u t))
    (hz : Ready (step₂ M s u v t)) :
    ShiftPair (W M) (W (step₁ M s u t)) (W (step₂ M s u v t)) (s 4) (s 5) :=
  ⟨hm.travel hp.clear.left hy,hy.travel hp.clear.right hz,
    hp.origin (r := false) hm hy,hp.origin (r := true) hm hz⟩

theorem Picked.first_prime (hp : Picked M s u v t) (hm : Ready M)
    (hy : Ready (step₁ M s u t)) (ht : Path (W M) τ (s 4) (s 5))
    (hr : Pulse.Rigid (clean (view (W M) τ))) :
    Naji.Prime (Edge (view (W (step₁ M s u t)) τ)) := by
  have hh := hm.travel hp.clear.left hy
  have he := view_same τ (ht.once.graph hh.start hh.stop hr
    (view_includes τ (hp.origin (r := false) hm hy)) hh.forward)
  rw [step₁,he]
  exact ht.prime

theorem Picked.second_prime (hp : Picked M s u v t) (hm : Ready M)
    (hy : Ready (step₁ M s u t)) (hz : Ready (step₂ M s u v t))
    (ht : Path (W M) τ (s 4) (s 5)) (hr : Pulse.Rigid (clean (view (W M) τ)))
    (hq : Quiet (W (step₁ M s u t)) τ) :
    Naji.Prime (Edge (view (W (step₂ M s u v t)) τ)) := by
  rw [(hp.travel hm hy hz).second ht hr hq]
  exact ht.prime

structure Saved (M : Surface m K) (s : Fin 6 → Fin m) (u v t : K)
    (τ : Fin n → Fin m) : Prop where
  ready : Ready (step₂ M s u v t)
  retained : Kept (view (W M) τ) (view (W (step₂ M s u v t)) τ)

theorem Picked.saved (hp : Picked M s u v t) (hm : Ready M)
    (hy : Ready (step₁ M s u t)) (hz : Ready (step₂ M s u v t))
    (ht : Path (W M) τ (s 4) (s 5)) (hr : Pulse.Rigid (clean (view (W M) τ)))
    (hq : Quiet (W (step₁ M s u t)) τ) (hq' : Quiet (W (step₂ M s u v t)) τ) :
    Saved M s u v t τ :=
  ⟨hz,(hp.travel hm hy hz).finish ht hr hq hq'⟩

end Rank2.Internal.Sack.Spin
