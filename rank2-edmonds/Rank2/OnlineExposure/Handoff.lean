import Rank2.OnlineExposure.Control

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Cmd

def trigger (r : Route D I) (p : Code A D) (q : I → Code A B) : Code A B :=
  .keep p (r.code .snd fun i => .seq .fst (q i))

theorem trigger_run [Field K] [DecidableEq K] (r : Route D I)
    (p : Code A D) (q : I → Code A B) (h : K → ℕ) (x : A K) :
    (trigger r p q).run h x =
      (p.run h x).bind (fun y => costed (r.fee 0) ((q (r.value y)).run h x)) := by
  rw [trigger,Code.run]
  congr 1
  funext y
  rw [r.ok h _ _ _ (y:=y) (w:=0) (by rfl)]
  simp [Code.run,Run.pure,Run.bind]

variable {p : Code A D} {r : Route D I}

@[macro_inline] def pass (R : Reader r) (e : EC p speed reserve) (k : I → Cmd A B) :
    EC (trigger r p (fun i => (k i).code)) speed reserve where
  run h x := Online.chain (e.run h x) (fun y =>
    Online.chain (R.get y) (fun i => (k i).run.run h x))
  same h g x := (e.same h g x).chain (fun _ =>
    Same.chain ⟨rfl,rfl⟩ (fun i => (k i).run.same h g x))
  ok := by
    intro K _ _ N h x y hx
    have a := e.ok h hx
    obtain ⟨hv,ht,hw⟩ := R.ok a.rep
    have b := (k (r.value (p.run h y).val)).run.ok h (hx.mono
      (Nat.le_add_right N (p.run h y).work))
    rw [trigger_run]
    simp only [Online.chain,Run.bind,costed,ht,Nat.zero_max]
    rw [hv]
    refine ⟨b.rep.mono ?_,congrArg₂ max a.peak b.peak,pay a.paid hw b.paid⟩
    dsimp only [code]
    omega

@[macro_inline] def hand (R : Reader r) (e : EC p c a) (k : I → Cmd A B)
    (hc : c ≤ speed := by decide) (ha : a ≤ reserve := by decide) :
    Cmd A B :=
  attach (pass R (e.mono hc ha) k)

@[simp] theorem code_hand (R : Reader r) (e : EC p c a) (k : I → Cmd A B)
    (hc : c ≤ speed) (ha : a ≤ reserve) :
    (hand R e k hc ha).code = trigger r p (fun i => (k i).code) :=
  Guard.spec_wrap _

theorem hand_ok [Field K] [DecidableEq K] {g : Gauge K}
    {x : A K} {P : I → Prop} {T : B K → Prop} {h : ℕ} {k : I → Cmd A B}
    (R : Reader r) (e : EC p c a) {hc : c ≤ speed} {ha : a ≤ reserve}
    (hp : Yields g p x (fun y => P (r.value y)) w h)
    (hq : ∀ i, P i → Yields g (k i).code x T n h) :
    Yields g (hand R e k hc ha).code x T (w+(r.fee 0+n)) h := by
  rw [code_hand]
  obtain ⟨y,hy,hP⟩ := hp
  obtain ⟨z,hz,hT⟩ := hq _ hP
  refine ⟨z,⟨?_,hz.low⟩,hT⟩
  rw [trigger_run]
  have hb := hy.run
  have ht := hz.run
  simp only [Run.Meets,Run.bind,costed,hb.1,ht.1,true_and]
  exact ⟨Nat.add_le_add hb.2.1 (Nat.add_le_add_left ht.2.1 _),max_le hb.2.2 ht.2.2⟩

end Cmd

end Rank2.OnlineExposure
