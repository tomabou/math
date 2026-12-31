import Rank2.UniformExtension.Bridge

/-! The two level search is the sole width-dependent input of this
wrapper. Arbitrary original rectangular dimensions use a single supplied
square multiplication configuration and this same core. -/
set_option autoImplicit false
namespace Rank2.Dynamic
open Matrix Run Pencil Compress Assembly Extension Recovery Polynomial
open UniformExtension (Coupled Side display allowance)
open UniformDense (pass tick)
variable {K : Type} [Field K] {n p m d w v t b C G D c : ℕ}
    {a : Data n p m K} {B : Basic m K} {g : Gauge K}
    {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {w' : ℕ} {full : Bool} {r : Side d m (UniformExtension.width d)}
    {cfg : UniformMM.Config} {s U : ℝ}
attribute [local irreducible] Pencil.rank

variable [DecidableEq K]

/-- The dimension guard and dispatch pay eight steps. A handoff pays
four. The final twelve cover the rank shift, projections and return. -/
def Device.run (T : Device m) (cfg : UniformMM.Config) (h : K → ℕ)
    (a : Data n p m K) : Run (ℕ × Support m) :=
  tick 8 <| if n=0 ∨ p=0 then
    (Code.pair (Code.number 0) (Code.tab fun _ => Code.flag false) :
      Solver n p m).run h a
  else
    pass (UniformPre.compute cfg h a) fun z =>
    pass (pack h z.2) fun x =>
    pass (display T.source T.target h x) fun y =>
      .step (z.1+y.1-(m+m),y.2) 12

def budget (m t v : ℕ) := t+packW m+v+3*m+40

def crest (P Q H : ℕ[X]) (C G n p m d b : ℕ) :=
  let h := UniformPre.peak C n p m b
  h + unitH P Q H m d G h

theorem use_core (he : ¬ (n=0 ∨ p=0))
    (hp : UniformPre.Ready cfg C U s (UniformPre.span n p m))
    (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G)
    (hr : Coupled D (answer full q u f) r) (ha : InputBound g b a) :
    let N := UniformPre.span n p m
    let t := UniformPre.runW n p m (UniformPre.price C s N) (UniformPre.price U s N)
    Ranked full a ((Device.mk d (answer full q u f) r).run cfg (height g) a)
      (budget m t (charge full D d m w w' v)) (crest P Q H C G n p m d b) := by
  let z := UniformPre.compute cfg (height g) a
  have hpre := (hp.compute_ok ha).mono le_rfl
    (show UniformPre.heightCore C n p m b ≤ UniformPre.peak C n p m b from
      Nat.le_add_right ..)
  have hx := (hp.compute_ok ha).val
  have hb : (UniformPre.decoded z.val.2).Small g (UniformPre.peak C n p m b) :=
    ⟨hx.short.1.mono (Nat.le_add_right ..),hx.short.2.1.mono (Nat.le_add_right ..),
      hx.short.2.2.mono (Nat.le_add_right ..)⟩
  obtain ⟨y,hy,hk⟩ := supplied hq hu hh hf hr hb
  have ht := pack_ok hb
  have h₁ : z.val.1+y.1-(m+m)=Pencil.rank a (Support.all m) := by
    rw [hk.1,← shifted_rank hx.universal,← two_mul,Nat.add_sub_cancel_left]
  dsimp only [z] at ht hy h₁
  simp only [Ranked,Device.run,ite_eq_right he,pass,tick,step,ht.1,hy.1]
  have hw := hpre.work
  have hb' := hpre.peak
  unfold Meets at ht hy
  refine ⟨h₁,?_,?_,fun z' => ?_⟩
  · unfold budget UniformPre.runW
    omega
  · dsimp only [crest]
    omega
  · have ho := first_of_instance hx.universal (hk.2 z')
    exact ⟨ho.optimal, h₁.symm ▸ ho.optimal.witness, ho⟩

theorem empty_side (he : n=0 ∨ p=0) (T : Device m) (cfg : UniformMM.Config)
    (g : Gauge K) (a : Data n p m K) :
    Ranked full a (T.run cfg (height g) a) (budget m t v) b := by
  obtain ⟨⟨ha,ho,hw,hc⟩,_,hb⟩ := (Grid.empty_correct he a g).result
  unfold Ranked Device.run
  rw [ite_eq_left he]
  exact ⟨ha,(Nat.add_le_add_left hc 8).trans (by unfold budget;omega),
    hb.trans (Nat.zero_le b),fun _ => ⟨ho,hw,ho.first_empty he⟩⟩

end Rank2.Dynamic
