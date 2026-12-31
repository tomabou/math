import Rank2.UniformExtension.Route

/-! Return the rank and canonical mask with their joint height and
time bounds. Include the empty-dimension case without charging a
rational input of length one for fictitious nonempty matrices. -/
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


theorem crest_poly (P Q H : ℕ[X]) (C G c : ℕ) : ∃ R : ℕ[X], ∀ n p m : ℕ,
    0 < n → 0 < p → ∀ a : Data n p m ℚ,
    crest P Q H C G n p m (capacity c m) (inputLength a) ≤ R.eval (inputLength a) := by
  let L := fun x : NonemptyInput => inputLength x.a
  have h := fun x : NonemptyInput => dims_le x.a x.hn x.hp
  have hn : Poly L NonemptyInput.n := Poly.basic fun x => (h x).1
  have hp : Poly L NonemptyInput.p := Poly.basic fun x => (h x).2.1
  have hm : Poly L NonemptyInput.m := Poly.basic fun x => (h x).2.2
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  have hb := UniformPre.poly C hn hp hm hl
  have hw := (Poly.const _ 1).add hm
  have hd : Poly L (fun x => capacity c x.m) := by
    simp only [capacity,pow_two]
    exact (Poly.const _ c).mul (hw.mul hw)
  have hz : Poly L (fun x => logarithm (capacity c x.m)) :=
    (hd.add (Poly.const _ 1)).mono fun _ => Nat.add_le_add_right (Nat.log_le_self ..) _
  have ha := ((Poly.const _ 2).mul hz).add (Poly.const _ 2)
  have hu := (hb.add ha).add (Poly.const _ 5)
  have hg := Poly.const L G
  have hv := hu.add (pass_poly P hm hd hg hu (Poly.const _ 2))
  have hx := (hu.add hd).add hm
  have hi := (Poly.const _ 2).add (Poly.eval P hx)
  have hs := hi.add (hm.mul (Poly.eval Q hx))
  have hr := Poly.eval H ((((hm.add hd).add hg).add hu).add hs)
  obtain ⟨R,hR⟩ := hb.add (ha.add (hv.add hr))
  exact ⟨R,fun n p m hn hp a => hR ⟨n,p,m,a,hn,hp⟩⟩

def Works (full : Bool) (cfg : UniformMM.Config) (T : Device m)
    (n p w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := T.run cfg (fun _ => 0) a
    R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧
      (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ First a R.val.2)) ∧
  (∀ a : Data n p m ℚ, Ranked full a (T.run cfg bits a) w (P.eval (inputLength a)))

theorem certified {R : ℕ[X]}
    (hp : UniformPre.Ready cfg C U s (UniformPre.span n p m))
    (hq : Stage.Achieves q (2*m) 0 w P) (hu : Stage.Achieves u 2 0 w' Q)
    (hh : Envelopes Q H) (hf : Inspects f v G)
    (hr : Coupled D (answer full q u f) r)
    (hb : 0 < n → 0 < p → ∀ a : Data n p m ℚ,
      crest P Q H C G n p m d (inputLength a) ≤ R.eval (inputLength a)) :
    let N := UniformPre.span n p m
    let t := UniformPre.runW n p m (UniformPre.price C s N) (UniformPre.price U s N)
    Works full cfg ⟨d,answer full q u f,r⟩ n p (budget m t (charge full D d m w w' v)) R := by
  intro N t
  let T := Device.mk d (answer full q u f) r
  refine ⟨fun K _ _ a => ?_,fun a => ?_⟩
  · have h : InputBound none 0 a :=
      ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    obtain ⟨ha,hc,_,ho⟩ := show Ranked full a (T.run cfg (height none) a)
        (budget m t (charge full D d m w w' v)) (crest P Q H C G n p m d 0) by
      by_cases he : n=0 ∨ p=0
      · exact empty_side he T cfg none a
      exact use_core he hp hq hu hh hf hr h
    exact ⟨ha,hc,ho⟩
  · by_cases he : n=0 ∨ p=0
    · exact empty_side he T cfg Rank2.rational a
    obtain ⟨ha,hc,hb',ho⟩ := use_core he hp hq hu hh hf hr (input_small a)
    exact ⟨ha,hc,hb'.trans (hb (by omega) (by omega) a),ho⟩

end Rank2.Dynamic
