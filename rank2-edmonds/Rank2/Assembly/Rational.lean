import Rank2.Assembly.Restore

/-! One polynomial in the true bit length, uniform in the dimensions
and common to both algorithms. The extension dimension contributes only
through the upper bound on the distinct-scalar alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Extension Recovery Polynomial
attribute [local irreducible] Pencil.rank
variable [DecidableEq K] {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {z : Fin d → K} {w' : ℕ} {full : Bool}

def capacity (c m : ℕ) := c*width m^2

theorem bits_poly (P Q H : ℕ[X]) (C G G' c : ℕ) : ∃ R : ℕ[X], ∀ n p m : ℕ,
    0 < n → 0 < p → ∀ a : Data n p m ℚ,
    finishH P Q H C G G' n p m (capacity c m) (inputLength a) ≤ R.eval (inputLength a) := by
  let L := fun x : NonemptyInput => inputLength x.a
  have h := fun x : NonemptyInput => dims_le x.a x.hn x.hp
  have hn : Poly L NonemptyInput.n := Poly.basic fun x => (h x).1
  have hp : Poly L NonemptyInput.p := Poly.basic fun x => (h x).2.1
  have hm : Poly L NonemptyInput.m := Poly.basic fun x => (h x).2.2
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  have ht := (Poly.const _ 2).mul ((((Poly.const _ 1).add hn).add hp).add hm)
  have hb := ht.prepare ((Poly.const _ C).mul ht) ((Poly.const _ G).mul ((Poly.const _ 4).mul ht)) hl
  have hw := (Poly.const _ 1).add hm
  have hd : Poly L (fun x => capacity c x.m) := by
    simp only [capacity,pow_two]
    exact (Poly.const _ c).mul (hw.mul hw)
  have hz : Poly L (fun x => logarithm (capacity c x.m)) :=
    (hd.add (Poly.const _ 1)).mono fun _ => Nat.add_le_add_right (Nat.log_le_self ..) _
  have ha := ((Poly.const _ 2).mul hz).add (Poly.const _ 2)
  have hu := (hb.add ha).add (Poly.const _ 5)
  have hg := Poly.const L G'
  have hv := hu.add (pass_poly P hm hd hg hu (Poly.const _ 2))
  have hx := (hu.add hd).add hm
  have hi := (Poly.const _ 2).add (Poly.eval P hx)
  have hs := hi.add (hm.mul (Poly.eval Q hx))
  have hr := Poly.eval H ((((hm.add hd).add hg).add hu).add hs)
  obtain ⟨R,hR⟩ := hb.add (ha.add (hv.add hr))
  exact ⟨R,fun n p m hn hp a => hR ⟨n,p,m,a,hn,hp⟩⟩

def Works (full : Bool) (q : Solver n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := q.run (fun _ => 0) a
    R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧
      (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2)) ∧
  (∀ a : Data n p m ℚ, Returns full a (q.run bits a) w (P.eval (inputLength a)))

theorem empty (P : ℕ[X]) (m : ℕ) (he : n = 0 ∨ p = 0) (full : Bool) :
    Works full (Grid.trivial n p m) (1+3*m) P := by
  obtain ⟨h,h'⟩ := Grid.empty P m he
  refine ⟨fun K _ _ a => ?_,fun a => ?_⟩
  · obtain ⟨⟨ha,ho,hw,hc⟩,_⟩ := h K a
    exact ⟨ha,hc,fun _ => ⟨ho,hw⟩⟩
  · obtain ⟨⟨ha,ho,hw,hc⟩,_,hb⟩ := h' a
    exact ⟨ha,hc,hb,fun _ => ⟨ho,hw⟩⟩

theorem works {D G' t : ℕ} {r : Standalone m} {pre : Pre n p m} {R : ℕ[X]}
    (hp : Prepared pre t C G) (hq : Stage.Achieves q (2*m) 0 w P)
    (hu : Stage.Achieves u 2 0 w' Q) (hh : Envelopes Q H) (hf : Inspects f v G')
    (hr : Simulated (answer full q u f) r D)
    (hb : ∀ a : Data n p m ℚ,
      finishH P Q H C G G' n p m d (inputLength a) ≤ R.eval (inputLength a)) :
    Works full (finish pre r) (t+unitW full D d m w w' v+3) R := by
  refine ⟨fun K _ _ a => ?_,fun a => ?_⟩
  · have h : InputBound none 0 a :=
      ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    obtain ⟨ha,hc,_,ho⟩ := finish_ok hp hq hu hh hf hr h
    exact ⟨ha,hc,fun z => ⟨(ho z).1,(ho z).2.1⟩⟩
  · obtain ⟨ha,hc,hb',ho⟩ := finish_ok hp hq hu hh hf hr (input_small a)
    exact ⟨ha,hc,hb'.trans (hb a),fun z => ⟨(ho z).1,(ho z).2.1⟩⟩

end Rank2.Assembly

