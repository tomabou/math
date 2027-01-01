import FastLDMI.Audit.Sites.KeyMethod

/-!
Translate the numerical branch decision to an execution invoking the
physical procedures. In `Service` the cost and value come from the same
reply. The boolean is an input fixed by `flagKey`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section

variable {U : Type} [DecidableEq U] [Fintype V] [DecidableEq K]
    {C : Crag.Context U V K} {p : V} {X : Card V K} {r : List V}
    {q : V → V} {Q : V → ℤ} {z : Audit.Sparse.Buffer V}
    {Y : Crag.Folio U V K} {w : Axis U}

inductive Service (z : Audit.Sparse.Buffer V) (w : Axis U) (d : Axis V)
    (C : Crag.Context U V K) (q : V → V) (p : V) (r : List V) (k : ℕ) (X : Card V K) :
    Bool → Crag.Folio U V K → ℕ → Prop
  | small {o t y} :
      PlantKeys z q C.form k C.dummy (bits C.dummy) C.mate X.label (.keyed X.keys) o t →
      y = serveSmall d C q X o t →
      Service z w d C q p r k X false y.val (steps [.read,.jump]+y.time)
  | large {W cells xs o t y} :
      BeginKeys z d k C.arms r C.hub q C.form X.label.site p C.star C.dummy C.mate
        W cells xs o t →
      y = serveLarge w d C p X W cells o t →
      Service z w d C q p r k X true y.val (steps [.read,.jump]+y.time)

theorem Service.exact {b : Bool} (v : Direct X.keys) (a : Ready d X.keys.rows)
    (x : Service z w d C q p r k X b Y m) :
    let y := Dale.method w d C q p r k X.label.site b
    y.val = Y ∧ y.time = m := by
  cases x with
  | small t e =>
    rw [e]
    simp only [Dale.method,Pulse.test_val,Pulse.test_time,Bool.false_eq_true,↓reduceIte,
      callSmall a v t,steps,List.length_cons,List.length_nil,true_and]
  | large t e =>
    rw [e]
    simp only [Dale.method,Pulse.test_val,Pulse.test_time,↓reduceIte,callLarge t w,
      steps,List.length_cons,List.length_nil,true_and]

theorem service (z : Audit.Sparse.Buffer V) (w : Axis U)
    (v : Direct X.keys) (a : Ready d X.keys.rows) (b : Dispatch d C q p r k X.label) :
    let i := (flagKey C.star p X).val
    let y := Dale.method w d C q p r k X.label.site i
    Service z w d C q p r k X i y.val y.time := by
  dsimp only
  rw [flag_exact v]
  unfold Dispatch at b
  cases e : (Dale.flag C.star p X.label.site).val with
  | false =>
    rw [e,if_neg (by decide)] at b
    obtain ⟨o,t,x,_⟩ := b
    have f := plant_keys z (bit_spec C.dummy) x _ v.1.shows
    simp only [Dale.method,Pulse.test_val,Pulse.test_time,Bool.false_eq_true,↓reduceIte,
      callSmall a v f]
    exact .small f rfl
  | true =>
    rw [e,if_pos rfl] at b
    obtain ⟨N,xs,o,t,y,_⟩ := b
    obtain ⟨W,c,g,rfl⟩ := begin_keys z y
    simp only [Dale.method,Pulse.test_val,Pulse.test_time,↓reduceIte,callLarge g w]
    exact .large g rfl

end
end FastLDMI.Audit.Sites
