import Rank2.UniformForest.Offer

/-! A full vector of actual pivot bits, with the prescribed default
off the active support. As with the join tests the communication
through the source selector is exact, including for unrestricted
stored payloads and continuation-based use. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

open Circuit
namespace Reader
variable {q : Circuit.Reader A (Key m I J)} {B : Support m} {i : I} {d : Bits m}

@[macro_inline] def pivot (r : Reader q c b) (i : I) (v : Fin m) :
    EC (Code.isZero (q (.terminal (v,0) i))) c 0 :=
  EC.isZero (r.slot _) r.room

@[macro_inline] def pins (r : Reader q c b) (d : Bits m) (i : I) :
    Marks.Pattern A m (Fin 2) where
  step h y v := if d.get v then pick ((r.pivot i v).run h y) 1 0 else .step 0 24
  same := by
    intro K _ _ h g y v
    split
    · exact pick_same ((r.pivot i v).same h g y) 1 0
    exact ⟨rfl,rfl⟩

def active (B : Support m) : {v // B v = true} ↪ Fin m := ⟨Subtype.val,Subtype.val_injective⟩

theorem invited (r : Reader q c b) (i : I) (hd : ∀ v, d.get v = B v) :
    (r.pins d i).Serves (active B) (fun v => chooseIndex i q v) c 1 := by
  intro K _ _ N h x y hx
  constructor
  · intro v
    simp only [pins,active,Function.Embedding.coeFn_mk,hd,v.property,ite_true]
    have hp := (r.pivot i v).ok h hx
    exact pick_ok (1 : Fin 2) 0 hp (by have := r.room;omega)
  intro v hv
  have he : ¬ B v = true := fun h => hv ⟨⟨v,h⟩,rfl⟩
  simp only [pins,hd,he,Bool.false_eq_true,ite_false]
  exact ⟨by decide,rfl⟩

@[macro_inline] def anchors (r : Reader q c b) (d : Bits m) (i : I)
    (hd : ∀ v, d.get v = B v) :
    Marks (Circuit.anchors B i q) (fun v : Vector (Fin 2) m => v.get) c (m*2+1) where
  run h y := fill ((r.pins d i).step h y)
  ok := by
    intro K _ _ N h x y hx
    have ht := ((r.pins d i).sweep (r.invited i hd)).ok h hx
    obtain ⟨w,hh,hw⟩ := ht
    refine ⟨w+0,?_,hw⟩
    unfold Circuit.anchors
    rw [← Nat.max_zero (fill _).peak]
    refine hh.bind ?_
    have he : (fun v => if hg : B v then
        (fill ((r.pins d i).step h y)).val.get (active B ⟨v,hg⟩) else 0) =
        (fill ((r.pins d i).step h y)).val.get := by
      funext v
      by_cases hg : B v = true
      · rw [dite_eq_left hg];rfl
      rw [dite_eq_right hg,Measure.value]
      simp only [pins,hd,hg,Bool.false_eq_true,ite_false,Run.step]
    exact he.symm ▸ Trace.label h x _
  same := by
    intro K _ _ h g y
    have he := fill_same (f:=(r.pins d i).step h y) (f':=(r.pins d i).step g y)
      (fun v => ⟨((r.pins d i).same h g y v).1,((r.pins d i).same h g y v).2⟩)
    exact ⟨he.val,he.work⟩

end Reader
end Rank2.UniformForest
