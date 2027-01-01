import FastLDMI.Audit.Dual.After

/-!
# Coverage of one dispatcher stage

The normal form and the query used here are consequences of the
executed branch, including the negative tight-pair test in the tail.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem pick (on : C.active z x) (room : C.height x ≤ E.peak) (budget : DataBound l b)
    (fx : Frame l E x) (since : Since l b (E.snap x))
    (n : E.Normal x A b) (pos : 0 < (E.live x).card) (stop : (E.face x).chart.stopped)
    (proper : Tree.Proper z.cap) (unit : z.high = true → z.cap = some 1)
    (h : E.Pick z x y r a) : AfterRun l E z x .choose y r a := by
  obtain ⟨u,k,go,store,eq,light,_,active,ht,_⟩ := ops.sizes n on room pos stop
  let v : Node t m X := ⟨x.tree,u⟩
  have e : E.face v = E.face x := eq
  have nf : E.Normal v A b := n.rewrite rfl e store
  have sv : Since l b (E.snap v) := by
    rw [snap,e]; exact since
  have fv : Frame l E v := frame budget nf.toGood (by rw [snap,e]; exact fx.safe) sv.current
  cases h with
  | special sizes tag =>
    obtain ⟨rfl,rfl⟩ := ops.det go sizes
    exact .special go tag fv
  | common sizes tag run =>
    obtain ⟨rfl,rfl⟩ := ops.det go sizes
    have ready := nf.ready (by rw [live,e]; exact pos)
    have stop' : (E.face v).chart.stopped := by rw [e]; exact stop
    have ll : v.tree.Light (E.live v) E.data.M (E.views.size v.raw) := by
      rw [live,e]; exact light
    have sel : v.tree.Selection (E.live v) E.data.M (E.views.size v.raw)
        (E.select v).out.1 (E.select v).out.2 := ready.select ll
    have q : Query E.data v.tree (E.face v) (E.select v).out.2 false z.cap :=
      ⟨ready,stop',proper,by simp,_,_,ll,sel,(decide_eq_false tag).symm⟩
    exact .common go tag fv (common ops budget nf active (ht.trans room) fv.safe sv q unit run)

theorem stage (s : E.Dimensions) (on : C.active w.zone x) (room : C.height x ≤ E.peak)
    (budget : DataBound l b)
    (cur : E.Current A b w x) (safe : Safe l (E.snap x)) (since : Since l b (E.snap x))
    (h : E.Stage w x y r a) : StageRun l E w x y r a := by
  cases h with
  | go sr after =>
    rename_i v j k
    obtain ⟨n,fv,sv,active,ht,j,rep,receipt⟩ := search ops s budget cur on room safe since sr
    refine .go (frame budget cur.normal.toGood safe since.current) sr fv ?_
    generalize e : (E.next w x v).out = tag at after ⊢
    cases after with
    | cut => exact .cut
    | retry => exact .retry
    | choose run =>
      rw [next_eq] at e
      split at e
      next inside =>
        split at e
        · cases e
        next retry =>
          have stop : (E.face v).chart.stopped := by
            apply receipt.stopped
            cases hi : w.zone.high with
            | true => exact Or.inl rfl
            | false =>
              exact Or.inr (le_antisymm (card_le_card receipt.live)
                (Nat.le_of_not_lt (fun k => retry ⟨hi,k⟩)))
          have pos : 0 < (E.live v).card := by
            have lower := inside.2.1
            rw [cur.zone] at lower
            exact (Zone.floor_pos _).trans_le lower
          exact pick ops active ht budget fv sv n pos stop cur.proper cur.unit run
      · cases e

end FastLDMI.Audit.Dual
