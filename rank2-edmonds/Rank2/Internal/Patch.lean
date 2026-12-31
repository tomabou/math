import Rank2.Internal.Arrow

/-! Any single failed order test is stored on the two seeds
and at most three other sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag BoolMM

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j p q x y t v k l r : Fin m}
    {a c e f : SiteAddr D m} {L : Library d m} {H : Polynomial ℕ}
    {A : Mid m K}

structure Patch (W : Cells m K) (V : Set (Fin m)) (i j p q : Fin m) : Prop where
  good : Sound W V
  red : i ∈ V ∧ j ∈ V ∧ Color W true i j
  blue : p ∈ V ∧ q ∈ V ∧ Color W false p q

omit [DecidableEq K] in
theorem Patch.seeds (hh : Patch W V i j p q) : Seeds W i j p q :=
  ⟨hh.red.2.2,hh.blue.2.2,hh.good.proper i hh.red.1 j hh.red.2.1,
    hh.good.proper p hh.blue.1 q hh.blue.2.1⟩

omit [DecidableEq K] in
theorem Patch.failure (hh : Patch W V i j p q) (hx : x ∈ V) (hy : y ∈ V) (ht : t ∈ V)
    (hn : ∀ F, x ∈ F → y ∈ F → t ∈ F → ¬Criteria W F i j p q) :
    Draft W V (names i j p q x y t) := by
  refine ⟨?_,hh.seeds.red.ne (hh.good.scalar _ hh.red.1),
    hh.seeds.blue.ne (hh.good.scalar _ hh.blue.1),hh.seeds,
    hn _ ⟨4,rfl⟩ ⟨5,rfl⟩ ⟨6,rfl⟩⟩
  intro s
  fin_cases s
  · exact hh.red.1
  · exact hh.red.2.1
  · exact hh.blue.1
  · exact hh.blue.2.1
  · exact hx
  · exact hy
  · exact ht

omit [DecidableEq K] in
theorem Patch.first (hh : Patch W V i j p q) (hc : Cycle W V i j p q x y t) :
    Draft W V (names i j p q x y t) :=
  hh.failure hc.1 hc.2.1 hc.2.2.1
    (fun _ hx hy ht hg => hg.first _ hx _ hy _ ht hc.2.2.2)

omit [DecidableEq K] in
theorem Patch.second (hh : Patch W V i j p q) (hc : Cycle W V j i p q x y t) :
    Draft W V (names i j p q x y t) :=
  hh.failure hc.1 hc.2.1 hc.2.2.1
    (fun _ hx hy ht hg => hg.second _ hx _ hy _ ht hc.2.2.2)

omit [DecidableEq K] in
theorem Patch.missing (hh : Patch W V i j p q) (hc : Missing W V i j p q x y) :
    Draft W V (names i j p q x y x) :=
  hh.failure hc.2.1 hc.2.2.1 hc.2.1
    (fun _ hx hy _ hg => hc.2.2.2 (hg.pairs _ hx _ hy hc.1))

omit [DecidableEq K] in
theorem Patch.spec (hh : Patch W V i j p q) (hc : ¬Spec W i j p q) :
    Draft W V (names i j p q i j p) :=
  hh.failure hh.red.1 hh.red.2.1 hh.blue.1 (fun _ _ _ _ hg => hc hg.spec)

theorem at_left (ha : At g a X i) (x y t : Fin m) :
    At g ((Code.fst : Code (TripleSource D m) _).seq a) (X,true,x,y,t) i := by
  have ht := Peek.fst (A := D) (B := BoolMM.Result m) g X (true,x,y,t)
  exact ⟨(Code.seq_meets ht ha.run).weaken (by simp) (by simp),ha.low⟩

def cycled (a c e f : SiteAddr D m) : Code (TripleSource D m) (Receipt m) :=
  report true true (.seq .fst a) (.seq .fst c) (.seq .fst e) (.seq .fst f) a1 a2 a3

theorem cycled_ok (ha : At g a X i) (hc : At g c X j) (he : At g e X p) (hf : At g f X q)
    (hd : Draft W (leaves k) (names i j p q x y t)) (A : Mid m K) :
    Yields g (cycled a c e f) (X,true,x,y,t) (Verdict A k W) 128 0 :=
  ⟨_,report_ok true true (at_left ha x y t) (at_left hc x y t) (at_left he x y t)
    (at_left hf x y t) (at1 g X x y t) (at2 g X x y t) (at3 g X x y t),hd⟩

end Rank2.Internal.Star.Panel
