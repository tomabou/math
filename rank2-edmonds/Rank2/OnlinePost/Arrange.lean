import Rank2.OnlinePost.Basics
import Rank2.OnlinePost.Buckets
import Rank2.UniformForest.Proceed
import Rank2.OnlineCache.Project

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

open OnlineCache
variable {I : Type} [Fintype I] {g : I → Fin p}

/-- Increasing pivot columns, supplied explicitly together with their
rows in the old ordering. -/
structure Arrangement (g : I → Fin p) where
  size : ℕ
  count : size = Fintype.card I
  key : I → Fin p
  keyed : key = g
  index : Fin size → I
  indexed : ∀ i, index i = Rebuild.schedule g (Fin.cast count i)

@[macro_inline] def inlet {y : Code A (Cup.Terminal m g)}
    (z : Arrangement g) (u : EC y c a) (hc : a+1 ≤ c) :
    Activation.Inlet g (Cup.lookup g y) c 0 where
  size := z.size
  count := z.count
  columns i := z.key (z.index i)
  spec i := by rw [z.keyed,z.indexed]; rfl
  read i j := by
    unfold Rebuild.arrange
    rw [← z.indexed]
    exact lookup z.key (congrFun z.keyed) u hc i _

namespace Arrange
variable [Numbered I]

def serial (w : I → Fin p) : Fin (Numbered.size I) → Fin p :=
  fun i => w (Numbered.code.symm i)

omit [Fintype I] in
theorem test {w : I → Fin p} (hw : w = g)
    {x : Buckets.Pair (Numbered.size I) p} (h : Buckets.Correct (serial w) x) :
    x.active.count 0 = Numbered.size I ↔ Function.Injective g := by
  rw [h.unique,hw]
  refine ⟨?_,fun hg => hg.comp Numbered.code.symm.injective⟩
  intro h i j hij
  apply Numbered.code.injective
  exact h (by simp [serial,hij])

theorem monotone {w : I → Fin p} (hw : w = g)
    {x : Buckets.Pair (Numbered.size I) p} (h : Buckets.Correct (serial w) x)
    (hx : x.active.count 0 = Numbered.size I) :
    ∀ i : Fin (x.active.count 0),
    Numbered.code.symm (h.position i) =
      Rebuild.schedule g (Fin.cast (hx.trans Numbered.size_card) i) := by
  have hg := (test hw h).mp hx
  let y := fun i => Numbered.code.symm (h.position i)
  let a := hx.trans Numbered.size_card
  let z := fun i => Rebuild.schedule g (Fin.cast a i)
  let S := Finset.univ.image g
  have hs : S.card = x.active.count 0 :=
    (Finset.card_image_of_injective Finset.univ hg).trans
      (Finset.card_univ.trans a.symm)
  have hy : StrictMono (g ∘ y) := by
    rw [show (g ∘ y) = h.active.point 0 from
      funext fun i => by rw [← hw];exact h.value i]
    exact h.active.increasing 0
  have hz : StrictMono (g ∘ z) := fun i j hij => Activation.monotone hg
    (show Fin.cast a i < Fin.cast a j from hij)
  have eq : g ∘ y = g ∘ z :=
    (Finset.orderEmbOfFin_unique hs
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hy).trans
        (Finset.orderEmbOfFin_unique hs
          (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hz).symm
  exact fun i => hg (congrFun eq i)

@[macro_inline] def pack (w : I → Fin p) (hw : w = g)
    {x : Buckets.Pair (Numbered.size I) p} (h : Buckets.Correct (serial w) x)
    (hx : x.active.count 0 = Numbered.size I) : Arrangement g :=
  ⟨x.active.count 0,hx.trans Numbered.size_card,w,hw,
    fun i => Numbered.code.symm (h.position i),monotone hw h hx⟩

@[macro_inline] def choose
    {P : Flow A (Scene.wire (m:=m) (p:=p) d n)} (U : Prop) [Decidable U]
    (u : U → GF P viewScene c b) (v : ¬U → GF P viewScene c b) :
    GF P viewScene c b where
  run h x := if a : U then (u a).run h x else (v a).run h x
  ok := by
    intro K _ _ N h x y hx
    split
    · exact (u ‹U›).ok h hx
    · exact (v ‹¬U›).ok h hx
  same := by
    intro K _ _ h g x
    by_cases a : U
    · rw [dite_eq_left a,dite_eq_left a]
      exact (u a).same h g x
    · rw [dite_eq_right a,dite_eq_right a]
      exact (v a).same h g x

/-- The rejection test and both bucket passes are charged here, once
per selected panel. Sampling a column then uses two directory lookups
and the ordinal decoder. -/
@[macro_inline] def protect
    {P : Flow A (Scene.wire (m:=m) (p:=p) d n)}
    (w : I → Fin p) (hw : w = g) (hp : p ≤ 4*width m)
    (k : Arrangement g → GF P viewScene c b) :
    GF (if Function.Injective g then P else .fail)
      viewScene c (b+4096*(m+1)) := by
  refine GF.charge (.step () 128) (b:=128) ⟨le_rfl,rfl⟩ (t:=b+4096*(m+1)-129) ?_ |>.mono
    le_rfl (by omega)
  refine choose (Numbered.size I ≤ p) (fun h => ?_) (fun h => ?_)
  · have ht := Buckets.bucket_ok (Numbered.size I) p (serial w)
    refine GF.mono (GF.charge _ ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩
      (t:=b+1) ?_) le_rfl (by unfold width at hp;omega)
    refine choose ((Buckets.bucket _ _ (serial w)).val.active.count 0 = Numbered.size I)
      (fun hx => ?_) (fun hx => ?_)
    · rw [ite_eq_left ((test hw ht.val).mp hx)]
      exact (k (pack w hw ht.val hx)).mono le_rfl (by omega)
    · rw [ite_eq_right (mt (test hw ht.val).mpr hx)]
      exact GF.fail.mono le_rfl (by omega)
  · have hg : ¬Function.Injective g := by
      intro hi
      apply h
      rw [Numbered.size_card]
      exact (Fintype.card_le_of_injective _ hi).trans (Fintype.card_fin _).le
    rw [ite_eq_right hg]
    exact GF.fail.mono le_rfl (by omega)

end Arrange
end Rank2.OnlinePost

