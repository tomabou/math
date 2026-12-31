import Rank2.Forest.Paid
import Rank2.Forest.Interrupt
import Rank2.Forest.Similarity

/-!
# Unchanged candidates across a movement and a reprobe
The normalized output projector is preserved exactly, including the
choice of its support coordinate. All other contributions to the
change of Q are spanned by the explicitly charged rows.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge Space
open scoped Classical

variable {m p : ℕ} {K I : Type} [Field K] {Y Z : Memory m p}
    {C D : Mid m K} {b d : Right m K} {R W : EntryTable m p K}
    {S : Finset Y.nodes} {f : Y.nodes → Z.nodes}
    {v x : Probe p K}

structure Bond (f : Y.nodes → Z.nodes) (S : Finset Y.nodes)
    (C D : Mid m K) (b d : Right m K) : Prop where
  carry : Carries Y.forest Z.forest f
  tree : ∀ i, ∀ he : Y.forest.set i = Z.forest.set (f i),
    Z.forest.tree (f i) = he ▸ Y.forest.tree i
  prev : ∀ i, Y.forest.set i = Z.forest.set (f i) → Z.forest.selected (f i) = true →
    Y.forest.selected i = true
  similar : ∀ i, i ∉ touched f S → Y.forest.selected i = true →
    Similar (Y.forest.tree i) C D b d

namespace Draft
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}

theorem Screened.bond (hz : P.Screened D W x z) (hp : P.Accurate D W x)
    (ha : P.Pins a (W*x)) (hy : Y.Compatible D W v)
    (hs : ∀ i, Y.forest.selected i = true → i ∉ S →
      Similar (Y.forest.tree i) C D (R*v) (W*v)) :
    Bond (Z := contract z a) P.home S C D (R*v) (W*x) := by
  refine ⟨carries z a,fun i he => (congrFun P.tree_eq (P.home i)).trans (P.legal.same_tree he),
    fun i he h => (P.marked.keep P.legal (ok z) i he h).1,?_⟩
  intro i hi ho
  obtain ⟨hn,he,hf⟩ := unmarked hi
  have ht := (hz.prepared hp ha).valid.line ⟨P.home i,hf ho⟩
  change OnLine ((contract z a).forest.set (P.home i)) (W*x) (actual W) at ht
  rw [← he] at ht
  exact (hs i ho hn).reprobe (fun j hj => hy.live _ (Y.cover.inside i _ hj)) ht

end Draft

namespace Bond

theorem same (h : Bond f S C D b d) (hy : Y.Canonical b) (hz : Z.Canonical d)
    (hd : Live Z.forest.active d)
    (i : Y.forest.Chosen) (hi : i.val ∉ touched f S)
    (he : Z.forest.selected (f i) = true) :
    Atlas.Same Y.forest Z.forest C D b d i ⟨f i,he⟩ := by
  have hm := (unmarked hi).2.1
  refine ⟨hm,?_⟩
  change (canonical _ ((Y.forest.tree i).predicted C b) b
    (Y.forest.outPivot i) (Y.forest.inPivot i)).output =
    (canonical _ ((Z.forest.tree (f i)).predicted D d) d
      (Z.forest.outPivot (f i)) (Z.forest.inPivot (f i))).output
  rw [(hy i).1,(hy i).2,(hz (f i)).1,(hz (f i)).2,h.tree _ hm]
  have transport {A B : Support m} (T : Tree A) (e : A = B) :
      let T' : Tree B := e ▸ T
      (canonical B (T'.predicted D d) d (T'.outputPos d) (T'.inputPos d)).output =
        (canonical A (T.predicted D d) d (T.outputPos d) (T.inputPos d)).output := by
    subst B; rfl
  rw [transport _ hm]
  exact (h.similar i hi i.property).output
    (fun j hj => hd _ (h.carry.monotone _ (Y.cover.inside i j hj)))

theorem delta [Fintype I] {U : Matrix I (Line m) K} (h : Bond f S C D b d)
    (hy : Y.Canonical b) (hz : Z.Canonical d)
    (ha : Y.forest.Valid C b R) (hb : Z.forest.Valid D d W)
    (hs : ∀ i, Y.forest.active i = false → Z.forest.active i = true →
      ∀ j, Spans U (covSpike (i,j) 1))
    (ho : ∀ i : Y.forest.Chosen, i.val ∈ touched f S →
      Spans U ((Y.forest.tree i).predicted C b))
    (hn : ∀ i : Z.forest.Chosen, i.val ∈ novel f S →
      Spans U ((Z.forest.tree i).predicted D d)) :
    Spans U (Z.forest.Q D d - Y.forest.Q C b) := by
  refine ha.projected_delta hb h.carry.monotone hs ?_ ?_
  · intro i hi
    apply ho
    by_contra hm
    have he := (unmarked hm).2.2 i.property
    exact hi ⟨⟨f i,he⟩,h.same hy hz hb.live i hm he⟩
  · rintro ⟨i,hi⟩ hh
    apply hn
    by_contra hm
    obtain ⟨j,rfl,hj⟩ := old_or_novel (j := i) hm
    have he := h.prev j (unmarked hj).2.1 hi
    exact hh ⟨⟨j,he⟩,h.same hy hz hb.live ⟨j,he⟩ hj hi⟩

end Bond
end Rank2.Forest
