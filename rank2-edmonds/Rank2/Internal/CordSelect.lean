import Rank2.Internal.CordStep

/-! Reselect the moving sites when live and keep their old respective
representatives otherwise. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live)
open Transfer Pencil Bundle
variable {m n : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {W : Cells m K} {f : Fin m → Fin m} {σ τ : Fin n → Fin m}
    {p : Fin m → Fin m} {d : Bool}
    {i j : Fin n} {x y z r u t v k l : Fin m}

def prefer (W : Cells m K) (f : Fin m → Fin m) (v : Fin m) :=
  open scoped Classical in if Live (Edge W) f v then v else f v

theorem class_prefer (W : Cells m K) (q : Bag.Partition (Edge W) f) (v : Fin m) :
    f (prefer W f v) = f v := by
  unfold prefer; split
  · rfl
  exact q.stable _

theorem prefer_live (W : Cells m K) (q : Bag.Partition (Edge W) f) (v : Fin m) :
    Live (Edge W) f (prefer W f v) := by
  unfold prefer; split
  · assumption
  exact q.live _

def choose (W : Cells m K) (f : Fin m → Fin m) (σ : Fin n → Fin m) (k l : Fin m) :=
  replace f (replace f σ (prefer W f k)) (prefer W f l)

theorem safe_covered {S : Set (Fin m)} (q : Bag.Partition (Edge W) f)
    (hw : Rank2.Prime.Standard (clean W))
    (hp : Pivots W f p) (h : Bag.Rep (Edge W) f τ) (he : ∃ i, τ i = prefer W f v)
    (hs : Safe W f p v) (ht : ∀ i ∈ S, Check W f p i v) :
    Covered (clean W) τ v S := by
  obtain ⟨r,hr⟩ := he
  refine ⟨r,?_⟩
  unfold prefer at hr
  split at hr
  · exact .inl hr.symm
  next hd =>
    right
    rw [hr]
    have hz : H (clean W) v (p (f v)) = 0 := by
      apply hw.noEdge
      by_contra e
      have hg : Edge W (p (f v)) v := (Plain.clean_edge _ _ _).mp e
      have hx : f (p (f v)) ≠ f v := by
        rw [(hp _).1]
        intro g
        exact ((Plain.clean_edge _ _ _).mpr (hp.edge q v)) (by rw [g]; exact hw.diag _)
      exact hd ⟨_,hx,(Plain.clean_edge _ _ _).mp
        (hw.back ((Plain.clean_edge _ _ _).mpr hg))⟩
    refine cord hw hz ?_
    intro i hi
    apply cleaned
    rcases hi with ⟨j,hj,rfl⟩|hi
    · apply hs _ (h.ready j)
      intro e
      exact hj (h.inj (by simp only [Function.comp_apply,e,hr,q.stable]))
    exact ht _ hi

structure Path (W : Cells m K) (τ : Fin n → Fin m) (k l : Fin m) : Prop where
  injective : Function.Injective τ
  once : Covered (clean W) τ l ∅
  twice : Covered (clean W) τ k {l}
  prime : Naji.Prime (Edge (view W τ))

theorem Break.path (hb : Break W f p u t k l) (h : Frame W f σ)
    (hw : Rank2.Prime.Standard (clean W))
    (hp : Pivots W f p) : Path W (choose W f σ k l) k l := by
  obtain ⟨r,hs⟩ := graph_of_replacement h.part h.graph h.rep (prefer_live _ h.part k)
  obtain ⟨q,he⟩ := graph_of_replacement h.part h.graph r (prefer_live _ h.part l)
  have el : ∃ i, choose W f σ k l i = prefer W f l := ⟨_,self (r.value _)⟩
  have ek : ∃ i, choose W f σ k l i = prefer W f k := by
    refine ⟨h.rep.at (prefer W f k),?_⟩
    unfold choose
    rw [away,self (h.rep.value _)]
    rw [self (h.rep.value _),class_prefer _ h.part,class_prefer _ h.part,hb.right]
    exact hb.left
  exact ⟨q.injective,
    safe_covered h.part hw hp q el hb.safeL (by simp),
    safe_covered h.part hw hp q ek hb.safeK (by simpa using hb.lk),
    by rw [choose,he,hs]; exact h.prime⟩

theorem Break.rigid (hb : Break W f p u t k l) (h : Frame W f σ)
    (hs : Four W f σ (prefer W f k) (prefer W f l)) :
    Rigid (clean (view W (choose W f σ k l))) := by
  have _ := hb.left
  exact hs.dot h (prefer_live _ h.part k) (prefer_live _ h.part l)

end Rank2.Internal.Sack
