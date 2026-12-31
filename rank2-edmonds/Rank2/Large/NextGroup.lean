import Rank2.Large.Initialize

/-! Row selections and sizes for passage to the next level. The
right-hand dictionary is independent of the level number. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Submodule Bank LevelKernels

variable {d m a b h l s f v n w N k : ℕ} {I J K O B T : Type} [Field K]
  [Fintype I] [Fintype J] [Fintype O] [Fintype B] [Fintype T]
  [DecidableEq B] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {c : Batches m B k}
  {F : Labels B m} {U : B → Finset J} {P Z : Matrix (Line m) (Line m) K}
  {L : Matrix O (Line m) K} {u : LevelKernels d m a s T}
  {y : Shelf B (AddrSet (Line m) I) K m s}
  {tapes : B → Cache.Data J (Line m) K s}

structure RightRoom (c : Batches m B k) (n : ℕ) (p : Zones (Fin m)) (x : Snapshot α K)
    (U : B → Finset J) : Prop where
  right : ∀ j, Seen (U j) (space x.Rᵀ (c.right p α j))
  room : ∀ j, Room n p α (c.block j) (U j)

omit [Fintype I] [Fintype B] [DecidableEq B] [DecidableEq I] in
theorem RightRoom.of_bank (hr : Ready g N b x.Rᵀ ⊥ (c.right p α) U tapes)
    (hp : p.Valid a) (hc : k*a*2 + α.W.card + (α.Y.card + k*a*2) ≤ n) :
    RightRoom c n p x U := by
  have h₁ (j : B) : ∃ P, Chart P (U j) (space x.Rᵀ (c.right p α j)) := by
    obtain ⟨P,hP⟩ := hr j
    exact ⟨P,by simpa using hP.chart⟩
  refine ⟨fun j => (h₁ j).choose_spec.seen,fun j => ?_⟩
  have hh : (covered p (c.block j)).card ≤ k*a*2 := c.card hp j
  have he : (U j).card ≤ (c.right p α j).card := by
    rw [← (h₁ j).choose_spec.dim]
    exact (cols x.Rᵀ).size _
  have hl : (c.right p α j).card ≤ (covered p (c.block j)).card + α.W.card :=
    card_union_le ..
  constructor
  · rw [Fintype.card_coe]; omega
  · unfold expandedRows; omega
  · rw [Fintype.card_coe]; omega

omit [Fintype I] [Fintype J] [Fintype B] [DecidableEq B] [DecidableEq I] [DecidableEq J] in
theorem RightRoom.first (hr : RightRoom c n p x U) (g : Gauge K) (hv : 2 ≤ v) :
    Available c n p x (fun _ => univ) U 0 0 g v :=
  ⟨fun _ => Background.initial x p _ g hv,hr.right,hr.room⟩

omit [Fintype I] [Fintype J] [Fintype B] [DecidableEq B] [DecidableEq I] [DecidableEq J] in
theorem RightRoom.next (hr : RightRoom c n p x U)
    (hy : y.Ready g N v (raw x.C x.L) p (c.registry p α)) :
    Available c n p x y.J U y.chart y.chartᵀ g v := by
  refine ⟨fun j => ?_,hr.right,hr.room⟩
  obtain ⟨D,hD⟩ := hy.chart
  obtain ⟨M,hM⟩ := hy.ready j
  refine ⟨⟨M,?_⟩,⟨D,by rw [hD.ann]; exact hD⟩,
    by rw [hD.ann]; exact hy.divide,by rw [hD.ann]; exact hy.short⟩
  rw [Stored,hD.ann]
  exact hM.chart

omit [Fintype B] [DecidableEq B] in
theorem Capacity.next (hf : Capacity u n w p e x Z L g f h l v)
    (hy : y.Ready g N v (raw x.C x.L) p (c.registry p α)) (hy' : Recorded e y.V)
    (hc : ∀ i, Credit p x.center e.rhs Z L y.V i) :
    Capacity u n w p (e.after y.V) x y.chartᵀ L g f h l v :=
  ⟨hf.snapshot,Layers.Survey.after hf.survey hc hy' hy.chart.choose_spec,hf.right,
    hf.low,hf.two,hf.small,hf.short,hf.chart,hf.height,hf.bound,hf.group,hf.price⟩

omit [Fintype I] [Fintype J] [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq I] [DecidableEq J] in
theorem Available.roomOnly (h : Available c n p x F U P Z g v) :
    RightRoom c n p x U := ⟨h.right,h.room⟩

end Rank2.Large.Site
