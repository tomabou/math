import FastLDMI.Blocking.Pipe.Tier.Refill

/-! Local hypotheses for a clipped update. The physical memory need only agree with the true pivot on unconsumed axes. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Latch (Fin N)}
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

structure Region (g : Fin N → Fin N) (A : Sq K N) (S T : Finset (Fin N))
    (s : Latch (Fin N)) (V : Finset (Fin N)) : Prop where
  sound : s.Sound A V
  terms : S ⊆ V
  pairs : T ⊆ V
  original : ∃ A₀ S₀ T₀ peak M, Segmented g (K:=K) A₀ S₀ T₀ s peak M ∧ S ⊆ S₀ ∧ T ⊆ T₀
  detached : ∀ i, s.lock i → s.arm i ∉ S

theorem Region.sub (w : Region g A S T s V) (f : R ⊆ T) : Region g A S R s V := by
  obtain ⟨_,_,_,_,_,a,b,c⟩ := w.original
  exact ⟨w.sound,w.terms,f.trans w.pairs,⟨_,_,_,_,_,a,b,f.trans c⟩,w.detached⟩

theorem Region.term (w : Region g A S T s V) (a : i ∈ S) (b : i ∈ U) : i ∈ s.trim U := by
  obtain ⟨_,_,_,_,_,x,y,_⟩ := w.original
  apply mem_sdiff.mpr
  refine ⟨b,?_⟩
  intro m
  rcases s.mem_paired.mp m with n|⟨j,d,rfl⟩
  · exact Bool.false_ne_true ((x.plain _ (y a)).symm.trans (s.mem_links.mp n).2.1)
  exact w.detached _ (s.mem_links.mp d).2.1 a

theorem Region.live (x : Region g A S (zones (ll++[X])) s V)
    (d : Drawn g A S ll X u v F l₀ r₀ P i j) : occupied ll S P u v i j ⊆ V :=
  fun _ h => union_subset (insert_subset (x.terms d.source₁)
    (singleton_subset_iff.mpr (x.terms d.source₂))) x.pairs (d.cut.domain h)

structure Turn (A : Sq K N) (s : Latch (Fin N)) (V U : Finset (Fin N)) (p q : ℕ)
    (z₀ z₁ : Physical N K) (pkt : Physical.Packet K N) : Prop where
  old : Arrayed z₀ A p q
  array : Arrayed z₁ (Patch.corrected A pkt) p q
  keep : z₁.coeff = z₀.coeff
  size : pkt.size = (s.trim U).card
  valid : Physical.Valid z₀ A pkt.index pkt.update
  alt : Alt (Patch.corrected A pkt)
  step : Partial A V U (Patch.corrected A pkt)

theorem Turn.stored (x : Turn A s V U p q z₀ z₁ pkt) (v : X.Stored z₀) :
    X.Stored z₁ := by intro i h j;rw [x.keep];exact v _ h j

theorem turn (m : s.Sound A V) (n : U ⊆ V) (a : Alt A)
    (t : Flipped A (s.trim U) p q z₀ z₁ pkt) : Turn A s V U p q z₀ z₁ pkt :=
  ⟨t.old,t.array,t.keep,t.size,t.valid,t.alt,m.partialPivot a n t.alt t.pivot⟩

end
end FastLDMI.Blocking.Tree.Tier
