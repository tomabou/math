import FastLDMI.Blocking.Pipe.Tree.Trade

/-! A solved suffix induces a jointly maximal capped response at the start. -/

namespace FastLDMI.Blocking.Tree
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

variable {s : Sheet N} {items : List (Record N K)}

variable {D' : Finset (Fin N)}

theorem Trade.join (x : Trade g A S R T D' B)
    (y : Response g B (S \ T) (R \ D') ℓ U H n) :
    Response g A S R (ℓ+1) (T ∪ U) (D' ∪ H) (n+1) := by
  refine ⟨union_subset x.terms (y.terminals.trans sdiff_subset),
    union_subset x.inside (y.inside.trans sdiff_subset),x.whole.join y.pairs,
    (x.transport y.terminals y.inside).mp y.reg,?_,Nat.succ_le_succ y.ceiling,?_⟩
  · have a : Disjoint T U := disjoint_right.mpr (fun _ h => (mem_sdiff.mp (y.terminals h)).2)
    rw [card_union_of_disjoint a,x.count,y.count];omega
  intro F h J m e d w r z
  obtain ⟨t,u⟩ := union_subset_iff.mp e
  obtain ⟨a,b⟩ := union_subset_iff.mp d
  have f := sdiff_subset_sdiff h (Subset.refl T)
  have j := sdiff_subset_sdiff m (Subset.refl D')
  have p := union_sdiff_of_subset t
  have q := union_sdiff_of_subset a
  have y₁ : U ⊆ F \ T := fun i h => mem_sdiff.mpr ⟨u h,(mem_sdiff.mp (y.terminals h)).2⟩
  have y₂ : H ⊆ J \ D' := fun i h => mem_sdiff.mpr ⟨b h,(mem_sdiff.mp (y.inside h)).2⟩
  have e₁ : Reg B ((F \ T) ∪ (J \ D')) := (x.transport f j).mpr (by rwa [p,q])
  have o : n < ℓ ∨ F \ T = U := by
    rcases z with l|l
    · exact .inl (Nat.lt_of_succ_lt_succ l)
    exact .inr (l.symm ▸ union_sdiff_cancel_left
      (disjoint_right.mpr (fun _ h => (mem_sdiff.mp (y.terminals h)).2)))
  obtain ⟨i₁,i₂⟩ := y.maximal _ f _ j y₁ y₂ (w.diff x.whole) e₁ o
  exact ⟨by rwa [i₁,eq_comm] at p,by rwa [i₂,eq_comm] at q⟩

end
end FastLDMI.Blocking.Tree
