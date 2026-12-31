import Rank2.OnlineCache.Stamps

/-! A mask is turned into an actual finite enumeration by one pass.
The scan of the complete finite range is permitted here since its
cardinality is at most the width of the ambient tables. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Numbered

variable [Numbered J] [Address I] [Listing I] [Fintype I]

def dual (f g : I → J) : Run (Bits J) :=
  let l := Listing.make (I:=I) ()
  let v := trace f g l.val (Vector.replicate (size J) false)
  .step v.val (l.work + 16*size J + v.work +32)

def Maps (f g : I → J) (e : Finset J) :=
  ∀ j, j ∈ e ↔ ∃ i, (j=f i ∨ j=g i)

omit [Numbered J] [Address I] [Listing I] [Fintype I] in
theorem Maps.term [Fintype I] [DecidableEq J] (f : I → J) :
    Maps f f (Cup.cols f) := by
  intro j
  simp [Cup.cols,eq_comm]

omit [Address I] [Listing I] in
theorem Maps.main (z : Queue.Layout Y) (f : I → Line m) :
    Maps f (OnlineBristle.representative z.physical ∘ f) (Cup.main Y f) := by
  intro j
  simp only [Cup.main,Cache.needs,Cup.cols,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and,Function.comp_apply,OnlineBristle.representative_eq z.valid]
  constructor
  · rintro (⟨i,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact ⟨_,Or.inl rfl⟩
    exact ⟨_,Or.inr rfl⟩
  rintro ⟨i,rfl|rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  exact Or.inr ⟨_,⟨_,rfl⟩,rfl⟩

omit [Fintype I] in
theorem dual_bits {f g : I → J} {e : Finset J} (hm : Maps f g e) (j : J) :
    (dual f g).val.read j = true ↔ j ∈ e := by
  simp only [dual,Run.step,(trace_ok _ _ _ _).2.2,Listing.all,true_and,hm j]
  simp [Bits.read]

def freshSet [Address J] [Listing J] (p : J → Bool) : Run (Finset J) :=
  let l := Listing.make (I:=J) ()
  .step ⟨l.val.filter p,Listing.sorted.nodup.filter p⟩
    (l.work+32*l.val.length+8)

omit [Numbered J] in
theorem freshSet_mem [Address J] [Listing J] (p : J → Bool) (j : J) :
    j ∈ (freshSet p).val ↔ p j = true := by
  change j ∈ (Listing.make (I:=J) ()).val.filter p ↔ _
  simp [Listing.all]

end Rank2.OnlineCache
