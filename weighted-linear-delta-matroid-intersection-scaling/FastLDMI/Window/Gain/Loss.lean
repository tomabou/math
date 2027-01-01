import FastLDMI.Window.Gain.Growth

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform
noncomputable section
namespace Gain
open Tier.Sectional (Closed Merges)
open Crown
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C F G E J T H U : Finset V} {m σ : V → V}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {L : Polar.Change V K}
  {x y z w : Store V K} {v : Axis V} {n b e d : ℕ}
  {D : Motion.Decision V K} {order : List V} {κ : ℕ}

theorem splits_at (z₀ : Tier.Move P Y x L D u θ)
    (p : h ∈ Motor.opened (Patch.compose P.mate x D u)) :
    let z := Patch.compose P.mate x D u
    ∃ i ∈ family z.m h, ∃ j ∈ family z.m h, scatter z i ≠ scatter z j := by
  obtain ⟨a,y,f,t⟩ := Motor.mem_opened.mp p
  obtain ⟨w,v,s⟩ := Patch.opening z₀ t
  obtain ⟨e,q⟩ := Patch.preserves z₀ (i:=h) (by rw [w];decide)
  have r := z₀.old.stored h trivial
  rw [closed_clan (closed_all x.m) (show All h from trivial)] at r
  obtain ⟨M,o,_⟩ := r.regular v s
  obtain ⟨i,k,m⟩ := o.split
  have b := (show clan _ h _ from Eq.mpr (congrFun q i) k)
  change (Patch.compose P.mate x D u).m i = _ at b
  refine ⟨i,family_mem.mpr (b.trans a),h,family_mem.mpr a,?_⟩
  rw [Tier.Pending.scatter_on t b,Tier.Pending.scatter_on t rfl]
  rw [← a,e]
  exact m

theorem exposed_aux (z₀ : Tier.Move P Y x L D u θ) :
    let z := Patch.compose P.mate x D u
    ∀ E, Closed z.m (· ∈ E) → Motor.opened z ⊆ E →
      Splits E z.m (scatter z) (Motor.opened z) := by
  intro z E c u
  have q := Patch.pending z₀
  have r : Region E z.m (scatter z) :=
    ⟨c,q.fixed,q.fixed_out,fun _ _ v => of_not_not fun n => q.apart n v⟩
  refine ⟨r,fun h m => root.mpr ⟨u m,(Motor.mem_opened.mp m).1⟩,?_⟩
  intro h p
  obtain ⟨i,k,j,l,m⟩ := splits_at z₀ p
  exact r.split_count k l m

theorem loss (z₀ : Tier.Move P Y x L D u θ) :
    let z := Patch.compose P.mate x D u
    Splits (full D)ᶜ z.m (scatter z) (Motor.opened z) := by
  apply exposed_aux z₀ _
  · intro i j e
    simp only [mem_compl,next_full z₀ e]
  intro i p
  obtain ⟨a,y,f,t⟩ := Motor.mem_opened.mp p
  simp [mem_compl,(Patch.opening z₀ t).1]

end Gain

end
end FastLDMI.Gliding
