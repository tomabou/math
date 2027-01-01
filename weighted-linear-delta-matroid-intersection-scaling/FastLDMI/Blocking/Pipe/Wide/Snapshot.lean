import FastLDMI.Blocking.Pipe.Wide.Located

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} 
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}

namespace Event
variable (cert : Hit axis g A ω x bal k p quota w c τ y c₀ f s t report pay₀ r₁ P i j X items)
  (env : Epoch.Sound α g δ p)
  (st : Located α g δ k p bal A Q y c₀)
include cert env st

omit env in
theorem old_width : f.finish.table.table.pending.length = (δ.trim Q).card :=
  cert.panel.stage.agenda.extend.depth.trans st.memory.count

theorem pack (a : MM.Schur.Good θ.wide) (h : d.globalRank = d.capacity) :
    PacketOf A δ Q (chosenSet y r₁ P i j) p d.globalRank f.finish.table
      (packetize (d:=d) δ θ f.finish.table (chosenSet y r₁ P i j)).value := by
  have u := st.history.region env
  exact packetize_spec a cert.context.array cert.context.clear.alt u.sound
    (used cert u) cert.picked.reg (active cert u) cert.range (old_width cert st) h

theorem new_used : (δ.trim (Q ∪ chosenSet y r₁ P i j)).Nonempty :=
  ⟨_,(st.history.region env).term cert.picked.source₁
    (mem_union_right _ (mem_union_left _ (mem_insert_self _ _)))⟩

variable (v₁ : Turn A δ (univ \ Q) (chosenSet y r₁ P i j) p d.globalRank f.finish.table z₁ pkt)
include v₁

theorem sizes (u : z₁ = f.finish.table.extend pkt.update) :
    f.finish.table.table.pending.length + pkt.size ≤ width α δ (Q ∪ chosenSet y r₁ P i j) ∧
    z₁.table.pending.length ≤ width α δ (Q ∪ chosenSet y r₁ P i j) ∧
    (δ.trim (Q ∪ chosenSet y r₁ P i j)).card ≤ width α δ (Q ∪ chosenSet y r₁ P i j) := by
  have z := block cert (st.history.region env)
  have t := width_pair st.history env z
  rw [← old_width cert st,← v₁.size] at t
  refine ⟨t,?_,width_full env (st.history.commit z)⟩
  rw [u,Physical.extend,Buffer.add]
  simp only [List.length_append,v₁.valid.count]
  omega

end Event

end
end FastLDMI.Blocking.Tree.Tier.Wide
