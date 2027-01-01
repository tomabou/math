import FastLDMI.Blocking.Pipe.Tree.CloseCost

/-! The closing call handles the empty goal or empty ordinary stack. It returns exactly a terminal response, with no continuation left. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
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
    {pay₀ : (packet y s f).Log (current (packet y s f))}

theorem LastRule.mono (h : LastRule axis θ K G L) (e : n ≤ G) : LastRule axis θ K n L :=
  fun _ x _ _ m => h _ x _ _ (m.trans e)

theorem close_response (h : Habitat g A B k p d.globalRank z₀ S ll b)
    (e : G = 0 ∨ ll = [])
    (f : Arms.Finish.Selected (screenMatrix θ z₀ S).value S G T n)
    (w : ∀ U ⊆ S, Reg (screenMatrix θ z₀ S).value U ↔ Reg A U) :
    Response g A S (zones ll) G T ∅ n := by
  rcases e with rfl|rfl
  · have v := f.cap
    obtain rfl := Nat.eq_zero_of_le_zero v
    obtain rfl := card_eq_zero.mp f.size
    exact Response.empty h.clean S
  refine ⟨f.subset,empty_subset _,Whole.empty _,?_,f.size,f.cap,?_⟩
  · rw [union_empty];exact (w _ f.subset).mp f.regular
  intro F u W t i _ _ r z
  obtain rfl := subset_empty.mp t
  rw [union_empty] at r
  exact ⟨z.elim (fun a => f.maximal a _ u i ((w _ u).mpr r)) id,rfl⟩

theorem Present.final (a : Budget d x θ C) (r : LastRule axis θ K G L)
    (h : Present g A k p a.rates.shape y c₀)
    (e : G = 0 ∨ y.stack.path = []) :
    let t := finalPart axis θ y G
    (∃ n, Response g A y.terms (zones y.stack.path) G t.value ∅ n) ∧
      t.cost + 200 ≤ L + finalRate d.capacity C := by
  have v := h.habitat
  obtain ⟨s,w⟩ := screen_valid a.permit v.array v.rank v.physical v.clean.alt
  obtain ⟨⟨n,m⟩,u⟩ := r _ s y.terms _ le_rfl
  have l := last_cost (Z:=y.terms) a.permit v.array.room v.rank
  refine ⟨⟨n,close_response v e m w⟩,?_⟩
  simp only [finalPart]
  scalar_charges

end
end FastLDMI.Blocking.Tree
