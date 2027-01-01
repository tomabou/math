import FastLDMI.Platter.Labels

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K}
    [DecidableEq K]

def seed (v : Axis V) (m : V → V) (A : Matrix V V K) (z : V → Spoke.Cell V K) := do
  let i ← tab v ref
  let q ← Spoke.access v i m z Spoke.Cell.price
  let h ← Spoke.access v i m z Spoke.Cell.height
  let w ← Spoke.project v z Spoke.Cell.support
  let B ← fill v v (entry v m A q)
  let _ ← ref h
  let _ ← ref w
  ref (State.mk B h w)

theorem seed_time (v : Axis V) (m : V → V) (A : Matrix V V K) (z : V → Spoke.Cell V K) :
    (seed v m A z).time ≤ 100*(v.len+1)^2 := by
  let i := (tab v ref).val
  let q := Spoke.access v i m z Spoke.Cell.price
  have a := tab_le v (p:=ref) (n:=1) fun _ => le_rfl
  have b : q.time ≤ _ := Spoke.access_le .. 
  have c := Spoke.access_le v i m z Spoke.Cell.height
  have t := (Spoke.project_ok v z Spoke.Cell.support).2
  have p := fill_time v v fun j k => (entry_ok v m A q.val j k).2
  unfold seed
  simp only [bind_time,ref_time]
  nlinarith only [a,b,c,t,p,Nat.zero_le (v.len^2),Nat.zero_le v.len]

def physical (P : Input V K) (Y : Badge.Info V K) := Tape.table Y.physical P.mat

theorem seed_ok (s : Scene d M γ f t c g w P X L Y₀ z) (H : Finset V) :
    (seed d.axis X.m (physical P Y₀) z).Ensures (Kept P X L Y₀ γ H ∅)
      (100*(d.axis.len+1)^2) := by
  have a (i) : X.m i ∈ sons univ X.m := mem_sons.mpr ⟨mem_univ _,s.forest.fixed _ trivial⟩
  have l (i) : i ∈ part univ X.m (X.m i) := mem_part.mpr ⟨mem_univ _,rfl⟩
  have u : (Spoke.access d.axis id X.m z Spoke.Cell.price).val = Y₀.price :=
    funext fun i => (s.range _ (a i)).price _ (l i)
  have p : (Spoke.access d.axis id X.m z Spoke.Cell.height).val = Y₀.height :=
    funext fun i => (s.range _ (a i)).height _ (l i)
  refine ⟨⟨Y₀,initial s.ready,tall s.ready H,fun i h => (notMem_empty _ h).elim,
    fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,?_,p,fun _ h => (s.range _ h).support⟩,seed_time ..⟩
  have t : board X.toBed Y₀ = tight Y₀.price (Badge.masked X.m (physical P Y₀)) :=
    s.ready.contact s.forest.toSurface (Span.all V)
  rw [t]
  change (fill d.axis d.axis (entry d.axis X.m (physical P Y₀)
    (Spoke.access d.axis id X.m z Spoke.Cell.price).val)).val = _
  rw [u]
  ext i j
  exact (entry_ok ..).1

end
end FastLDMI.Platter
