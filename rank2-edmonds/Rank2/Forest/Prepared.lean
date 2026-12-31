import Rank2.Forest.SealLead
import Rank2.Forest.TotalTest
import Rank2.Forest.RoadBuild
import Rank2.Forest.Presentation
import Rank2.Forest.Projected

/-! An oriented forest at the start of a pass. An external stamp is
used only if its directed pair did not permit a merge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Code Run

variable {m p w h : ℕ} {K : Type} [Field K] {B D : Support m}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K} {b : Right m K}
    {T : Tree B} {Y : Memory m p} {s : Stamp D B (Fin p)}

namespace Stamp

def OneWay (C : Mid m K) (b : Right m K) : Stamp D B (Fin p) → Prop
  | .outer i j _ _ _ _ _ _ => orient C b i j = 0 ∨ orient C b j i = 0
  | _ => True

def Guides (T : Tree B) (C : Mid m K) (b : Right m K) (R : EntryTable m p K)
    (s : Stamp D B (Fin p)) : Option (Guide m (Fin p)) → Prop
  | none => s = .free
  | some t => s ≠ .free ∧ Directs D T C b R t

variable {A : Wire} [DecidableEq K] {g : Gauge K} {x : A K} {z : Sample A m (Fin p)}

def lead (T : Tree B) (z : Sample A m (Fin p)) :
    Stamp D B (Fin p) → Select A (Option (Guide m (Fin p)))
  | .free => .label none
  | .outer i j c d _ _ _ _ => .label (some ⟨i,j,three c d⟩)
  | .inner e => (Seal.choose T z e).attempt

theorem lead_ok (hd : Inside B D) (hl : Live D b) (ho : T.Oriented C b)
    (hv : Valid C R s) (he : OneWay C b s)
    (hz : z.Ready g x (T.predicted C b) C R w h) :
    Selects g (lead T z s) x (Guides T C b R s) (Seal.scanW (count B) w)
      (Sample.peak h) := by
  cases s with
  | free => exact Selects.label rfl
  | outer i j c d mode hi hj hn =>
    have hn' : i ≠ j := fun h => by subst j; rw [hi] at hn; contradiction
    refine Selects.label ⟨by simp,direct_outer hd hl ho hi hj hn' ?_ he⟩
    cases mode
    · rw [Valid,outward_a] at hv
      exact Or.inl ⟨false,true,hv⟩
    · rw [Valid,outward_b] at hv
      exact Or.inr ⟨false,true,hv⟩
  | inner e =>
    have hh := Seal.chosen (P := core C R) (ρ := id) (s := e)
      hd hl ho (fun _ => rfl) hv hz
    refine hh.attempt.change ?_
    rintro _ ⟨G,rfl,hu⟩
    exact ⟨by simp,hu⟩

end Stamp

namespace Memory

structure Prepared (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) :
    Prop where
  kept : Y.Compatible C R v
  valid : Y.forest.Valid C (R*v) R
  oneWay : ∀ i, (Y.stamp i).OneWay C (R*v)
  screen : ∀ i : Y.forest.Chosen, Screen (Y.forest.set i) C (R*v) R
  blocked : ∀ i, Y.forest.blocked i = false

abbrev Advice (Y : Memory m p) := (Y.nodes → Option (Guide m (Fin p))) × Road.ListUp m

def Taught (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) (d : Y.Advice) :=
  (∀ i, (Y.stamp i).Guides (Y.forest.tree i) C (R*v) R (d.1 i)) ∧
  d.2 = Road.result Y.cover.parent

variable {A : Wire} [DecidableEq K] {g : Gauge K} {x : A K}
    {y : Code A (Forecast.Rows m)} {u : Probe p K}
    {q : Reader A (Key m (Channel p) Unit)}

def predictor (y : Code A (Forecast.Rows m)) (B : Support m) :
    Bank A Unit (Line m) :=
  fun _ i => if B i.1 then .atIdx (.atIdx y i.1) i.2 else .lit false

theorem predicted (hy : Cost g y x (PredictionCode.measured Y.cover.parent C b (levels m)) 0 h)
    (hh : 2 ≤ h) (t : Y.nodes) :
    Delivers g (predictor y (Y.forest.set t)) x ((Y.forest.tree t).predicted C b) 4 h := by
  rintro ⟨⟩ i
  unfold predictor
  split
  · next hi => exact Forecast.on_tree hy t hi
  · next hi =>
    rw [Tree.predicted]
    simp only [Matrix.of_apply,hi,↓reduceIte]
    exact (Gives.zero g x).weaken (by decide) hh

def sample (q : Reader A (Key m (Channel p) Unit)) (y : Code A (Forecast.Rows m))
    (B : Support m) : Sample A m (Fin p) :=
  ⟨predictor y B,fun i j => q (.core i j),fun i f => q (.terminal i (.inl f))⟩

def guides (Y : Memory m p) (q : Reader A (Key m (Channel p) Unit))
    (y : Code A (Forecast.Rows m)) : Select A (Y.nodes → Option (Guide m (Fin p))) :=
  Flow.collect fun i => (Y.stamp i).lead (Y.forest.tree i) (sample q y (Y.forest.set i))

theorem guided (hp : Y.Prepared C R v)
    (hq : Supplies g q x (Board.place C R v u).read w h)
    (hy : Cost g y x (PredictionCode.measured Y.cover.parent C (R*v) (levels m)) 0 h)
    (hw : 4 ≤ w) (hh : 2 ≤ h) :
    Selects g (Y.guides q y) x
      (fun e => ∀ i, (Y.stamp i).Guides (Y.forest.tree i) C (R*v) R (e i))
      (Seal.scanW m w) (Sample.peak h) := by
  refine (Selects.collect (v := fun i => Seal.scanW (count (Y.forest.set i)) w)
    (U := fun i => (Y.stamp i).Guides (Y.forest.tree i) C (R*v) R)
    ?_).weaken ?_ le_rfl
  · intro i
    exact Stamp.lead_ok (Y.cover.inside i) hp.kept.live (hp.kept.edges i)
      (hp.kept.kept i) (hp.oneWay i)
      ⟨(predicted hy hh i).weaken hw le_rfl,fun _ _ => hq _,fun _ _ => hq _⟩
  · unfold Seal.scanW
    rw [←Finset.sum_mul,←Finset.mul_sum]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (total_count_le _ Y.cover.apart))

def teach (Y : Memory m p) (q : Reader A (Key m (Channel p) Unit))
    (y : Code A (Forecast.Rows m)) : Select A Y.Advice :=
  (Road.compile Y.cover.parent).bind fun t =>
    (Y.guides q y).bind fun e => .label (e,t)

theorem taught (hp : Y.Prepared C R v)
    (hq : Supplies g q x (Board.place C R v u).read w h)
    (hy : Cost g y x (PredictionCode.measured Y.cover.parent C (R*v) (levels m)) 0 h)
    (hw : 4 ≤ w) (hh : 2 ≤ h) :
    Selects g (Y.teach q y) x (Y.Taught C R v) (Road.price m + Seal.scanW m w)
      (Sample.peak h) := by
  refine ((Road.compile_ok g x Y.cover.parent).bind (v:=Seal.scanW m w)
    (b:=Sample.peak h) ?_).weaken le_rfl (max_le (Nat.zero_le _) le_rfl)
  intro t ht
  exact (guided hp hq hy hw hh).map fun _ hu => ⟨hu,ht⟩

end Memory
end Rank2.Forest
