import FastLDMI.Audit.RootCounters.Dispatch
import FastLDMI.Global.Concrete.Root

/-! # Counters and fixed-power tests in the installed root search

The revised command can be substituted on every input. The arithmetic
bounds apply on the inputs of `Plate.Verified.one`, using only its
dimension and budget hypotheses. They hold for any stored parent map,
including components skipped by the procedure.
-/

open LDMI LDMI.Check
namespace FastLDMI.RootCounters
open Global Global.Finder Steps.Arithmetic
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3200
set_option maxHeartbeats 380000

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {i m N u : ℕ} {d : Platter.Concrete.Settings V K}

def Subcounts (d : Platter.Concrete.Settings V K) (f : V → V) :=
  ∀ i, let b := (Platter.collect d.axis f i).val.length
       let r := d.menu.steps
       let t := enter (locate r d.N b)
       b = (Slate.number d.axis d.axis.indices f).val i ∧
       b ≤ d.N ∧ Within (r + d.N^r) t.record ∧ t.record.length ≤ 12+15*r ∧
       Same t (Platter.Grid.choose r d.N b)

omit [Field K] [DecidableEq K] in
theorem subcounts (p : 0 < d.N) (h : d.axis.len ≤ d.N) (f : V → V) :
    Subcounts d f := by
  intro i
  have z := (Platter.collect_ok d.axis f i).1
  have a : d.axis.indices.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (d.axis.contains i)
  have e : (Platter.collect d.axis f i).val.length =
      (Slate.number d.axis d.axis.indices f).val i := by
    rw [Slate.number_val _ d.axis.nodup,a,← List.toFinset_card_of_nodup z.1,z.2]
    rfl
  have w : (Platter.collect d.axis f i).val.length ≤ d.N := by
    rw [e,← tally_eq]
    exact (tally_safe _ f h).2 i
  refine ⟨e,w,locate_safe d.menu.pos p w,locate_time ..,?_⟩
  rw [← locate_eq]
  exact post_same _

def procedure (z : Concrete.Hardware) (v : z.Valid) (m i N : ℕ)
    (active : Bool) (s : Tied.Source K) (width : ℕ) : Plate.Process (Term m i) (Fin i) K :=
  Platter.procedure (lookup (z.plan m i N active s) (Tier.Emit.ordinal _) (Tier.Emit.ordinal _) v.functional width)

theorem installed (z : Concrete.Hardware) (v : z.Valid) (m i N : ℕ)
    (active : Bool) (s : Tied.Source K) (width : ℕ) :
    procedure z v m i N active s width = z.root v m i N active s width := by
  rw [procedure,Concrete.Hardware.root,lookup_eq]

/-- Each table index used in either product is chosen by a separate
paid search at the actual row count. No bound on the weights is needed. -/
theorem counters (z : Concrete.Hardware) (active : Bool) (s : Tied.Source K)
    {data : Label m i} (h : Geometry m i N u data)
    (q : Cap) (a : q.goal ≤ data.M^2) (X : Arbor.Store (Point m i) K) :
    let d := z.plan m i N active s
    Checked d q.goal X.m ∧ Subcounts d X.m ∧
      (Platter.Concrete.labels d q.goal X.m).time = 15 + d.axis.len*395 := by
  have y := h.size.large
  have w : (Global.both m i).len ≤ N := by omega
  have p : 0 < N := by omega
  exact ⟨checked p w (a.trans h.size.height) _,subcounts p w _,flags_time ..⟩

end
end FastLDMI.RootCounters
