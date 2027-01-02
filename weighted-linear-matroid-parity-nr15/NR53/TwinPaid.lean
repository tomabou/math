import NR53.TwinData
import UMP.WallTwinStep
import NR53.TwinExpand

/-! Equality of the numerical batch result to all retained physical records, including both input columns for later reconstruction. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

section
open Beta TreeBasis
namespace Stage
variable (s : Stage F)

def raw := (s.x,edges s.g.c s.upper)
def price : ℝ := (s.upper.length:ℝ) + s.g.cols.length + nnz s.g.cols s.g.D +
  1 + s.g.rows.length + nnz s.g.rows s.g.S + s.g.extra.length

theorem result : s.batch.result = book s.g.c s.g.q s.out.traces := by
  have a : s.batch.g.emitted.2 = Reel.image emptyQuad (code s.g.c s.g.q)
      (s.out.active.map (fun e => ⟨e.x,e.y,e.i.val,e.j.val⟩)) := by
    rw [remap]; rfl
  let f := fun p : s.g.Q × ℕ × Option (TreeTransfer.Answer s.g.C (ActiveRows s.g.b id)) =>
    p.2.2.map (fun z => (⟨z.x,z.y,p.1,z.row.val⟩ : Edge s.g.C s.g.Q))
  have b : s.batch.hits s.batch.rows =
      Reel.image emptyQuad (code s.g.c s.g.q) (s.out.inactive.filterMap f) := by
    have u (l : List (Edge s.g.C s.g.Q)) : Reel.image emptyQuad (code s.g.c s.g.q) l =
        Reel.image emptyQuad id (l.map (code s.g.c s.g.q)) := by rw [remap];rfl
    rw [u]
    simp only [out,transfer,List.filterMap_map,List.map_filterMap]
    simp only [f,Function.comp_apply,Option.map_map]
    rfl
  rw [Batch.result,a,b,concat_eq]
  rfl

omit [DecidableEq F] in
theorem sufficient : s.batch.cost + s.g.extra.length ≤ s.price := by
  have b : s.plot.forest.length ≤ s.g.cols.length :=
    size_of_nodup s.g.cover s.plot.selected.2
  change (s.plot.forest.length:ℝ) + nnz s.g.cols s.g.D + 1 +
    ((s.g.rows.length+nnz s.g.rows s.g.S:ℕ):ℝ) + s.g.extra.length ≤ _
  unfold price
  push_cast
  linarith [Nat.cast_le (α := ℝ) |>.mpr b,Nat.cast_nonneg (α := ℝ) s.upper.length]

omit [DecidableEq F] in
theorem below : s.plot.cost ≤ s.price := by
  change (s.upper.length:ℝ) + 1 ≤ _
  unfold price
  have h : 0 ≤ (s.g.cols.length:ℝ) + nnz s.g.cols s.g.D +
      s.g.rows.length + nnz s.g.rows s.g.S + s.g.extra.length := by positivity
  linarith

end Stage
end

/-! Reinstating duplicate rows costs linear time in the number of retained witnesses and additional physical rows. -/
namespace Clones

abbrev Source := Register × Mem ℕ × Data ℕ

def pull (z : Source × ℕ) := z.1.1 (z.1.2.1 z.2)
def copy (z : Source × ℕ) : Quad := ((pull z).2.1,z.2,(pull z).2.2.2)

theorem paid_rest : Paid F source (fun i => book i.c i.p i.rest) cost := by
  let z := Fixed.var (F := F) (X := Source × ℕ)
  have q : Fixed F pull := z.fst.fst.get (z.fst.snd.fst.get z.snd)
  have c : Fixed F copy := q.snd.fst.pair (z.snd.pair q.snd.snd.snd)
  apply Reel.filterMap (l := extra) (d := fun _ => 0) (f := p) (y := emptyQuad)
    (e' := fun i => code i.c i.p) (m := spoke)
    low (by intro i;unfold cost;linarith [Nat.cast_nonneg (α := ℝ) i.l.length])
    Paid.input.snd.snd fixed_emptyQuad q.fst c
  intro i a _
  simp only [spoke,copy,pull,source,entryAt]
  cases Twins.register i.active (oriented i.l) (i.g.key a) <;> rfl

theorem paid : Paid F raw result cost := by
  have t : Paid F raw source cost := by
    apply Paid.pair _ Paid.input.snd
    apply Paid.input.fst.seq
    exact (Roster.paid.pull r).mono (by intro i; simp [Roster.cost,r,cost])
  have i : Paid F raw (fun i => book i.c i.p i.first) cost :=
    Paid.input.fst.snd.congr (fun i => i.eq.symm)
  apply ((i.pair (t.seq paid_rest)).seq (paid_concat _ _ low
    (by intro j; simp only [book,length,first,List.length_map,cost]
        linarith [Nat.cast_nonneg (α := ℝ) j.extra.length]))).congr
  intro i
  exact concat_eq

end Clones

/-! Combining the traversal, shared incidence table and physical duplication in one uniform transfer program. -/
section
open Beta TreeBasis
namespace Stage
variable (s : Stage F)

def clones : Clones :=
  ⟨s.g.C,s.g.P,s.g.Q,s.g.groups,s.g.c,s.g.p,s.g.ip,s.g.active,s.x.2.1.1,
    s.h.marks,s.x.2.1.2,s.h.key,s.out.traces,s.g.extra⟩
def witnesses := (Twins.run s.g.groups s.g.active s.g.extra s.g.M s.g.b s.g.D
  s.plot.forest s.g.S s.g.rows).2

theorem length : s.out.traces.length + 1 ≤ s.g.cols.length + nnz s.g.cols s.g.D +
    1 + s.g.rows.length := by
  have n : s.plot.forest.length ≤ s.g.cols.length :=
    size_of_nodup s.g.cover s.plot.selected.2
  have b := build_length (Beta.restrict (s.g.M ∘ s.g.groups.rep) id s.g.b) s.g.D s.plot.forest
  have h := sum_support s.g.D s.g.cover
    (build (Beta.restrict (s.g.M ∘ s.g.groups.rep) id s.g.b) s.g.D s.plot.forest).1
  rw [Output.traces,List.length_append,List.length_map]
  have m : s.out.active.length ≤ s.g.cols.length + nnz s.g.cols s.g.D :=
    b.trans (Nat.add_le_add n h)
  have e : s.out.inactive.length = s.g.rows.length := List.length_map _
  have c := List.length_filterMap_le (l := s.out.inactive)
    (f := fun p => p.2.2.map (fun z => (⟨z.x,z.y,p.1,z.row.val⟩ : Edge s.g.C s.g.Q)))
  refine (Nat.add_le_add_right (Nat.add_le_add m (c.trans e.le)) 1).trans ?_
  omega

theorem clone_bound : s.clones.cost ≤ s.price := by
  have e := s.length
  change (s.out.traces.length:ℝ)+s.g.extra.length+1 ≤ _
  unfold price
  exact_mod_cast (by omega : s.out.traces.length+s.g.extra.length+1 ≤ s.upper.length +
    s.g.cols.length + nnz s.g.cols s.g.D + 1 + s.g.rows.length + nnz s.g.rows s.g.S + s.g.extra.length)

theorem batch_input : Paid F raw (fun i => i.batch.raw) (price (F := F)) := by
  have a : Paid F raw (fun i : Stage F => i.plot.raw) price :=
    Paid.input.fst.fst.snd.snd.pair Paid.input.snd
  have t := a.seq ((Plot.paid.pull plot).mono below)
  apply ((Paid.input.fst.fst.fst.pair t).pair
    (Paid.input.fst.fst.fst.fst.pair (Paid.input.fst.fst.snd.fst.pair
      Paid.input.fst.snd.snd.fst))).congr
  intro i
  simp only [raw,i.h.rows]
  rfl

theorem paid : Paid F raw (fun i => book i.g.c i.g.p i.witnesses) (price (F := F)) := by
  have u := (batch_input (F := F)).seq ((Batch.paid.pull batch).mono
    (fun i => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans i.sufficient))
  have t := u.congr result
  have b : Paid F raw (fun i : Stage F => i.clones.raw) price := by
    apply ((Paid.input.fst.snd.fst.fst.pair t).pair
      (Paid.input.fst.snd.fst.snd.pair Paid.input.fst.snd.snd.snd)).congr
    intro i
    simp only [raw,i.h.extra]
    rfl
  exact b.seq ((Clones.paid.pull clones).mono clone_bound)

end Stage
end

end NR53.Transfer
