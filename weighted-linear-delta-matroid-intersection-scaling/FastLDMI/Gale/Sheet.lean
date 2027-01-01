import FastLDMI.Gale.Patch

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
open Dag Scalar Scan Arms.ScanView
variable {D : Scan.Data V K} {T : Scan.State V K} {x : V → K} {d : Axis V}
    {H : Finset V} {l r : List V} {p : V} {P : List (Site V K)}


structure Sheet (V K : Type) where
  count : ℕ
  F : Fin count → Site V K
  rest : Finset V

def Holds (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K) (z : Sheet V K) :=
  View h B s f z.F univ ∧ ∀ v, v ∈ z.rest ↔ v ∈ s ∧ dark z.F univ v

def showAll (d : Axis V) (s : Finset V) (T : Scan.State V K)
    (x : V → K) (l : List V) : Measured (Sheet V K) :=
  let u := compact l
  let a := table l.length fun j => print d T x (u.result j)
  let b := residue d T s
  ⟨⟨l.length,a.result,b.result.toFinset⟩,u.time + a.time + 3*l.length + b.time +
    steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,
      .write,.write]⟩

def sheet (d : Axis V) (s : Finset V) (T : Scan.State V K) (x : V → K) :=
  let l := indices d T
  let m := showAll d s T x l.result
  Measured.mk m.result (l.time + m.time + steps [.read,.jump,.read,.jump,.read,.write])

theorem sheet_correct {a : Proper D} (w : T.Closed a.model)
    (v : View D.hub B s f (site D T) (ScanView.roots T)) (d : Axis V) :
    Holds D.hub B s f (sheet d s T (T.label D)).result ∧
    (sheet d s T (T.label D)).result.count = (ScanView.roots T).card := by
  have z := v.pack d
  have y (i) := (res w d s i).trans (and_congr_right (fun _ =>
    (night d (site D T) (ScanView.roots T) i).symm))
  unfold sheet
  dsimp only
  rw [idx]
  simp only [showAll,Holds,table_result,print_val]
  exact ⟨⟨z,y⟩,length_order _ _⟩

omit [Fintype V] in
theorem showAll_time (d : Axis V) (s : Finset V) (T : Scan.State V K)
    (x : V → K) (l : List V) :
    (showAll d s T x l).time ≤ 100*(d.len+1)*(l.length+1) := by
  have a := table_bound (fun j => print d T x ((compact l).result j))
    (fun _ => print_le _ _ _ _)
  have b := res_time d T s
  simp only [showAll,compact_time,steps,List.length_cons,List.length_nil]
  nlinarith

theorem sheet_time (d : Axis V) (s : Finset V) (T : Scan.State V K) (x : V → K) :
    (sheet d s T x).time ≤ 140*(d.len+1)*((ScanView.roots T).card+1) := by
  have a := showAll_time d s T x (order d (ScanView.roots T))
  rw [length_order] at a
  have b := idx_time d T
  simp only [sheet,idx,steps,List.length_cons,List.length_nil]
  nlinarith


end
end FastLDMI.Gale
