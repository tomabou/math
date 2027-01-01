import FastLDMI.TS2.Transfer.Joined
import FastLDMI.TS2.Border.Optimum

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Recursive Launch Border
variable {K : Type} [Field K] {m n : ℕ}
    {α g : Recursive.Labels m → K} {D : Finset (Fin m)} {A : PairTable m K}
    {x : Recursive.Result m K} {w : Fin m → ℕ}
    {L : Matrix (Space m) (Space m) K} {y : Store (Space m) K} {c : ℤ}
    {X : Info (Space m) K} {Q : Fin n → Finset (Space m)}
    {Z : Fin n → Finset (Recursive.Labels m)}
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {l : ℕ} {β : MM.Bank}

def axis (m : ℕ) : Axis (Recursive.Labels m) := .sum (Strip.fin m) (Strip.fin m)

def display (a : Axis (Space m)) (h : Space m → Space m) (W : Space m → Finset (Space m))
    (U : Fin n → Finset (Space m ⊕ Space m)) :=
  tab (Strip.fin n) fun i => do
    let t ← read U i
    let D ← combine a h W t
    mask (axis m) fun j => do
      let k ← ref (inr j : Space m)
      bit D k

theorem display_val (a : Axis (Space m)) (h : Space m → Space m) (W : Space m → Finset (Space m))
    (U : Fin n → Finset (Space m ⊕ Space m)) (i : Fin n) :
    (display a h W U).val i = (combine a h W (U i)).val.toRight := by
  ext j
  simp only [display,bind_val,tab_val,Pulse.read,mask_val,Axis.mem_bits,ref_val,
    Pulse.bit,decide_eq_true_eq,mem_toRight]

theorem display_time (a : Axis (Space m)) (h : Space m → Space m) (W : Space m → Finset (Space m))
    (U : Fin n → Finset (Space m ⊕ Space m)) :
    (display a h W U).time ≤ 4 + n*(26 + 55*a.len + 18*m) := by
  unfold display
  refine (tab_le (Strip.fin n) (n:=22+55*a.len+18*m) ?_).trans ?_
  swap
  · rw [Strip.fin_len,show 22+55*a.len+18*m+4 = 26+55*a.len+18*m by omega]
  intro i
  simp only [bind_time,Pulse.read]
  have v := combine_time a h W (U i)
  let D := (combine a h W (U i)).val
  have b := mask_le (axis m) (p := fun j => do
    let k ← ref (inr j : Space m)
    bit D k) (n:=5) (fun _ => le_rfl)
  rw [Axis.length_eq,Fintype.card_sum,Fintype.card_fin] at b
  unfold D at b
  omega

theorem display_whole (p : Border.Reached A w α x y L c)
    (d : Genuine.Open (Border.signal x α) All y.toBed L X)
    (a : Axis (Space m)) (U : Fin n → Finset (Space m ⊕ Space m)) (i : Fin n) :
    Whole (Oracle.home m) ((display a y.m X.output U).val i) := by
  rw [display_val]
  obtain ⟨D,t⟩ := (Arbor.paired x.face.chart _).mp (joined a p.final.forest.toSurface d (U i))
  rw [t,show (axes (∅ : Finset (Nodes m)) D).toRight = D.disjSum D by
    ext; simp only [axes,mem_toRight,inr_mem_disjSum]]
  exact Oracle.whole D


end
end FastLDMI.TS2.Transfer
