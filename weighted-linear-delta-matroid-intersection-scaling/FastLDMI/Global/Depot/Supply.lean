import FastLDMI.Global.Depot.Slot

/-! # The exact number of auxiliary addresses in each level -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Depot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


def copies (i : V) (t : ℕ) (γ : ℕ) := List.replicate (2*γ) (i,t)

def lanes (i : V) (γ : ℕ) : ℕ → List (V × ℕ)
  | 0 => []
  | t+1 => copies i (t+1) γ ++ lanes i γ t

def register (l : List V) (γ H : ℕ) := l.flatMap (fun i => lanes i γ H)

def entries (v : Axis V) (γ : ℕ) := register v.indices γ (v.len.log2+1)

abbrev Space (v : Axis V) (γ : ℕ) := V ⊕ Fin (entries v γ).length

def axis (v : Axis V) (γ : ℕ) : Axis (Space v γ) :=
  Axis.sum v (Axis.fin _ ⟨0,0,0,0⟩)

def grid (v : Axis V) (γ : ℕ) : Grid V (Space v γ) where
  real := Sum.inl
  owner := Sum.elim id fun i => ((entries v γ).get i).1
  tier := Sum.elim (fun _ => 0) fun i => ((entries v γ).get i).2

theorem lanes_length (i : V) (γ H : ℕ) : (lanes i γ H).length = H*(2*γ) := by
  induction H with
  | zero => simp [lanes]
  | succ h ih => simp [lanes,copies,ih,Nat.succ_mul,add_comm]

theorem lanes_bounds {w : V × ℕ} (s : w ∈ lanes i γ H) : 0 < w.2 ∧ w.2 ≤ H := by
  induction H with
  | zero => simp [lanes] at s
  | succ h ih =>
    rw [lanes,List.mem_append] at s
    rcases s with p|p
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp p
      simp
    exact ⟨(ih p).1,(ih p).2.trans (Nat.le_succ _)⟩

theorem register_length (l : List V) (γ H : ℕ) :
    (register l γ H).length = l.length*(H*(2*γ)) := by
  unfold register
  induction l with
  | nil => simp
  | cons i l ih => simp [lanes_length,ih,Nat.succ_mul,add_comm]

theorem axis_length (v : Axis V) (γ : ℕ) :
    (axis v γ).len = v.len*(1+(v.len.log2+1)*(2*γ)) := by
  simp only [axis,Axis.len,Axis.indices,List.length_append,List.length_map,
    List.length_finRange,entries,register_length]
  change v.len+v.len*((v.len.log2+1)*(2*γ)) = _
  unfold Axis.len;ring

def tally (C : Finset V) (t : ℕ) (w : V × ℕ) : ℕ :=
  if w.1 ∈ C ∧ w.2 = t then 1 else 0

theorem lanes_sum (i : V) (γ H : ℕ) (p : 0 < t₀) :
    ((lanes i γ H).map (tally C t₀)).sum =
      if i ∈ C ∧ t₀ ≤ H then 2*γ else 0 := by
  induction H with
  | zero => simp [lanes,Nat.not_le_of_gt p]
  | succ H ih =>
    simp only [lanes,copies,List.map_append,List.sum_append,ih,List.map_replicate,
      List.sum_replicate,smul_eq_mul,tally]
    split_ifs <;> simp_all <;> omega

theorem register_sum (l : List V) (n : l.Nodup) (H γ : ℕ)
    (p : 0 < t₀) (z : t₀ ≤ H) :
    ((register l γ H).map (tally C t₀)).sum = (l.toFinset ∩ C).card*(2*γ) := by
  induction l with
  | nil => simp [register]
  | cons i l ih =>
    have f := List.nodup_cons.mp n
    have u : i ∉ l.toFinset ∩ C := fun a => f.1 (List.mem_toFinset.mp (mem_inter.mp a).1)
    change (((lanes i γ H) ++ register l γ H).map _).sum = _
    rw [List.map_append,List.sum_append,lanes_sum i γ H p,ih f.2,List.toFinset_cons]
    by_cases b : i ∈ C
    · rw [if_pos ⟨b,z⟩,insert_inter_of_mem b,card_insert_of_notMem u]
      ring
    rw [if_neg (fun t => b t.1),insert_inter_of_notMem b,zero_add]

end
end FastLDMI.Global.Depot
