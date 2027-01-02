import NR53.RibbonReady
import NR53.NotchCompute

/-! Enumerate the last index of each maximal interval. Equal logical keys are tested by comparing the color at the pivot address and scanning the row mask one cell at a time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
variable {lit : Mem Bool} {d₀ : ℕ}

section
open Branched.Reduce

def rowBits (lit : Mem Bool) (x : Job F) (k i : ℕ) :=
  lit i && (x.flags k).2.2.2.2 i

def equalRows (lit : Mem Bool) (x : Job F) (k : ℕ) :=
  masks (rowBits lit x k) (rowBits lit x (k+1)) x.width

def endsAt (lit : Mem Bool) (x : Job F) (k : ℕ) :=
  if decide (k+1 < x.count) then
    !(sameAt (lit (x.flags k).1) (lit (x.flags (k+1)).1) (equalRows lit x k))
  else true

def edgeBits (lit : Mem Bool) (x : Job F) := tab false x.count (endsAt lit x)
def stops (lit : Mem Bool) (x : Job F) := enumerate (edgeBits lit x) x.count
def keyAt (lit : Mem Bool) (x : Job F) := badge x.width lit x.1

theorem equal_test (lit : Mem Bool) (x : Job F) (k : ℕ) :
    equalRows lit x k = true ↔ (keyAt lit x k).1 = (keyAt lit x (k+1)).1 := by
  rw [equalRows,masks_ok,Finset.ext_iff]
  apply forall_congr'
  intro i
  simp only [keyAt,badge,in_rows,rowBits,Peel.zone,Set.mem_ofPred_eq,Bands.colors,fetch,Job.flags]
  cases lit i.val <;> simp

theorem edge_test (s : k < x.count) :
    edgeBits lit x k = true ↔ (k+1 < x.count → keyAt lit x k ≠ keyAt lit x (k+1)) := by
  rw [edgeBits,tab_in _ _ s,endsAt]
  simp only [decide_eq_true_eq]
  split
  next h =>
    rw [Ne,Prod.ext_iff]
    change (!sameAt _ _ _) = true ↔ (k+1 < x.count →
      ¬ ((keyAt lit x k).1 = (keyAt lit x (k+1)).1 ∧
      lit (x.flags k).1 = lit (x.flags (k+1)).1))
    rw [← equal_test]
    cases lit (x.flags k).1 <;> cases lit (x.flags (k+1)).1 <;>
      cases equalRows lit x k <;> simp [h,sameAt]
  next h => simp [h]

theorem enum_lt (f : Mem Bool) (n : ℕ) (a : i < j) (b : j < (enumerate f n).1) :
    (enumerate f n).2 i < (enumerate f n).2 j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j b)
  | succ n ih =>
    have y : enumerate f (n+1) = if f n then pushId n (enumerate f n) else enumerate f n := rfl
    rw [y] at b ⊢
    by_cases u : f n = true <;> simp only [u,↓reduceIte] at b ⊢
    · have z : i < (enumerate f n).1 := a.trans_le (Nat.le_of_lt_succ b)
      simp only [pushId,store_other _ _ z.ne]
      rcases (Nat.le_of_lt_succ b).eq_or_lt with e|e
      · rw [e,store_same]
        exact ((enumerate_spec _ _).valid _ z).1
      rw [store_other _ _ e.ne]
      exact ih e
    exact ih b

end

/-! All and only the changes of key become page boundaries, including the last record. The empty packet yields zero pages. -/
def prior (a : Ids) (j : ℕ) := if j = 0 then 0 else a.2 (j-1) + 1

theorem prior_succ (a : Ids) (j : ℕ) : prior a (j+1) = a.2 j + 1 := by simp [prior]

theorem valid_end (b : j < (stops lit x).1) :
    (stops lit x).2 j < x.count ∧ edgeBits lit x ((stops lit x).2 j) :=
  (enumerate_spec _ _).valid _ b

theorem strict_end (a : i < j) (b : j < (stops lit x).1) :
    (stops lit x).2 i < (stops lit x).2 j := enum_lt _ _ a b

theorem before_end (b : j < (stops lit x).1) : prior (stops lit x) j ≤ (stops lit x).2 j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => rw [prior_succ];exact strict_end (Nat.lt_succ_self _) b

theorem last_end (lit : Mem Bool) (x : Job F) :
    prior (stops lit x) (stops lit x).1 = x.count := by
  have u : prior (stops lit x) (stops lit x).1 ≤ x.count := by
    rw [prior]
    split
    · exact Nat.zero_le _
    next e => exact (valid_end (lit:=lit) (x:=x) (j:=(stops lit x).1-1) (by omega)).1
  by_contra q
  have h : x.count - 1 < x.count := by omega
  have p : edgeBits lit x (x.count-1) := (edge_test h).mpr (by omega)
  obtain ⟨i,b,y⟩ := (enumerate_spec _ _).all _ h p
  change i < (stops lit x).1 at b
  change (stops lit x).2 i = _ at y
  have l : (stops lit x).2 i ≤ (stops lit x).2 ((stops lit x).1-1) := by
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt b) with m|m
    · rw [m]
    exact (strict_end m (by omega)).le
  rw [prior,ite_eq_right (by omega)] at q u
  omega

theorem no_break (b : j < (stops lit x).1) (r : prior (stops lit x) j ≤ k)
    (s : k < (stops lit x).2 j) : keyAt lit x k = keyAt lit x (k+1) := by
  by_contra w
  have y := (valid_end b).1
  have p : edgeBits lit x k := (edge_test (s.trans y)).mpr (fun _ => w)
  obtain ⟨i,d,q⟩ := (enumerate_spec _ _).all _ (s.trans y) p
  change i < (stops lit x).1 at d
  change (stops lit x).2 i = k at q
  have l : i < j := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact h
    · omega
    have := strict_end h d
    omega
  rw [prior,ite_eq_right (by omega)] at r
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt l) with m|m
  · rw [m] at q;omega
  have := strict_end (lit:=lit) (x:=x) m (by omega)
  omega

theorem constant (b : j < (stops lit x).1) (r : prior (stops lit x) j ≤ k)
    (s : k ≤ (stops lit x).2 j) :
    keyAt lit x (prior (stops lit x) j) = keyAt lit x k := by
  induction k,r using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact (ih (by omega)).trans (no_break b (by omega) s)

/-! The increasing enumeration of last records injects into the laminar set of pairs of row sets and pivot colors. -/
theorem no_repeat (g : Bands.Compact x.width lit x.1) (l : i < j) (b : j < (stops lit x).1) :
    keyAt lit x ((stops lit x).2 i) ≠ keyAt lit x ((stops lit x).2 j) := by
  intro f
  have u := strict_end l b
  have v := (valid_end b).1
  obtain ⟨w,p⟩ := valid_end (l.trans b)
  exact (edge_test w).mp p (Nat.lt_of_le_of_lt u v) (g.convex v (Nat.le_succ _) u f)

theorem stops_bound (g : Bands.Compact x.width lit x.1) :
    (stops lit x).1 ≤ 4 * (rowSet x.width lit).card + 2 := by
  let w := fun k => keyAt lit x ((stops lit x).2 k)
  have l : Set.InjOn w (range (stops lit x).1) := by
    intro i a j b e
    rcases lt_trichotomy i j with h|h|h
    · exact (no_repeat g h (mem_range.mp b) e).elim
    · exact h
    exact (no_repeat g h (mem_range.mp a) e.symm).elim
  have s : (range (stops lit x).1).image w ⊆ signatures x.width lit x.1 := by
    intro a v
    obtain ⟨j,p,rfl⟩ := mem_image.mp v
    exact mem_image.mpr ⟨_,mem_range.mpr (valid_end (mem_range.mp p)).1,rfl⟩
  have y := (card_le_card s).trans g.bounded
  rwa [card_image_iff.mpr l,card_range] at y

theorem one_page (g : Bands.Compact x.width lit x.1) (b : j < (stops lit x).1)
    (u : prior (stops lit x) j ≤ i) (v : i ≤ k) (q : k ≤ (stops lit x).2 j) :
    Branched.Reduce.Peel.zone x.width x.1 i ⊆ Branched.Reduce.Peel.zone x.width x.1 k ∧
      (x.flags i).1 = (x.flags k).1 := by
  have t := (constant b u (v.trans q)).symm.trans (constant b (u.trans v) q)
  exact g.same (q.trans_lt (valid_end b).1) v t

end Pages

end NR53.Postorder.Split
