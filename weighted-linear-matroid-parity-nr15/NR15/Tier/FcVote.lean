import NR15.Tier.FbNest
import NR53.SeatsCount
import NR53.Argmax
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}

open NR53.Nested.Seats

def top (n : ℕ) (h : Mem ℕ) : ℕ :=
  largest (fun _ => true) (fun i => (h i : ℤ)) n

def best (n : ℕ) (h : Mem ℕ) :=
  let t := top n h
  if h t = 0 then n else t

def vote (n : ℕ) (g : Mem ℕ) := best n (counts g n).1

variable {g f : Mem ℕ} {a b : ℕ}

def block (S : Finset (Fin n)) (f : Mem ℕ) (a : ℕ) := S.filter fun i => f i.val = a

def Represents (S : Finset (Fin n)) (f g : Mem ℕ) :=
  ∀ i : Fin n, ∀ a < n, g i.val = a ↔ i ∈ S ∧ f i.val = a

theorem count (e : Represents S f g) (u : a < n) :
    (counts g n).1 a = (block S f a).card := by
  rw [hist,eq_comm]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i h
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(e i _ u).mpr (mem_filter.mp h)⟩
  · exact fun _ _ _ _ d => Fin.ext d
  · intro t h
    obtain ⟨p,q⟩ := mem_filter.mp h
    exact ⟨⟨t,mem_range.mp p⟩,mem_filter.mpr ((e _ _ u).mp q),rfl⟩

theorem member (e : Represents S f g) (u : vote n g < n) :
    (block S f (vote n g)).Nonempty := by
  rw [← card_pos,← count e u]
  unfold vote best at *
  dsimp only at *
  split at u
  · omega
  next p => rw [ite_eq_right p];omega

theorem dominates (e : Represents S f g) (u : a < n) :
    (block S f a).card ≤ (block S f (vote n g)).card := by
  rw [← count e u]
  let h := (counts g n).1
  have b : h a ≤ h (top n h) := Int.ofNat_le.mp
    (largest_spec (fun _ => true) (fun i => (h i:ℤ)) n a u rfl).2
  by_cases v : h (top n h) = 0
  · exact (b.trans v.le).trans (Nat.zero_le _)
  have d : vote n g = top n h := ite_eq_right v
  have r : top n h < n := by
    rcases largest_bound (fun _ => true) (fun i => (h i:ℤ)) n with w|w
    · exact w
    · change top n h = 0 at w
      omega
  rw [d,← count e r]
  exact b

theorem split (e : Represents S f g) (u : a < n) (p : a ≠ vote n g) :
    (block S f a).card * 2 ≤ S.card := by
  have b := dominates e u
  have d : Disjoint (block S f a) (block S f (vote n g)) :=
    disjoint_left.mpr fun i h t => p ((mem_filter.mp h).2.symm.trans (mem_filter.mp t).2)
  have h := card_le_card (union_subset (filter_subset (fun i : Fin n => f i.val = a) S)
    (filter_subset (fun i : Fin n => f i.val = vote n g) S))
  erw [card_union_of_disjoint d] at h
  try unfold block at b h ⊢
  omega

variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {U : J → ℝ}

theorem paid_vote (x : J → ℕ × Mem ℕ) (b : Budget U) (u : ∀ i, ((x i).1:ℝ) ≤ U i) :
    Paid F x (fun i => vote (x i).1 (x i).2) U := by
  have v := Fixed.var (X:=((ℕ × Mem ℕ) × ℕ) × Pair) (F:=F)
  have k := v.fst.fst.snd.get v.fst.snd
  have a := v.snd.fst.get k
  have c : Paid F x (fun i => (counts (x i).2 (x i).1).1) U :=
    (Fixed.left.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
      ((v.snd.fst.put k (a.inc (Fixed.num 1))).pair (v.snd.snd.put v.fst.snd a)) x b u).fst
  exact ((Fixed.left.paid x b).pair c).seq (by
    have p := Fixed.var (X:=(ℕ × Mem ℕ) × ℕ) (F:=F)
    have m := Fixed.left.argmax (Fixed.bit true)
      (NR15.Run.TierCompiler.integer (p.fst.snd.get p.snd))
      (fun i => ((x i).1,(counts (x i).2 (x i).1).1)) b u
    exact (Paid.input.pair m).thenFixed (.by_test ((p.fst.snd.get p.snd).eq (.num 0))
      p.fst.fst p.snd) b)

end NR53.Recovery.Mid.Fir

