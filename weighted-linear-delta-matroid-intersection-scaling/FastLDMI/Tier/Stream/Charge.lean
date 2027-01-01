import FastLDMI.Tier.Stream.Split

/-!
# Charging contacts and support frequency to the opened partition

An ordered pair is emitted precisely at its first separation. In
particular a narrow split of a very large component does not pay for
the square of its size.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}


def volume (x : State V K) := ∑ i, Inventory.size (x.part (x.m i))
def pairs (r : Axis V) (s : Entry V K) := ∑ i, (row r s i).length
def visits (es : List (Entry V K)) (i : V) :=
  (es.map fun s => if i ∈ s.item.scope then 1 else (0 : ℕ)).sum

omit [Field K] [DecidableEq V] in
theorem volume_le (x : State V K) : volume x ≤ (Fintype.card V)^2 := by
  refine (sum_le_sum fun i _ => Inventory.size_max (x.part (x.m i))).trans_eq ?_
  simp [pow_two]

omit [Field K] in
theorem span_row (r : Axis V) (s : Entry V K) (i : V) :
    Inventory.size (fun j => j ∈ row r s i) = (row r s i).length := by
  have u : Arbor.Span (fun j => j ∈ row r s i) (row r s i).get :=
    ⟨List.nodup_iff_injective_get.mp (row_nodup ..),List.get_mem _,fun j m =>
      List.mem_iff_get.mp m⟩
  rw [Inventory.size_span u,Fintype.card_fin]

theorem row_charge (r : Axis V) (w : Opened t x a b h l z) (i : V) :
    let y := descend x h l z
    Inventory.size (x.part (x.m i)) = Inventory.size (y.part (y.m i)) +
      (row r (write x h l z) i).length := by
  rw [← span_row]
  apply Inventory.size_union
  have v := good w
  constructor
  · intro j
    dsimp only
    rw [v.mem_row]
    simp only [write,Unroll.emit,Unroll.mem_covers,State.part]
    by_cases u : x.m i = h
    · by_cases g : x.m j = h
      · simp [new_m u,new_m g,u,g,eq_comm]; exact Classical.em _
      simp [u,g,mt w.finer (show x.m j ≠ x.m i by rwa [u])]
    simp [u]
    exact ⟨fun e => by rw [old_m u,old_m (show x.m j ≠ h by rwa [e]),e],w.finer⟩
  · intro j e g
    obtain ⟨u,k,m⟩ := (v.mem_row ..).mp g
    have u' : x.m i = h := (Unroll.mem_covers ..).mp u
    have k' : x.m j = h := (Unroll.mem_covers ..).mp k
    exact m (by simpa only [State.part,new_m u',new_m k'] using e.symm)

theorem charge (r : Axis V) (w : Opened t x a b h l z) :
    volume x = volume (descend x h l z) + pairs r (write x h l z) := by
  unfold volume pairs
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => row_charge r w i

/-- Physical length limits the number of large visits. A small component
has fewer than threshold further visits, even for very long edges. -/
def Reach (V : Type) [Fintype V] (t : Policy) (H : ℕ) :=
  Fintype.card V ≤ H ∨ ∃ l, t.limit = some l ∧ max 0 l + t.threshold ≤ (H : ℤ)

theorem strict (w : Opened t x a b h l z) (i : V) (u : x.m i = h) :
    let y := descend x h l z
    Inventory.size (y.part (y.m i)) < Inventory.size (x.part h) := by
  classical
  obtain ⟨_,_,_,_,_,b,_⟩ := w.old
  obtain ⟨j,f,d⟩ := b.split
  dsimp only
  rw [w.inside u]
  unfold Inventory.size
  apply Finset.card_lt_card
  refine ⟨fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩,?_⟩
  intro p
  have m (k : V) (a : x.part h k) : z.below.m k = z.below.m i :=
    (mem_filter.mp (p (mem_filter.mpr ⟨mem_univ _,a⟩))).2.2
  exact d ((m j f).trans (m _ b.center).symm)

def credit (t : Policy) (s : ℤ) (x : State V K) (i : V) :=
  min (max 0 s) (x.depth i) + ((t.threshold - Inventory.size (x.part (x.m i)) : ℕ) : ℤ)

theorem credit_step (w : Opened t x a b h l z) (s : ℤ) (v : t.limit = some s) (i : V) :
    credit t s x i + (if i ∈ (write x h l z).item.scope then 1 else 0) ≤
      credit t s (descend x h l z) i := by
  simp only [write,Unroll.emit,Unroll.mem_covers,credit]
  have p := w.positive
  by_cases u : x.m i = h
  · have d := strict w i u
    have e : (descend x h l z).depth i = x.depth i+l := if_pos u
    rw [e,u,if_pos rfl]
    by_cases g : t.threshold ≤ Inventory.size (x.part h)
    · have t := w.allowed g s v
      rw [←w.valid.equal i h (u.trans w.fixed.symm)] at t
      omega
    omega
  have e : (descend x h l z).depth i = x.depth i := if_neg u
  rw [if_neg u,e,w.outside u,add_zero]

namespace Path
variable (w : Walk t y p q es x a b)
include w

theorem cost (r : Axis V) : volume x = volume y + (es.map (pairs r)).sum := by
  induction w with
  | nil => simp
  | snoc w u _ _ ih =>
    rw [charge r u,ih,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      Nat.add_assoc]

theorem total (r : Axis V) : (es.map (pairs r)).sum ≤ (Fintype.card V)^2 := by
  have a := volume_le x
  rw [cost w r] at a; omega

theorem depth (i : V) : x.depth i+(visits es i : ℤ) ≤ y.depth i := by
  induction w with
  | nil => simp [visits]
  | @snoc x a b h l z c d es w v _ _ ih =>
    simp only [visits,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,write,Unroll.emit,Unroll.mem_covers]
    simp only [descend,visits] at ih
    have a := v.positive
    by_cases u : x.m i = h <;> simp only [u,ite_true,ite_false] at * <;> omega

theorem spent (s : ℤ) (v : t.limit = some s) (i : V) :
    credit t s x i + (visits es i : ℤ) ≤ credit t s y i := by
  induction w with
  | nil => simp [visits]
  | @snoc x a b h l z c d es w u _ _ ih =>
    have m := credit_step u s v i
    simp only [visits,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    simp only [visits] at ih
    split <;> split at m <;> first | contradiction | omega

theorem height {H : ℕ}
    (u : Reach V t H)
    (i : V) : visits es i ≤ H := by
  rcases u with v | ⟨s,z,v⟩
  · have c : visits es i ≤ es.length := by
      unfold visits
      clear w
      induction es with
      | nil => simp
      | cons a es ih => rw [List.map_cons,List.sum_cons,List.length_cons]; split <;> omega
    have q := w.length
    have o := Unroll.count_le y.toStripe
    omega
  have p := w.top.nonneg i
  have d := spent w s z i
  unfold credit at d
  omega

end Path

end
end FastLDMI.Tier.Stream
