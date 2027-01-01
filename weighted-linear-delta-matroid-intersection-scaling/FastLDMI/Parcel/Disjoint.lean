import FastLDMI.Parcel.Support

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {R : Fin m → W} {J : Fin a → V} {Y : Fin k → Term V W K}
  {M : MM.Mat K m a} {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}

def key (q : V → ℤ) : List V → ℤ
  | [] => 0
  | i::_ => q i

def spent (q : V → ℤ) (s : List (List V)) (f : ℤ → ℕ) := (s.map fun l => f (key q l)).sum

variable [DecidableEq K]

def incidences (s : List (List V)) (δ : V → K) :=
  (s.map fun l => if intersects l δ then 1 else (0:ℕ)).sum

theorem subset_hit (a : InRange q δ x y) (v : l.Pairwise fun i j => q i ≤ q j)
    (p : ∀ i ∈ l, x ≤ q i) (d : intersects l δ) : bill x y (key q l) = 1 := by
  obtain ⟨i,t,f⟩ := intersects_true.mp d
  cases l with
  | nil => simp at t
  | cons h l =>
    apply if_pos
    refine ⟨p h (.head _),le_trans ?_ (a _ f).2⟩
    rcases List.mem_cons.mp t with rfl|e
    · exact le_rfl
    exact (List.pairwise_cons.mp v).1 i e

def Ordered (q : V → ℤ) (s : List (List V)) :=
  s.flatten.Pairwise fun i j => q i ≤ q j

theorem order_cons (v : Ordered q (l::s)) :
    (l.Pairwise fun i j => q i ≤ q j) ∧ Ordered q s ∧
      ∀ i ∈ l, ∀ j ∈ s.flatten, q i ≤ q j :=
  List.pairwise_append.mp v

theorem counted (a : InRange q δ x y) (v : Ordered q s) (p : ∀ i ∈ s.flatten, x ≤ q i) :
    incidences s δ ≤ spent q s (bill x y) := by
  induction s with
  | nil => exact le_rfl
  | cons l s ih =>
    obtain ⟨r,t,_⟩ := order_cons v
    rw [List.flatten_cons] at p
    apply Nat.add_le_add _ (ih t (fun i e => p i (List.mem_append_right _ e)))
    change (if intersects l δ then 1 else 0 : ℕ) ≤ bill x y (key q l)
    split
    next h => exact (subset_hit a r (fun i e => p i (List.mem_append_left _ e)) h).symm.le
    exact Nat.zero_le _

theorem one_more (a : InRange q δ x y) (v : Ordered q s) :
    incidences s δ ≤ 1+spent q s (bill x y) := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons l s ih =>
    obtain ⟨r,t,b⟩ := order_cons v
    have u := ih t
    change (if intersects l δ then 1 else 0 : ℕ)+incidences s δ ≤
      1+(bill x y (key q l)+spent q s (bill x y))
    split
    next h =>
      obtain ⟨i,e,c⟩ := intersects_true.mp h
      have z := counted a t (fun j f => (a i c).1.trans (b i e j f))
      omega
    omega

def charge (s : List (List V)) (L : List (Term V W K)) :=
  (s.map fun l => (select l L).val.length).sum

theorem charge_cons (s : List (List V)) (u : Term V W K) (L : List (Term V W K)) :
    charge s (u::L) = incidences s u.2 + charge s L := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    change (select l (u::L)).val.length + charge s (u::L) =
      ((if intersects l u.2 then 1 else 0 : ℕ) + incidences s u.2) +
        ((select l L).val.length + charge s L)
    rw [select_cons,ih]
    split <;> first | omega | (rw [List.length_cons];omega)

theorem spent_add (q : V → ℤ) (s : List (List V)) (f g : ℤ → ℕ) :
    spent q s (fun i => f i + g i) = spent q s f + spent q s g := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    change (f (key q l)+g (key q l)) + spent q s (fun i => f i + g i) =
      (f (key q l)+spent q s f)+(g (key q l)+spent q s g)
    rw [ih];omega

theorem spread_le (a : Spread q L f) (v : Ordered q s) :
    charge s L ≤ L.length + spent q s f := by
  induction a with
  | nil => simp [charge,spent,select,roll]
  | cons r _ ih =>
    rw [charge_cons,spent_add,List.length_cons]
    have := one_more r v
    omega

theorem charge_le (a : Spread q L f) (v : Ordered q s) (b : ∀ i, f i ≤ h) :
    charge s L ≤ L.length + s.length*h := by
  apply (spread_le a v).trans
  apply Nat.add_le_add_left
  clear v
  induction s with
  | nil => simp [spent]
  | cons l s ih =>
    rw [List.length_cons,Nat.succ_mul]
    change f (key q l) + spent q s f ≤ _
    have := b (key q l);omega


end
end FastLDMI.Parcel
