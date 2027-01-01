import FastLDMI.Motion.Separate

/-!
# Moving coordinates after a stopped scan

An inactive block stays fixed. A pin lowers only its old hub.
A full block lowers the kernel of its selected row. The price change
on a chosen terminal is the pin change of its singleton block.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {i j a : V}
  {q : V → ℤ} {c : ℤ} {s : State (H V) K}

structure Decision (V K : Type) where
  group : V → V
  mode : V → Kind
  row : V → K

def erase : H V → V := Sum.elim id id

def lower (t : Finset V) (s : State (H V) K) (v : H V → K) : Decision V K where
  group i := erase (s.tag (inl i))
  mode i := if i ∈ t then .pin else s.mode (inl i)
  row i := v (inl i)

def mark (t : Finset V) (i : V) : H V := if i ∈ t then inr i else inl i

def augmented (q : V → ℤ) (c : ℤ) : H V → ℤ := Sum.elim q (fun _ => -c)

structure Current (m : V → V) (B : Matrix V V K) (t : Finset V)
    (q : V → ℤ) (c : ℤ) : Prop extends Base m B t where
  parity : ∀ i, q (m i) % 2 = q i % 2
  active : ∀ i ∈ t, q i % 2 = c % 2

omit [Fintype V] in
theorem Current.priced (p : Current m B t q c) :
    Priced (problem m (tight q B) t) (augmented q c) c := by
  constructor
  · rintro (i|i)
    · by_cases n : i ∈ t
      · simp [problem,head,augmented,n,p.active i n]
      simp [problem,head,augmented,n,p.parity]
    rfl
  · rintro (i|i) n
    · exact (n rfl).elim
    rfl
  rintro (i|i) (j|j) n
  · have x := lead_weight (show lead (-q) q B i j ≠ 0 from n)
    simp only [Pi.neg_apply] at x
    change q i = -q j
    omega
  all_goals exact (n rfl).elim

omit [Fintype V] [DecidableEq V] in
theorem Current.base (p : Current m B t q c) : Base m (tight q B) t :=
  ⟨p.fix,tight_alt p.alt q,p.alone⟩

namespace Base
variable (u : Base m B t) (w : Stopped m B t) (x : s.Closed u.proper.model)
include x

theorem artificial (i : V) : s.mode (inr i) = .full := by
  have p : x.valid.frame.In (s.label (problem m B t)) (source V K) := x.source (RingHom.id K)
  cases g : s.mode (inr i) with
  | full => rfl
  | off => exact (one_ne_zero (p.off _ g : (1:K) = 0)).elim
  | pin => exact (one_ne_zero (p.pin _ g : (1:K) = 0)).elim

theorem artificial_name (i : V) : ∃ j, s.tag (inr i) = inr j := by
  have p : x.valid.frame.In (s.label (problem m B t)) (source V K) := x.source (RingHom.id K)
  obtain ⟨a,y⟩ := p.full _ (u.artificial x i)
  have k := congrFun y (inr i)
  rw [Frame.cut_self,Pi.smul_apply,Frame.cut_self] at k
  have n : a ≠ 0 := fun d => one_ne_zero (α := K) (by rw [d,zero_smul] at k; exact k)
  have f := congrFun y (s.tag (inr i))
  change (if s.tag (s.tag (inr i)) = s.tag (inr i) then source V K _ else 0) =
    a * (if s.tag (s.tag (inr i)) = s.tag (inr i) then s.label (problem m B t) _ else 0) at f
  rw [x.valid.shape.fix,if_pos rfl,if_pos rfl,x.valid.label_one (u.artificial x i),mul_one] at f
  cases e : s.tag (inr i) with
  | inr j => exact ⟨_,rfl⟩
  | inl j => rw [e] at f; exact (n f.symm).elim

theorem terminal_row (g : i ∈ t) : s.label (problem m B t) (inl i) = 0 := by
  have k : s.tag (inr i) = s.tag (inl i) := by
    have f := x.valid.shape.star (inl i)
    simpa [problem,head,g] using f
  have p : x.valid.frame.In (s.label (problem m B t)) (source V K) := x.source (RingHom.id K)
  obtain ⟨a,y⟩ := p.full _ (u.artificial x i)
  have v := congrFun y (inr i)
  rw [Frame.cut_self,Pi.smul_apply,Frame.cut_self] at v
  have n : a ≠ 0 := fun d => one_ne_zero (α := K) (by rw [d,zero_smul] at v; exact v)
  have b := congrFun y (inl i)
  change (if s.tag (inl i) = s.tag (inr i) then (0:K) else 0) =
    a * (if s.tag (inl i) = s.tag (inr i) then s.label (problem m B t) (inl i) else 0) at b
  rw [if_pos k.symm,if_pos k.symm] at b
  exact (mul_eq_zero.mp b.symm).resolve_left n

include w

theorem artificial_tag (i : V) : s.tag (inr i) = inr i := by
  obtain ⟨j,v⟩ := u.artificial_name x i
  have p := u.separate w (x.valid.key (inr i)) (a := i) rfl
  rw [v] at p; exact v.trans p

theorem terminal_tag (g : i ∈ t) : s.tag (inl i) = inr i := by
  have f := x.valid.shape.star (inl i)
  simpa [problem,head,g,u.artificial_tag w x] using f.symm

theorem tag_mark (i : V) :
    s.tag (inl i) = mark t (erase (s.tag (inl i))) := by
  by_cases g : i ∈ t
  · simp [u.terminal_tag w x g,erase,mark,g]
  obtain ⟨j,h,y⟩ := u.real w x.valid g
  simp [y,mark,erase,h]

theorem group_iff : erase (s.tag (inl i)) = erase (s.tag (inl j)) ↔
    s.tag (inl i) = s.tag (inl j) := by
  exact ⟨fun y => (u.tag_mark w x i).trans ((congrArg (mark t) y).trans (u.tag_mark w x j).symm),
    congrArg erase⟩

end Base
end FastLDMI.Motion
