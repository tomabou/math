import Rank2.Forest.GroupRead
import Rank2.Forest.Bunch

/-! Index the retry signals by the originating tree. Each record
writes its source position to that tree's slot. Every nonempty slot
therefore carries a witness from the actual list. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Retry.Deck

open GroupWrite Secant

variable {m : ℕ} {H : Type} {D : Deck m H}

abbrev Keys (D : Deck m H) := Fin D.extra.length

def owner (D : Deck m H) (i : D.Keys) : H := (D.extra.get i).1

def index (D : Deck m H) := winners D.owner (fun _ => True) (List.finRange D.extra.length)

def Covers (D : Deck m H) (d : H → Option D.Keys) :=
  ∀ i ∈ D.records, (d i).isSome = true

structure Lookup (D : Deck m H) where
  result : H → Option D.Keys
  cover : D.Covers result

def lookup (t : D.Lookup) (i : H) (hi : i ∈ D.records) : Signal m :=
  (D.extra.get ((t.result i).get (t.cover i hi))).2

theorem stored (D : Deck m H) (i : H) : GroupWrite.Found D.owner (fun _ => True) i (D.index i) := by
  simpa only [index,List.mem_finRange,true_and] using
    found D.owner (fun _ => True) (List.finRange D.extra.length) i

theorem addressed (D : Deck m H) : D.Covers D.index := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
  have hh := D.stored (D.extra.get j).1
  cases h : D.index (D.extra.get j).1 with
  | some _ => rfl
  | none =>
    rw [h] at hh
    exact (hh j rfl trivial).elim

def book (D : Deck m H) : D.Lookup := ⟨D.index,D.addressed⟩

theorem lookup_mem (D : Deck m H) (i : H) (hi : i ∈ D.records) :
    (i,lookup D.book i hi) ∈ D.extra := by
  let j := (D.index i).get (D.addressed i hi)
  have hh : D.index i = some j := (Option.some_get _).symm
  have he := D.stored i
  rw [hh] at he
  have hz : D.extra.get j = (i,lookup D.book i hi) := Prod.ext he.1 rfl
  exact hz ▸ List.get_mem D.extra j

variable [Fintype H] {A : Wire} {K : Type} [Field K] [DecidableEq K]

def dispatch (D : Deck m H) : Select A D.Lookup :=
  (along (List.finRange D.extra.length) D.extra.length (fun i => .addr (D.owner i)) (fun _ => .flag true)).bind fun t =>
    if h : D.Covers t then .label ⟨t,h⟩ else .fail

def expense (m : ℕ) := 3000000*m*levels m

theorem height_choice {t : ℕ} (ht : t ≤ 72712*m) : levels t ≤ 18*levels m := by
  apply Nat.log_lt_of_lt_pow (show width t ≠ 0 by unfold width; omega)
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (width m)
  change width m < 2^levels m at h
  have hl : 17+levels m ≤ 18*levels m := by unfold levels; omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hl)
  rw [pow_add]
  have hc : width t ≤ 2^17 * width m := by unfold width; omega
  exact hc.trans_lt (Nat.mul_lt_mul_of_pos_left h (by decide))

theorem dispatched (g : Gauge K) (x : A K) (D : Deck m H) (hh : Fintype.card H ≤ m)
    (hd : D.extra.length ≤ 72712*m) :
    Selects g D.dispatch x (fun t => t = D.book) (expense m) 0 := by
  have hs := applied (owner:=D.owner) (ok:=fun _ => True)
    (x:=x) (g:=g) (r:=fun i => .addr (D.owner i)) (q:=fun _ => .flag true)
    (fun i => ⟨rfl,(by decide : 1 ≤ 12),le_rfl⟩) (fun _ => ⟨rfl,(by decide : 1 ≤ 24),le_rfl⟩) (List.finRange D.extra.length)
  have he := Arrives.keep hs (reveal_ok g x (Fintype.card_fin D.extra.length).le D.index)
  refine (Arrives.bind (v:=0) (b:=0) he ?_).weaken ?_ le_rfl
  · rintro t a ⟨h₁,h₂⟩
    subst t a
    rw [dite_eq_left D.addressed]
    exact Arrives.label ⟨rfl,rfl⟩
  rw [List.length_finRange]
  have hu := Nat.mul_le_mul hh (Nat.mul_le_mul_right 5 (height_choice hd))
  have hl : m ≤ m*levels m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold expense
  ring_nf at hl hu ⊢
  omega

end Retry.Deck
end Rank2.Forest
