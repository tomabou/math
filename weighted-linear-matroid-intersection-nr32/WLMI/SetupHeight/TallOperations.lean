import WLMI.SetupHeight.TallTrace
import WLMI.BodyHeight.Lengths

/-! # The nonlinear instruction sites of the tall-input reduction -/
noncomputable section
namespace WLMI.TallBits
open History WeightBits Twin WLMI.BodyHeight
variable {n m k a : ℕ} {c d e : Twin.Tree} {x : V}

def free (c : Twin.Tree) := Atoms (fun i => ∀ y, charge i y = 0) c

theorem charged.of_free (h : free c) : charged k c x := by
  intro z hz
  rw [Atoms.seen h x z hz]
  exact Nat.zero_le _

theorem charged.seq (hc : charged k c x) (hd : charged k d (out c x)) :
    charged k (.seq c d) x := (charge_seq c d x).mpr ⟨hc,hd⟩

theorem charged.pair (hc : charged k c x) (hd : charged k d x) :
    charged k (.pair c d) x := (charge_pair c d x).mpr ⟨hc,hd⟩

theorem charged.option (hc : charged k c x) (hd : free d) (he : free e) :
    charged k (.option c d e) x := by
  unfold charged
  rw [observe,events_bind,List.forall_mem_append]
  refine ⟨hc,?_⟩
  rw [ev_delay]
  cases (observe c x).erase.eval.1.maybe with
  | none => exact charged.of_free hd
  | some y => exact charged.of_free he

private theorem charge_fill {f : Fin n → Journal V}
    (h : ∀ i z, z ∈ (f i).events → charge z.1 z.2 ≤ 2^k) :
    ∀ z ∈ (Journal.fill n f).events, charge z.1 z.2 ≤ 2^k := by
  induction n with
  | zero => simp [Journal.fill, ev_delay,Journal.events]
  | succ n ih =>
    rw [Journal.fill,ev_delay,events_bind,events_bind,Journal.events,List.append_nil,
      List.forall_mem_append]
    exact ⟨h 0,ih (fun i => h i.succ)⟩

theorem charged.table (h : ∀ i : Fin n, charged k c (.prod x (.nat i.val))) :
    charged k (.table n c) x := by
  unfold charged
  rw [observe,events_bind,Journal.events,List.append_nil]
  exact charge_fill h

theorem charged.mul_right (hc : charged k c x) (hd : charged k d x)
    (hb : (out d x).natural ≤ 2^k) :
    charged k (.seq (.pair c d) (.atom .nmul)) x := by
  apply (hc.pair hd).seq
  unfold charged
  rw [atom_events,out_pair,List.forall_mem_singleton]
  exact (min_le_right _ _).trans hb

theorem charged.fold (I : V → Prop) (hc : charged k c x) (hi : I (out c x))
    (hd : ∀ (i : Fin n) y, I y →
      charged k d (.prod x (.prod (.nat i.val) y)) ∧
      I (out d (.prod x (.prod (.nat i.val) y)))) :
    charged k (.fold n c d) x := by
  let f := fun (i : Fin n) (y : V) => observe d (.prod x (.prod (.nat i.val) y))
  have hf (m : ℕ) (hm : m ≤ n) (y : V) (hy : I y) :
      ∀ z ∈ (Journal.countdown f m hm y).events, charge z.1 z.2 ≤ 2^k := by
    induction m generalizing y with
    | zero => simp [Journal.countdown,Journal.events]
    | succ m ih =>
      rw [Journal.countdown,ev_delay,events_bind,List.forall_mem_append]
      exact ⟨(hd ⟨m,hm⟩ y hy).1,ih _ _ (hd ⟨m,hm⟩ y hy).2⟩
  unfold charged
  rw [observe,ev_delay,Journal.fold,events_bind,List.forall_mem_append]
  exact ⟨hc,hf n le_rfl _ hi⟩

abbrev eqQ : Twin.Link ℚ ℚ := Twin.base (@Eq ℚ)
abbrev matLink (m n : ℕ) := vec (Fin m) (vec (Fin n) eqQ)
def encoded (A : Tab ℚ m n) := (matLink m n).repr (K:=ℚ) A

theorem build_out {X Y : Type} {f : X → Y} (p : Model.Build ℚ f a)
    {I : Twin.Link X X} {J : Twin.Link Y Y}
    (h : Twin.Program eqQ I J p.program p.program) (x : X) :
    out (tree p.program) (I.repr x) = J.repr (f x) := by
  unfold out
  rw [erase_observe,h.erased,paint,(p.spec x).1]

open Tall

theorem charged_piece (r n : ℕ) (hk : n ≤ 2^k) (x : V) :
    charged k (tree (pieceCode (K:=ℚ) (r:=r) (n:=n)).program) x := by
  refine charged.table fun _ => charged.option (charged.option (charged.seq
    (charged.seq (charged.pair (charged.mul_right ?_ ?_ ?_) ?_) ?_) ?_) ?_ ?_) ?_ ?_
  all_goals first | exact hk | apply charged.of_free | skip
  all_goals repeat' first | exact fun _ => rfl | constructor

end WLMI.TallBits
end
