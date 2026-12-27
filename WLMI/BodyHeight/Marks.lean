import WLMI.BodyHeight.Cursor

/-! # A checker for products supplied by a designated input projection -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits

inductive Mark where
  | any
  | known
  | pair (a b : Mark)

namespace Mark
variable {S : V → Prop} {x : V} {a b m : Mark} {c : Twin.Tree}

def Holds (S : V → Prop) : Mark → V → Prop
  | .any, _ => True
  | .known, x => Args S x
  | .pair a b, x => Holds S a x.fst ∧ Holds S b x.snd

def complete : Mark → Bool
  | .known => true
  | _ => false

def fst : Mark → Mark
  | .pair a _ => a
  | m => m

def snd : Mark → Mark
  | .pair _ b => b
  | m => m

def leaf (o : Instruction) (m : Mark) : Mark :=
  match o with
  | .fst => m.fst
  | .snd => m.snd
  | .copy | .colors _ | .entries _ | .val _ | .pack | .unpack => m
  | .read _ => if m.fst.complete then .known else .any
  | _ => .any

def info : Twin.Tree → Mark → Mark
  | .atom o, m => leaf o m
  | .pair a b, m => .pair (info a m) (info b m)
  | .seq a b, m => info b (info a m)
  | .branch _ a b, m =>
    if (info a m).complete && (info b m).complete then .known else .any
  | _,_ => .any

theorem Holds.args (h : Holds S m x) (hm : m.complete) : Args S x := by
  cases m <;> first | exact h | cases hm

theorem Holds.fst (h : Holds S m x) : Holds S m.fst x.fst := by
  cases m with
  | any => trivial
  | known => exact Args.fst h
  | pair => exact h.1

theorem Holds.snd (h : Holds S m x) : Holds S m.snd x.snd := by
  cases m with
  | any => trivial
  | known => exact Args.snd h
  | pair => exact h.2

theorem project (o : Instruction) (h : Holds S m x) : Holds S (leaf o m) (o.apply x) := by
  cases o <;> try first | exact h | exact h.fst | exact h.snd | exact True.intro
  rw [leaf]
  split
  · next he => exact (h.fst.args he).read _
  · trivial

theorem propagate (c : Twin.Tree) (h : Holds S m x) :
    Holds S (info c m) (out c x) := by
  induction c generalizing m x with
  | atom o => rw [out_atom]; exact project o h
  | pair a b i j =>
    rw [out_pair]
    exact ⟨i h,j h⟩
  | seq a b i j => rw [out_seq]; exact j (i h)
  | branch c a b _ i j =>
    rw [info]
    split
    · next hm =>
      rw [out_branch]
      rw [Bool.and_eq_true] at hm
      obtain ⟨ha,hb⟩ := hm
      split
      · exact (i h).args ha
      · exact (j h).args hb
    · trivial
  | _ => trivial

def allowed (m : Mark) : Instruction → Bool
  | .nmul | .rtimes => m.fst.complete || m.snd.complete
  | .rinv => m.complete
  | _ => true

theorem leaf_ok (m : Mark) (o : Instruction) (h : Holds S m x)
    (hz : S (.real 0)) (hn : S (.nat 0)) (ho : m.allowed o) : Controlled S (o,x) := by
  cases o <;> simp only [Controlled,allowed,Bool.or_eq_true] at * <;> try trivial
  · exact ho.imp (fun ha => (h.fst.args ha).natural hn) (fun ha => (h.snd.args ha).natural hn)
  · exact ho.imp (fun ha => (h.fst.args ha).weight hz) (fun ha => (h.snd.args ha).weight hz)
  · exact (h.args ho).weight hz

def check : Twin.Tree → Mark → Bool
  | .atom o, m => allowed m o
  | .pair a b, m => check a m && check b m
  | .seq a b, m => check a m && check b (info a m)
  | .table _ a, m => check a (.pair m .any)
  | .fold _ a b, m | .stream _ a b, m | .repeatUntil _ a b, m =>
    check a m && check b (.pair m .any)
  | .alarm _ a, m => check a m
  | .branch c a b, m => check c m && check a m && check b m
  | .option c a b, m => check c m && check a m && check b (.pair m .any)
  | .sum c a b, m => check c m && check a (.pair m .any) && check b (.pair m .any)
  | .unwind c a b, m => check c m && check a m && check b (.pair m .any)

end Mark
end WLMI.BodyHeight
