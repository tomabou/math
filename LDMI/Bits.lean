import LDMI.Counted
import LDMI.Eliminate

/-! Membership arrays, quantifiers and selection by a single scan.
The comprehension combinator requires a proof about each bit. -/
open Finset
namespace LDMI
variable {K W Γ A V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b d i j k : ℕ}

private theorem any_loop (l : List V) (p : V → Bool) (b : Bool) :
    l.foldl (fun a i => if p i then true else a) b = true ↔ b = true ∨ ∃ i ∈ l, p i := by
  induction l generalizing b with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons,ih]
    cases u : p i <;> simp [u]

namespace Test
variable {s : Γ × V → Prop}

def any (p : Test m a i s) (v : Range m V) :
    Test m (a+1) (i+80) (fun x => ∃ l, s (x,l)) := by
  let e := Prog.arg m (Γ × Bool × V)
  let body := ((e.fst.pair e.snd.snd).seq p.prog).cond (Prog.lit m _ true) e.snd.fst
  let z := (Prog.lit m Γ false).scan body v (.bit m) (by omega)
  refine ⟨_,z.fit _ _ (by omega) (by omega),?_⟩
  intro x
  have g := any_loop v.axis.indices (fun l => p.bit (x,l)) false
  simpa only [v.axis.contains,p.spec,Bool.false_eq_true,false_or,true_and] using g

def all (p : Test m a i s) (v : Range m V) :
    Test m (a+1) (i+100) (fun x => ∀ l, s (x,l)) :=
  ((p.neg.any v).neg.fit _ _ (by omega) (by omega)).congr fun x => by simp

def mask [DecidableEq V] (p : Test m a i s) (v : Range m V)
    {S : Γ → Finset V} (h : ∀ x l, s (x,l) ↔ l ∈ S x) (ha : a < 3 := by decide) :
    Prog m (a+1) (i+11) S := by
  refine ((p.prog.tab v ha).act (.view v.axis)).congr (fun x => ?_)
  ext l
  exact (v.axis.mem_bits _ _).trans ((p.spec _).trans (h x l))

def collect [DecidableEq V] [Fintype V] (p : Test m a i s) (v : Range m V)
    [DecidablePred s] (ha : a < 3 := by decide) :
    Prog m (a+1) (i+11) (fun x => univ.filter (fun l => s (x,l))) :=
  p.mask v (fun _ _ => by simp) ha

def select (p : Test m a i s) (v : Range m V) [DecidablePred s] {u : Γ → V}
    (q : Prog m b j u) :
    Prog m (max b (a+1)) (i+j+90)
      (fun x => v.sweep.select (fun l => s (x,l)) (u x)) := by
  let e := Prog.arg m (Γ × V × V)
  let body := ((e.fst.pair e.snd.snd).seq p.flag).cond e.snd.snd e.snd.fst
  exact (q.scan body v (.idx v) (by omega)).fit _ _ (by omega) (by omega)

end Test

namespace Prog
variable [DecidableEq V] {u : Γ → V} {S : Γ → Finset V}

def empty (v : Range m V) (Γ : Type) : Prog m 1 14 (fun _ : Γ => (∅ : Finset V)) :=
  (lit m (Γ × V) false).test.mask v (fun _ _ => by simp)
def full [Fintype V] (v : Range m V) (Γ : Type) : Prog m 1 14 (fun _ : Γ => (univ : Finset V)) :=
  (lit m (Γ × V) true).test.mask v (fun _ _ => by simp)
def single (p : Prog m a i u) (v : Range m V) :
    Prog m (max a 1) (i+50) (fun x => ({u x} : Finset V)) := by
  let z := (last m V V).eqI v (ctx m V V)
  exact (p.seq (z.mask v (S := fun x => {x}) (fun _ _ => mem_singleton.symm))).fit _ _
    (by omega) (by omega)
def nonempty (p : Prog m a i S) (v : Range m V) :
    Test m (max a 1) (i+110) (fun x => (S x).Nonempty) := by
  let z := ((last m (Finset V) V).mem v (ctx m _ V)).any v
  exact ⟨_,(p.seq z.prog).fit _ _ (by omega) (by omega),fun x => z.spec _⟩
end Prog
end LDMI
