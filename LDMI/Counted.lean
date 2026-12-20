import LDMI.Fields
import LDMI.History

/-! Counted loops derived from a scan. To run a descending loop
we explicitly obtain the starting counter by a first linear scan. -/
namespace LDMI
variable {K W Γ A B I : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b d i j k n : ℕ}

theorem increment_length (l : List I) (r : ℕ) :
    l.foldl (fun a _ => a+1) r = r + l.length := by
  induction l generalizing r with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    omega

theorem down_loop (g : ℕ → A → A) (x : A) (l : List I) :
    (l.foldl (fun (a : ℕ × A) _ => (a.1.pred,g a.1.pred a.2)) (l.length,x)).2 =
      descend g l.length x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons,descend,List.foldl_cons]
    exact ih _

theorem up_loop (g : ℕ → A → A) (x : A) (n : ℕ) :
    (List.finRange n).foldl (fun r i => g i.val r) x = ascend g x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map,ascend,← ih]
    rfl

namespace Prog
variable {f : Γ → A} {g : Γ × A × ℕ → A}

def length (v : Range m I) (Γ : Type) : Prog m 1 40 (fun _ : Γ => v.axis.len) :=
  (((izero m Γ).scan (last m Γ (ℕ × I)).fst.inc v (.index m)).fit _ _).congr
    fun _ => (increment_length _ _).trans (Nat.zero_add _)

def down (p : Prog m a i f) (q : Prog m b j g)
    (n : ℕ) (hn : Extent m.dims n) (s : SpaceOf m A d k)
    (hs : d ≤ min 3 (max a (b+1)) := by decide) :
    Prog m (max a (b+1)) (i+j+2*k+200) (fun x => descend (fun l r => g (x,r,l)) n (f x)) := by
  let v := Range.fin m n hn
  let E := Γ × (ℕ × A) × Fin n
  let e := arg m E
  let z := e.snd.fst.fst.dec
  let body := z.pair ((e.fst.pair (e.snd.fst.snd.pair z)).seq q)
  let init := (length v Γ).pair p
  let prog := init.scan body v ((SpaceOf.index m).pair s) (by omega)
  refine (prog.snd.fit _ _ (by omega) (by omega)).congr fun x => ?_
  have h := down_loop (fun l r => g (x,r,l)) (f x) v.axis.indices
  rw [show v.axis.indices.length = n by
    change v.axis.len = _; rw [v.axis.length_eq,Fintype.card_fin]] at h
  change (v.axis.indices.foldl (fun (a : ℕ × A) _ =>
    (a.1.pred,g (x,a.2,a.1.pred))) (v.axis.len,f x)).2 = _
  rw [v.axis.length_eq,Fintype.card_fin]
  exact h

def forward (p : Prog m a i f) (q : Prog m b j g)
    (n : ℕ) (hn : Extent m.dims n) (s : SpaceOf m A d k)
    (hs : d ≤ min 3 (max a (b+1)) := by decide) :
    Prog m (max a (b+1)) (i+j+2*k+70) (fun x => ascend (fun l r => g (x,r,l)) (f x) n) := by
  let e := arg m (Γ × A × Fin n)
  let body := (e.fst.pair (e.snd.fst.pair e.snd.snd.val)).seq q
  let prog := p.scan body (Range.fin m n hn) s (by omega)
  exact (prog.fit _ _ (by omega) (by omega)).congr fun x => up_loop (fun l r => g (x,r,l)) (f x) n

end Prog
end LDMI
